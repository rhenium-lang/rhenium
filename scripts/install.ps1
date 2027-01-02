# Copyright (c) 2026-2027 Stanislav Pidhorskyi and Rhenium contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT
#
# Rhenium Toolchain Installer for Windows (x86-64)
#
# Quick install (PowerShell):
#   irm https://rhenium-lang.org/install.ps1 | iex
#
# Parameterized install / uninstall:
#   & ([scriptblock]::Create((irm https://rhenium-lang.org/install.ps1))) -Version 0.1.0
#   & ([scriptblock]::Create((irm https://rhenium-lang.org/install.ps1))) -InstallDir "$env:LOCALAPPDATA\Rhenium"
#   & ([scriptblock]::Create((irm https://rhenium-lang.org/install.ps1))) -Uninstall
#
# Environment variable overrides (also honored when piped to `iex`):
#   $env:RHENIUM_VERSION        Pin a specific release tag (e.g. "0.1.0" or "v0.1.0")
#   $env:RHENIUM_INSTALL_DIR    Override install prefix (default: "$env:LOCALAPPDATA\Rhenium")
#   $env:RHENIUM_NO_MODIFY_PATH Set to "1" to skip User PATH updates

[CmdletBinding()]
param(
    [Parameter(Mandatory = $false)]
    [string]$Version = '',

    [Parameter(Mandatory = $false)]
    [string]$InstallDir = '',

    [Parameter(Mandatory = $false)]
    [switch]$NoModifyPath,

    [Parameter(Mandatory = $false)]
    [switch]$Uninstall
)

# Run inside an isolated child scope so `irm ... | iex` never mutates the caller's
# StrictMode, ErrorActionPreference, ProgressPreference, or function namespace.
& {
    param(
        [string]$Version = '',
        [string]$InstallDir = '',
        [switch]$NoModifyPath,
        [switch]$Uninstall
    )

    Set-StrictMode -Version Latest
    $ErrorActionPreference = 'Stop'
    $ProgressPreference = 'SilentlyContinue'

    $Repo = 'rhenium-lang/rhenium'
    $UserAgent = 'rhenium-install-ps1/1.0'
    $MarkerFile = '.rhenium-install-root'
    $ManifestFile = '.rhenium-files.txt'

    function Enable-ModernTls {
        try {
            [Net.ServicePointManager]::SecurityProtocol = (
                [Net.SecurityProtocolType]::Tls12 -bor [Net.SecurityProtocolType]::Tls13
            )
        } catch {
            [Net.ServicePointManager]::SecurityProtocol = [Net.SecurityProtocolType]::Tls12
        }
    }

    function Normalize-PathEntry {
        param([string]$PathText)
        if ([string]::IsNullOrWhiteSpace($PathText)) {
            return ''
        }
        $trimmed = $PathText.Trim().Trim('"').Trim()
        if ($trimmed.Length -gt 3) {
            $trimmed = $trimmed.TrimEnd('\', '/')
        }
        return $trimmed
    }

    function Expand-AndNormalizePathEntry {
        param([string]$PathText)
        $norm = Normalize-PathEntry $PathText
        if ([string]::IsNullOrEmpty($norm)) {
            return ''
        }
        $expanded = [Environment]::ExpandEnvironmentVariables($norm)
        return Normalize-PathEntry $expanded
    }

    function Broadcast-EnvironmentChange {
        try {
            if (-not ('RheniumInstall.NativeMethods' -as [type])) {
                Add-Type -Namespace 'RheniumInstall' -Name 'NativeMethods' -MemberDefinition @'
[System.Runtime.InteropServices.DllImport("user32.dll", SetLastError = true, CharSet = System.Runtime.InteropServices.CharSet.Unicode)]
public static extern System.IntPtr SendMessageTimeoutW(
    System.IntPtr hWnd,
    uint Msg,
    System.UIntPtr wParam,
    string lParam,
    uint fuFlags,
    uint uTimeout,
    out System.UIntPtr lpdwResult
);
'@
            }
            $result = [System.UIntPtr]::Zero
            $null = [RheniumInstall.NativeMethods]::SendMessageTimeoutW(
                [System.IntPtr]0xFFFF, # HWND_BROADCAST
                0x001A,                # WM_SETTINGCHANGE
                [System.UIntPtr]::Zero,
                'Environment',
                0x0002,                # SMTO_ABORTIFHUNG
                5000,
                [ref]$result
            )
        } catch {
            Write-Warning "Could not broadcast WM_SETTINGCHANGE (open a new terminal to pick up PATH): $_"
        }
    }

    function Update-UserPath {
        param(
            [Parameter(Mandatory = $true)]
            [string]$BinDir,

            [Parameter(Mandatory = $true)]
            [ValidateSet('Add', 'Remove')]
            [string]$Action
        )

        $normalizedTarget = Expand-AndNormalizePathEntry $BinDir
        if ([string]::IsNullOrEmpty($normalizedTarget)) {
            throw 'Refusing to modify PATH with an empty directory.'
        }
        if ($normalizedTarget.Contains(';')) {
            throw "Install bin directory must not contain ';': $normalizedTarget"
        }

        # Read HKCU\Environment\Path WITHOUT expanding %VAR% tokens so REG_EXPAND_SZ entries
        # are preserved faithfully and never corrupted into expanded REG_SZ strings.
        $envKey = [Microsoft.Win32.Registry]::CurrentUser.CreateSubKey('Environment')
        if (-not $envKey) {
            throw 'Unable to open HKCU\Environment registry key.'
        }
        try {
            $existingKind = [Microsoft.Win32.RegistryValueKind]::ExpandString
            $rawPath = ''
            $valNames = $envKey.GetValueNames()
            $pathValueName = 'Path'
            foreach ($name in $valNames) {
                if ($name.Equals('Path', [System.StringComparison]::OrdinalIgnoreCase)) {
                    $pathValueName = $name
                    $existingKind = $envKey.GetValueKind($name)
                    $rawObj = $envKey.GetValue(
                        $name,
                        '',
                        [Microsoft.Win32.RegistryValueOptions]::DoNotExpandEnvironmentNames
                    )
                    if ($null -ne $rawObj) {
                        $rawPath = [string]$rawObj
                    }
                    break
                }
            }

            $entries = New-Object 'System.Collections.Generic.List[string]'
            $alreadyPresent = $false
            if (-not [string]::IsNullOrEmpty($rawPath)) {
                foreach ($part in $rawPath.Split(';')) {
                    if ([string]::IsNullOrWhiteSpace($part)) {
                        continue
                    }
                    $expandedPart = Expand-AndNormalizePathEntry $part
                    $isMatch = $expandedPart.Equals($normalizedTarget, [System.StringComparison]::OrdinalIgnoreCase)
                    if ($Action -eq 'Remove') {
                        if (-not $isMatch) {
                            $entries.Add($part)
                        }
                    } else {
                        if ($isMatch) {
                            if (-not $alreadyPresent) {
                                $entries.Add($part)
                                $alreadyPresent = $true
                            }
                        } else {
                            $entries.Add($part)
                        }
                    }
                }
            }

            if ($Action -eq 'Add' -and -not $alreadyPresent) {
                $entries.Add($normalizedTarget)
            }

            $newRawPath = [string]::Join(';', $entries)
            if ($newRawPath -ne $rawPath) {
                $writeKind = if ($existingKind -eq [Microsoft.Win32.RegistryValueKind]::ExpandString -or $newRawPath.Contains('%')) {
                    [Microsoft.Win32.RegistryValueKind]::ExpandString
                } else {
                    [Microsoft.Win32.RegistryValueKind]::String
                }
                $envKey.SetValue($pathValueName, $newRawPath, $writeKind)
                Broadcast-EnvironmentChange
            }
        } finally {
            $envKey.Close()
        }

        # Keep current PowerShell session PATH synchronized immediately.
        $sessionParts = New-Object 'System.Collections.Generic.List[string]'
        $sessionHas = $false
        foreach ($part in ($env:PATH -split ';')) {
            if ([string]::IsNullOrWhiteSpace($part)) {
                continue
            }
            $expandedPart = Expand-AndNormalizePathEntry $part
            $isMatch = $expandedPart.Equals($normalizedTarget, [System.StringComparison]::OrdinalIgnoreCase)
            if ($Action -eq 'Remove') {
                if (-not $isMatch) {
                    $sessionParts.Add($part)
                }
            } else {
                if ($isMatch) {
                    $sessionHas = $true
                }
                $sessionParts.Add($part)
            }
        }
        if ($Action -eq 'Add' -and -not $sessionHas) {
            $sessionParts.Insert(0, $normalizedTarget)
        }
        $env:PATH = [string]::Join(';', $sessionParts)
    }

    function Assert-SupportedHost {
        if (-not [Environment]::Is64BitOperatingSystem) {
            throw 'Rhenium requires 64-bit Windows (x86-64). 32-bit Windows is not supported.'
        }
        $arch = $env:PROCESSOR_ARCHITECTURE
        if ($env:PROCESSOR_ARCHITEW6432) {
            $arch = $env:PROCESSOR_ARCHITEW6432
        }
        if ($arch -eq 'ARM64') {
            Write-Warning 'Windows ARM64 detected: installing x86-64 binaries (runs under Windows x64 emulation).'
        } elseif ($arch -ne 'AMD64') {
            throw "Unsupported Windows architecture '$arch'. Expected AMD64 (x86-64)."
        }
    }

    function Assert-SafeInstallDir {
        param([string]$TargetDir)
        $resolved = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($TargetDir)
        $full = [System.IO.Path]::GetFullPath($resolved).TrimEnd('\', '/')
        $root = [System.IO.Path]::GetPathRoot($full).TrimEnd('\', '/')
        if ($full.Equals($root, [System.StringComparison]::OrdinalIgnoreCase)) {
            throw "Refusing to use drive root '$full' as install directory."
        }
        $protected = New-Object 'System.Collections.Generic.List[string]'
        $candidates = @(
            $env:USERPROFILE,
            (Split-Path -Parent $env:USERPROFILE),
            $env:LOCALAPPDATA,
            (Join-Path $env:LOCALAPPDATA 'Programs'),
            $env:APPDATA,
            $env:ProgramFiles,
            ${env:ProgramFiles(x86)},
            $env:ProgramData,
            $env:SystemRoot,
            [Environment]::GetFolderPath('MyDocuments'),
            [Environment]::GetFolderPath('Desktop')
        )
        foreach ($c in $candidates) {
            if (-not [string]::IsNullOrWhiteSpace($c)) {
                $protected.Add([System.IO.Path]::GetFullPath($c).TrimEnd('\', '/'))
            }
        }
        foreach ($bad in $protected) {
            # Reject exact match OR any ancestor of a protected directory.
            if ($full.Equals($bad, [System.StringComparison]::OrdinalIgnoreCase) -or
                $bad.StartsWith($full + '\', [System.StringComparison]::OrdinalIgnoreCase)) {
                throw "Refusing to use protected system/profile directory '$full' as install directory."
            }
        }
        if ($full.Contains(';')) {
            throw "Install directory must not contain ';': $full"
        }
        return $full
    }

    function Resolve-ReleaseVersion {
        param([string]$Requested)
        $ver = $Requested
        if ([string]::IsNullOrWhiteSpace($ver) -and -not [string]::IsNullOrWhiteSpace($env:RHENIUM_VERSION)) {
            $ver = $env:RHENIUM_VERSION
        }
        if ([string]::IsNullOrWhiteSpace($ver)) {
            Write-Host 'Fetching latest Rhenium release metadata from GitHub...'
            $apiUrl = "https://api.github.com/repos/$Repo/releases/latest"
            $headers = @{
                'Accept'     = 'application/vnd.github+json'
                'User-Agent' = $UserAgent
            }
            $release = Invoke-RestMethod -Uri $apiUrl -Headers $headers -Method Get
            if (-not $release -or [string]::IsNullOrWhiteSpace($release.tag_name)) {
                throw "Failed to resolve latest release tag from $apiUrl"
            }
            $ver = [string]$release.tag_name
        }
        $ver = $ver.Trim()
        if ($ver -notmatch '^v?([0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.-]+)?)$') {
            throw "Invalid Rhenium version '$ver' (expected semantic version such as '0.1.0' or 'v0.1.0')."
        }
        return $Matches[1]
    }

    function Parse-ExpectedSha256 {
        param(
            [string]$SumsPath,
            [string]$AssetName
        )
        $matchesFound = New-Object 'System.Collections.Generic.List[string]'
        foreach ($line in Get-Content -LiteralPath $SumsPath -Encoding Ascii) {
            $trimmed = $line.Trim()
            if ([string]::IsNullOrEmpty($trimmed)) {
                continue
            }
            if ($trimmed -match '^([0-9a-fA-F]{64})[ \t]+\*?(.+)$') {
                $hash = $Matches[1].ToLowerInvariant()
                $file = $Matches[2].Trim()
                if ($file -eq $AssetName) {
                    $matchesFound.Add($hash)
                }
            }
        }
        if ($matchesFound.Count -eq 0) {
            throw "SHA256SUMS.txt does not contain an entry for '$AssetName'."
        }
        if ($matchesFound.Count -gt 1) {
            throw "SHA256SUMS.txt contains multiple conflicting entries for '$AssetName'."
        }
        return $matchesFound[0]
    }

    function Expand-ZipSafely {
        param(
            [string]$ZipPath,
            [string]$DestDir
        )
        Add-Type -AssemblyName System.IO.Compression.FileSystem
        $destFull = [System.IO.Path]::GetFullPath($DestDir)
        if (-not $destFull.EndsWith([System.IO.Path]::DirectorySeparatorChar)) {
            $destFull += [System.IO.Path]::DirectorySeparatorChar
        }
        $archive = [System.IO.Compression.ZipFile]::OpenRead($ZipPath)
        try {
            foreach ($entry in $archive.Entries) {
                if ($entry.FullName.Contains('..') -and ($entry.FullName -match '(^|[\\/])\.\.([\\/]|$)')) {
                    throw "Refusing unsafe archive entry path: $($entry.FullName)"
                }
                $targetPath = [System.IO.Path]::GetFullPath((Join-Path $destFull $entry.FullName))
                if (-not $targetPath.StartsWith($destFull, [System.StringComparison]::OrdinalIgnoreCase)) {
                    throw "Refusing archive entry escaping extraction directory: $($entry.FullName)"
                }
                if ([string]::IsNullOrEmpty($entry.Name) -and ($entry.FullName.EndsWith('/') -or $entry.FullName.EndsWith('\'))) {
                    New-Item -ItemType Directory -Force -Path $targetPath | Out-Null
                } else {
                    $parent = Split-Path -Parent $targetPath
                    if (-not [string]::IsNullOrEmpty($parent)) {
                        New-Item -ItemType Directory -Force -Path $parent | Out-Null
                    }
                    [System.IO.Compression.ZipFileExtensions]::ExtractToFile($entry, $targetPath, $true)
                }
            }
        } finally {
            $archive.Dispose()
        }
    }

    function Remove-EmptyDirectories {
        param([string]$RootDir)
        if (-not (Test-Path -LiteralPath $RootDir -PathType Container)) {
            return
        }
        $dirs = Get-ChildItem -LiteralPath $RootDir -Directory -Recurse -Force -ErrorAction SilentlyContinue |
            Sort-Object { $_.FullName.Length } -Descending
        foreach ($d in $dirs) {
            $items = @(Get-ChildItem -LiteralPath $d.FullName -Force -ErrorAction SilentlyContinue)
            if ($items.Count -eq 0) {
                Remove-Item -LiteralPath $d.FullName -Force -ErrorAction SilentlyContinue
            }
        }
        $topItems = @(Get-ChildItem -LiteralPath $RootDir -Force -ErrorAction SilentlyContinue)
        if ($topItems.Count -eq 0) {
            Remove-Item -LiteralPath $RootDir -Force -ErrorAction SilentlyContinue
        }
    }

    # Resolve effective parameters & environment overrides.
    $effectiveInstallDir = $InstallDir
    if ([string]::IsNullOrWhiteSpace($effectiveInstallDir)) {
        if (-not [string]::IsNullOrWhiteSpace($env:RHENIUM_INSTALL_DIR)) {
            $effectiveInstallDir = $env:RHENIUM_INSTALL_DIR
        } else {
            if ([string]::IsNullOrWhiteSpace($env:LOCALAPPDATA)) {
                throw 'LOCALAPPDATA is not set; pass -InstallDir explicitly.'
            }
            $effectiveInstallDir = Join-Path $env:LOCALAPPDATA 'Rhenium'
        }
    }
    $effectiveInstallDir = Assert-SafeInstallDir $effectiveInstallDir
    $effectiveBinDir = Join-Path $effectiveInstallDir 'bin'
    $skipPath = $NoModifyPath.IsPresent -or ($env:RHENIUM_NO_MODIFY_PATH -eq '1')
    $markerPath = Join-Path $effectiveInstallDir $MarkerFile
    $manifestPath = Join-Path $effectiveInstallDir $ManifestFile

    if ($Uninstall.IsPresent) {
        Write-Host "Uninstalling Rhenium from $effectiveInstallDir..."
        if (-not (Test-Path -LiteralPath $effectiveInstallDir -PathType Container)) {
            if (-not $skipPath) {
                Update-UserPath -BinDir $effectiveBinDir -Action Remove
            }
            Write-Host "Directory '$effectiveInstallDir' does not exist; cleaned up User PATH."
            return
        }
        if (-not (Test-Path -LiteralPath $markerPath -PathType Leaf)) {
            throw "Refusing to uninstall '$effectiveInstallDir': missing Rhenium ownership marker '$MarkerFile'."
        }
        $installRootFull = [System.IO.Path]::GetFullPath($effectiveInstallDir) + '\'
        if (Test-Path -LiteralPath $manifestPath -PathType Leaf) {
            foreach ($rel in Get-Content -LiteralPath $manifestPath -Encoding UTF8) {
                $trimmed = $rel.Trim()
                if ([string]::IsNullOrEmpty($trimmed)) {
                    continue
                }
                $targetFile = [System.IO.Path]::GetFullPath((Join-Path $effectiveInstallDir $trimmed))
                if (-not $targetFile.StartsWith($installRootFull, [System.StringComparison]::OrdinalIgnoreCase)) {
                    continue
                }
                if (Test-Path -LiteralPath $targetFile -PathType Leaf) {
                    Remove-Item -LiteralPath $targetFile -Force
                }
            }
            Remove-Item -LiteralPath $manifestPath -Force -ErrorAction SilentlyContinue
        }
        # Clean up any leftover *.exe.old files from locked-binary upgrades.
        Get-ChildItem -LiteralPath $effectiveBinDir -Filter '*.exe.old' -File -ErrorAction SilentlyContinue |
            Remove-Item -Force -ErrorAction SilentlyContinue
        Remove-Item -LiteralPath $markerPath -Force -ErrorAction SilentlyContinue
        Remove-EmptyDirectories -RootDir $effectiveInstallDir
        if (-not $skipPath) {
            Update-UserPath -BinDir $effectiveBinDir -Action Remove
        }
        Write-Host 'Rhenium has been uninstalled.'
        return
    }

    Assert-SupportedHost
    Enable-ModernTls

    # Refuse to merge into a non-empty directory that is not already a Rhenium install root.
    if (Test-Path -LiteralPath $effectiveInstallDir -PathType Container) {
        $existingItems = @(Get-ChildItem -LiteralPath $effectiveInstallDir -Force)
        if ($existingItems.Count -gt 0 -and -not (Test-Path -LiteralPath $markerPath -PathType Leaf)) {
            throw "Refusing to install into non-empty directory '$effectiveInstallDir' (missing '$MarkerFile'). Choose a dedicated directory such as '$env:LOCALAPPDATA\Rhenium'."
        }
    }

    $resolvedVersion = Resolve-ReleaseVersion -Requested $Version
    $tag = "v$resolvedVersion"
    $assetName = "rhenium-$resolvedVersion-windows-x86_64.zip"
    $baseUrl = "https://github.com/$Repo/releases/download/$tag"
    $zipUrl = "$baseUrl/$assetName"
    $sumsUrl = "$baseUrl/SHA256SUMS.txt"

    $tempRoot = Join-Path ([System.IO.Path]::GetTempPath()) ("rhenium-install-" + [Guid]::NewGuid().ToString('N'))
    New-Item -ItemType Directory -Force -Path $tempRoot | Out-Null

    try {
        $zipPath = Join-Path $tempRoot $assetName
        $sumsPath = Join-Path $tempRoot 'SHA256SUMS.txt'
        $extractDir = Join-Path $tempRoot 'extract'
        New-Item -ItemType Directory -Force -Path $extractDir | Out-Null

        Write-Host "Downloading Rhenium $tag ($assetName)..."
        $headers = @{ 'User-Agent' = $UserAgent }
        Invoke-WebRequest -Uri $zipUrl -Headers $headers -OutFile $zipPath -UseBasicParsing
        Invoke-WebRequest -Uri $sumsUrl -Headers $headers -OutFile $sumsPath -UseBasicParsing

        $expectedHash = Parse-ExpectedSha256 -SumsPath $sumsPath -AssetName $assetName
        $actualHash = (Get-FileHash -LiteralPath $zipPath -Algorithm SHA256).Hash.ToLowerInvariant()
        if ($actualHash -ne $expectedHash) {
            throw "SHA-256 checksum mismatch for $assetName!`n  Expected: $expectedHash`n  Actual:   $actualHash"
        }
        Write-Host "Verified SHA-256: $actualHash"

        Expand-ZipSafely -ZipPath $zipPath -DestDir $extractDir

        $expectedRoot = Join-Path $extractDir "rhenium-$resolvedVersion-windows-x86_64"
        $payloadRoot = if (Test-Path -LiteralPath (Join-Path $expectedRoot 'bin\rheniumc.exe') -PathType Leaf) {
            $expectedRoot
        } elseif (Test-Path -LiteralPath (Join-Path $extractDir 'bin\rheniumc.exe') -PathType Leaf) {
            $extractDir
        } else {
            throw 'Extracted archive does not contain bin\rheniumc.exe.'
        }

        $oldManifest = New-Object 'System.Collections.Generic.HashSet[string]' ([System.StringComparer]::OrdinalIgnoreCase)
        if (Test-Path -LiteralPath $manifestPath -PathType Leaf) {
            foreach ($line in Get-Content -LiteralPath $manifestPath -Encoding UTF8) {
                $t = $line.Trim()
                if (-not [string]::IsNullOrEmpty($t)) { [void]$oldManifest.Add($t) }
            }
        }

        New-Item -ItemType Directory -Force -Path $effectiveInstallDir | Out-Null
        $payloadPrefix = [System.IO.Path]::GetFullPath($payloadRoot).TrimEnd('\') + '\'
        $newFiles = @(Get-ChildItem -LiteralPath $payloadRoot -File -Recurse)
        $newRelList = New-Object 'System.Collections.Generic.List[string]'
        $newRelSet = New-Object 'System.Collections.Generic.HashSet[string]' ([System.StringComparer]::OrdinalIgnoreCase)
        $movedOld = New-Object 'System.Collections.Generic.List[object]'
        $copiedNew = New-Object 'System.Collections.Generic.List[string]'

        try {
            # Clean any stale *.old files from a previous upgrade before swapping.
            Get-ChildItem -LiteralPath $effectiveInstallDir -Filter '*.old' -File -Recurse -ErrorAction SilentlyContinue |
                Remove-Item -Force -ErrorAction SilentlyContinue

            foreach ($f in $newFiles) {
                $rel = $f.FullName.Substring($payloadPrefix.Length)
                $newRelList.Add($rel)
                [void]$newRelSet.Add($rel)
                $dst = Join-Path $effectiveInstallDir $rel
                $dstParent = Split-Path -Parent $dst
                if (-not (Test-Path -LiteralPath $dstParent -PathType Container)) {
                    New-Item -ItemType Directory -Force -Path $dstParent | Out-Null
                }
                if (Test-Path -LiteralPath $dst -PathType Leaf) {
                    $backup = "$dst.old"
                    if (Test-Path -LiteralPath $backup -PathType Leaf) {
                        Remove-Item -LiteralPath $backup -Force -ErrorAction SilentlyContinue
                    }
                    # Windows permits renaming an in-use executable while running.
                    Move-Item -LiteralPath $dst -Destination $backup -Force
                    $movedOld.Add(@{ Original = $dst; Backup = $backup })
                }
                Copy-Item -LiteralPath $f.FullName -Destination $dst -Force
                $copiedNew.Add($dst)
            }
        } catch {
            # Roll back partially copied files on failure.
            foreach ($p in $copiedNew) {
                Remove-Item -LiteralPath $p -Force -ErrorAction SilentlyContinue
            }
            for ($i = $movedOld.Count - 1; $i -ge 0; $i--) {
                $item = $movedOld[$i]
                if (Test-Path -LiteralPath $item.Backup -PathType Leaf) {
                    Move-Item -LiteralPath $item.Backup -Destination $item.Original -Force -ErrorAction SilentlyContinue
                }
            }
            throw "Failed to install into '$effectiveInstallDir' (close VS Code or running Rhenium processes and retry): $_"
        }

        # Remove backup copies (best-effort; any still-running EXE .old is cleaned on next run/uninstall).
        foreach ($item in $movedOld) {
            Remove-Item -LiteralPath $item.Backup -Force -ErrorAction SilentlyContinue
        }

        # Prune files from previous install that no longer exist in this release.
        $installRootFull = [System.IO.Path]::GetFullPath($effectiveInstallDir) + '\'
        foreach ($oldRel in $oldManifest) {
            if (-not $newRelSet.Contains($oldRel)) {
                $stale = [System.IO.Path]::GetFullPath((Join-Path $effectiveInstallDir $oldRel))
                if ($stale.StartsWith($installRootFull, [System.StringComparison]::OrdinalIgnoreCase) -and
                    (Test-Path -LiteralPath $stale -PathType Leaf)) {
                    Remove-Item -LiteralPath $stale -Force -ErrorAction SilentlyContinue
                }
            }
        }
        Remove-EmptyDirectories -RootDir $effectiveInstallDir

        Set-Content -LiteralPath $manifestPath -Value $newRelList -Encoding UTF8
        Set-Content -LiteralPath $markerPath -Value $resolvedVersion -Encoding Ascii

        if (-not $skipPath) {
            Update-UserPath -BinDir $effectiveBinDir -Action Add
        }

        $rheniumcExe = Join-Path $effectiveBinDir 'rheniumc.exe'
        $verOut = (& $rheniumcExe --version 2>&1 | Out-String).Trim()
        if ($LASTEXITCODE -ne 0 -or -not $verOut.StartsWith('rheniumc ')) {
            throw "Installed rheniumc.exe failed self-check (exit=$LASTEXITCODE): $verOut"
        }
        Write-Host ''
        Write-Host "Installed $verOut to $effectiveInstallDir"
        if (-not $skipPath) {
            Write-Host "Added $effectiveBinDir to User PATH (active now in this session)."
        } else {
            Write-Host "Skipped User PATH modification (-NoModifyPath). Binaries are in $effectiveBinDir"
        }
        Write-Host 'Next step: run `rheniumc --help` or `rheniumc --check hello.rhn`.'
    } finally {
        if (Test-Path -LiteralPath $tempRoot) {
            Remove-Item -Recurse -Force -LiteralPath $tempRoot -ErrorAction SilentlyContinue
        }
    }
} @PSBoundParameters
