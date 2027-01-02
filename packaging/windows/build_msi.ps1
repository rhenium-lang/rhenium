# Copyright (c) 2026-2027 Stanislav Pidhorskyi and Rhenium contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT
#
# Build Windows x86-64 release artifacts:
#   1. Portable archive: rhenium-<Version>-windows-x86_64.zip
#   2. Native WiX v5 MSI installer: rhenium-<Version>-windows-x86_64.msi
#      + extracted ProductCode sidecar: rhenium-<Version>-windows-x86_64.msi.productcode.txt
#
# Usage:
#   pwsh -NoProfile -File packaging/windows/build_msi.ps1 `
#     -Version 0.1.0 -BinDir build/bin -OutDir dist

[CmdletBinding()]
param(
    [Parameter(Mandatory = $true)]
    [ValidatePattern('^v?[0-9]+\.[0-9]+\.[0-9]+(-[0-9A-Za-z.-]+)?$')]
    [string]$Version,

    [Parameter(Mandatory = $false)]
    [string]$BinDir = 'build/bin',

    [Parameter(Mandatory = $false)]
    [string]$BuildDir = '',

    [Parameter(Mandatory = $false)]
    [string]$OutDir = 'dist',

    [Parameter(Mandatory = $false)]
    [ValidateSet('0', '1')]
    [string]$IncludeCImport = '1',

    [Parameter(Mandatory = $false)]
    [string]$WixVersion = '5.0.2',

    [Parameter(Mandatory = $false)]
    [switch]$AllowPrereleaseMsi,

    [Parameter(Mandatory = $false)]
    [switch]$SkipMsi
)

Set-StrictMode -Version Latest
$ErrorActionPreference = 'Stop'

$displayVersion = $Version.TrimStart('v')
if ($displayVersion -notmatch '^([0-9]+)\.([0-9]+)\.([0-9]+)(-[0-9A-Za-z.-]+)?$') {
    throw "Invalid semantic version '$Version'"
}
$isPrerelease = -not [string]::IsNullOrEmpty($Matches[4])
$msiVersion = "$($Matches[1]).$($Matches[2]).$($Matches[3]).0"

$scriptDir = Split-Path -Parent $MyInvocation.MyCommand.Path
$repoRoot = (Resolve-Path (Join-Path $scriptDir '..\..')).Path
$binRaw = if ([System.IO.Path]::IsPathRooted($BinDir)) { $BinDir } else { Join-Path $repoRoot $BinDir }
$binRoot = (Resolve-Path $binRaw).Path
$buildRoot = if ([string]::IsNullOrWhiteSpace($BuildDir)) {
    Split-Path -Parent $binRoot
} elseif ([System.IO.Path]::IsPathRooted($BuildDir)) {
    (Resolve-Path $BuildDir).Path
} else {
    (Resolve-Path (Join-Path $repoRoot $BuildDir)).Path
}
$outRoot = if ([System.IO.Path]::IsPathRooted($OutDir)) { $OutDir } else { Join-Path $repoRoot $OutDir }
New-Item -ItemType Directory -Force -Path $outRoot | Out-Null
$outRoot = (Resolve-Path $outRoot).Path

$pkgName = "rhenium-$displayVersion-windows-x86_64"
$stageRoot = Join-Path $outRoot "stage-$pkgName"
$stagePkg = Join-Path $stageRoot $pkgName

if (Test-Path -LiteralPath $stageRoot) {
    Remove-Item -Recurse -Force -LiteralPath $stageRoot
}
New-Item -ItemType Directory -Force -Path (Join-Path $stagePkg 'bin') | Out-Null
New-Item -ItemType Directory -Force -Path (Join-Path $stagePkg 'std') | Out-Null

$requiredBins = @(
    'rheniumc.exe',
    'rhenium-fmt.exe',
    'rhenium-lsp.exe',
    'rhenium-verify-cert.exe',
    'rhenium-doc.exe'
)
if ($IncludeCImport -eq '1') {
    $requiredBins += 'rhenium-c-import.exe'
}

foreach ($bin in $requiredBins) {
    $src = Join-Path $binRoot $bin
    if (-not (Test-Path -LiteralPath $src -PathType Leaf)) {
        throw "Missing required built executable: $src"
    }
    Copy-Item -LiteralPath $src -Destination (Join-Path $stagePkg "bin\$bin") -Force
}

$docFiles = @(
    'LICENSE-APACHE',
    'LICENSE-MIT',
    'THIRD_PARTY_NOTICES.md',
    'GOVERNANCE.md',
    'README.md'
)
foreach ($doc in $docFiles) {
    $src = Join-Path $repoRoot $doc
    if (-not (Test-Path -LiteralPath $src -PathType Leaf)) {
        throw "Missing required documentation/license file: $src"
    }
    Copy-Item -LiteralPath $src -Destination (Join-Path $stagePkg $doc) -Force
}

$stdSrc = Join-Path $repoRoot 'std'
if (-not (Test-Path -LiteralPath $stdSrc -PathType Container)) {
    throw "Missing standard library directory: $stdSrc"
}
Copy-Item -Path (Join-Path $stdSrc '*') -Destination (Join-Path $stagePkg 'std') -Recurse -Force

# Stage compiled std/ interfaces (`std\ifaces\*.rhi` / `*.rhidoc`) for zero-`-I` stdlib imports.
$stdIfacesSrc = Join-Path $buildRoot 'std\ifaces'
if (Test-Path -LiteralPath $stdIfacesSrc -PathType Container) {
    $stdIfacesDst = Join-Path $stagePkg 'std\ifaces'
    New-Item -ItemType Directory -Force -Path $stdIfacesDst | Out-Null
    foreach ($iface in (Get-ChildItem -LiteralPath $stdIfacesSrc -File | Where-Object { $_.Extension -in @('.rhi', '.rhidoc') })) {
        Copy-Item -LiteralPath $iface.FullName -Destination (Join-Path $stdIfacesDst $iface.Name) -Force
    }
}

# Stage verified standard library & OS runtime static archives (`lib\rhenium\*.a`).
$includeLibs = '0'
$libSrc = Join-Path $buildRoot 'lib'
if (Test-Path -LiteralPath $libSrc -PathType Container) {
    $libDst = Join-Path $stagePkg 'lib\rhenium'
    foreach ($archive in @('librhenium_std_core.a', 'librhenium_std_hosted.a', 'librhenium_os_runtime.a')) {
        $archivePath = Join-Path $libSrc $archive
        if (Test-Path -LiteralPath $archivePath -PathType Leaf) {
            New-Item -ItemType Directory -Force -Path $libDst | Out-Null
            Copy-Item -LiteralPath $archivePath -Destination (Join-Path $libDst $archive) -Force
            $includeLibs = '1'
        }
    }
}

# Stage optional C11 OS runtime shim and example programs.
$includeRuntime = '0'
$runtimeSrc = Join-Path $repoRoot 'runtime'
if (Test-Path -LiteralPath $runtimeSrc -PathType Container) {
    $runtimeDst = Join-Path $stagePkg 'runtime'
    foreach ($rf in @('rhenium_os.c', 'rhenium_os.h')) {
        $rfPath = Join-Path $runtimeSrc $rf
        if (Test-Path -LiteralPath $rfPath -PathType Leaf) {
            New-Item -ItemType Directory -Force -Path $runtimeDst | Out-Null
            Copy-Item -LiteralPath $rfPath -Destination (Join-Path $runtimeDst $rf) -Force
            $includeRuntime = '1'
        }
    }
}

$includeExamples = '0'
$examplesSrc = Join-Path $repoRoot 'examples'
if (Test-Path -LiteralPath $examplesSrc -PathType Container) {
    $examplesDst = Join-Path $stagePkg 'examples'
    foreach ($ef in (Get-ChildItem -LiteralPath $examplesSrc -File | Where-Object { $_.Extension -eq '.rhn' -or $_.Name -eq 'README.md' })) {
        New-Item -ItemType Directory -Force -Path $examplesDst | Out-Null
        Copy-Item -LiteralPath $ef.FullName -Destination (Join-Path $examplesDst $ef.Name) -Force
        $includeExamples = '1'
    }
}

# 1. Portable ZIP archive (root directory: rhenium-<ver>-windows-x86_64/)
$zipPath = Join-Path $outRoot "$pkgName.zip"
if (Test-Path -LiteralPath $zipPath) {
    Remove-Item -Force -LiteralPath $zipPath
}
Add-Type -AssemblyName System.IO.Compression.FileSystem
[System.IO.Compression.ZipFile]::CreateFromDirectory(
    $stageRoot,
    $zipPath,
    [System.IO.Compression.CompressionLevel]::Optimal,
    $false
)
Write-Host "Built portable ZIP: $zipPath"

if ($SkipMsi) {
    Write-Host 'Skipping MSI build (-SkipMsi).'
    exit 0
}
if ($isPrerelease -and -not $AllowPrereleaseMsi) {
    Write-Warning "Skipping MSI for prerelease version '$displayVersion' to avoid MSI ProductVersion/UpgradeCode collision with final $msiVersion (pass -AllowPrereleaseMsi to override)."
    exit 0
}

# 2. Native WiX v5 MSI installer (pinned version)
$wixCmd = Get-Command wix -ErrorAction SilentlyContinue
$needInstallWix = $true
if ($wixCmd) {
    $curVer = (& $wixCmd.Source --version 2>&1 | Out-String).Trim()
    if ($curVer -match "^$([regex]::Escape($WixVersion))(\+|$)") {
        $needInstallWix = $false
    }
}
if ($needInstallWix) {
    $dotnetCmd = Get-Command dotnet -ErrorAction SilentlyContinue
    if (-not $dotnetCmd) {
        throw "WiX v$WixVersion not found and dotnet CLI is unavailable. Install .NET 8+ SDK."
    }
    Write-Host "Installing pinned WiX v$WixVersion global tool..."
    & dotnet tool update --global wix --version $WixVersion
    if ($LASTEXITCODE -ne 0) {
        throw "dotnet tool update wix --version $WixVersion failed with exit code $LASTEXITCODE"
    }
    $toolsDir = Join-Path $HOME '.dotnet\tools'
    if (Test-Path -LiteralPath $toolsDir) {
        $env:PATH = "$toolsDir;$env:PATH"
    }
    $wixCmd = Get-Command wix -ErrorAction Stop
}

Write-Host "Ensuring WixToolset.UI.wixext/$WixVersion is installed..."
& $wixCmd.Source extension add -g "WixToolset.UI.wixext/$WixVersion"
if ($LASTEXITCODE -ne 0) {
    throw "wix extension add WixToolset.UI.wixext/$WixVersion failed with exit code $LASTEXITCODE"
}

$wxsPath = Join-Path $scriptDir 'rhenium.wxs'
$msiPath = Join-Path $outRoot "$pkgName.msi"
$wixpdbPath = Join-Path $outRoot "$pkgName.wixpdb"
if (Test-Path -LiteralPath $msiPath) {
    Remove-Item -Force -LiteralPath $msiPath
}

$wixArgs = @(
    'build',
    $wxsPath,
    '-arch', 'x64',
    '-ext', "WixToolset.UI.wixext/$WixVersion",
    '-d', "RheniumMsiVersion=$msiVersion",
    '-d', "RheniumDisplayVersion=$displayVersion",
    '-d', "StageDir=$stagePkg",
    '-d', "PkgDir=$scriptDir",
    '-d', "IncludeCImport=$IncludeCImport",
    '-d', "IncludeLibs=$includeLibs",
    '-d', "IncludeRuntime=$includeRuntime",
    '-d', "IncludeExamples=$includeExamples",
    '-pdbtype', 'none',
    '-o', $msiPath
)
Write-Host "Running: wix $($wixArgs -join ' ')"
& $wixCmd.Source @wixArgs
if ($LASTEXITCODE -ne 0) {
    throw "wix build failed with exit code $LASTEXITCODE"
}
if (Test-Path -LiteralPath $wixpdbPath) {
    Remove-Item -Force -LiteralPath $wixpdbPath
}
if (-not (Test-Path -LiteralPath $msiPath -PathType Leaf)) {
    throw "Expected MSI output not created: $msiPath"
}

# Run Windows Installer ICE validation when available on Windows.
Write-Host "Running WiX MSI validation on $msiPath..."
& $wixCmd.Source msi validate $msiPath
if ($LASTEXITCODE -ne 0) {
    throw "wix msi validate failed with exit code $LASTEXITCODE"
}

# Strictly extract generated MSI ProductCode for WinGet manifest automation via Win32 msi.dll.
Add-Type -TypeDefinition @'
using System;
using System.Runtime.InteropServices;
using System.Text;

public static class RheniumMsiProbe {
    [DllImport("msi.dll", CharSet = CharSet.Unicode)]
    private static extern uint MsiOpenDatabaseW(string szDatabasePath, IntPtr szPersist, out uint phDatabase);

    [DllImport("msi.dll", CharSet = CharSet.Unicode)]
    private static extern uint MsiDatabaseOpenViewW(uint hDatabase, string szQuery, out uint phView);

    [DllImport("msi.dll")]
    private static extern uint MsiViewExecute(uint hView, uint hRecord);

    [DllImport("msi.dll")]
    private static extern uint MsiViewFetch(uint hView, out uint phRecord);

    [DllImport("msi.dll", CharSet = CharSet.Unicode)]
    private static extern uint MsiRecordGetStringW(uint hRecord, uint iField, StringBuilder szValueBuf, ref uint pcchValueBuf);

    [DllImport("msi.dll")]
    private static extern uint MsiViewClose(uint hView);

    [DllImport("msi.dll")]
    private static extern uint MsiCloseHandle(uint hAny);

    public static string ReadProductCode(string msiPath) {
        uint hDb = 0, hView = 0, hRec = 0;
        try {
            uint rc = MsiOpenDatabaseW(msiPath, IntPtr.Zero, out hDb);
            if (rc != 0) throw new InvalidOperationException("MsiOpenDatabaseW failed: " + rc);
            rc = MsiDatabaseOpenViewW(hDb, "SELECT `Value` FROM `Property` WHERE `Property` = 'ProductCode'", out hView);
            if (rc != 0) throw new InvalidOperationException("MsiDatabaseOpenViewW failed: " + rc);
            rc = MsiViewExecute(hView, 0);
            if (rc != 0) throw new InvalidOperationException("MsiViewExecute failed: " + rc);
            rc = MsiViewFetch(hView, out hRec);
            if (rc != 0) throw new InvalidOperationException("MsiViewFetch failed: " + rc);
            uint cap = 256;
            var sb = new StringBuilder((int)cap);
            rc = MsiRecordGetStringW(hRec, 1, sb, ref cap);
            if (rc == 234) {
                cap += 1;
                sb = new StringBuilder((int)cap);
                rc = MsiRecordGetStringW(hRec, 1, sb, ref cap);
            }
            if (rc != 0) throw new InvalidOperationException("MsiRecordGetStringW failed: " + rc);
            return sb.ToString();
        } finally {
            if (hRec != 0) MsiCloseHandle(hRec);
            if (hView != 0) { MsiViewClose(hView); MsiCloseHandle(hView); }
            if (hDb != 0) MsiCloseHandle(hDb);
        }
    }
}
'@
$productCode = [RheniumMsiProbe]::ReadProductCode($msiPath)
if ($productCode -notmatch '^\{[0-9A-Fa-f]{8}-([0-9A-Fa-f]{4}-){3}[0-9A-Fa-f]{12}\}$') {
    throw "Unexpected ProductCode format in MSI: '$productCode'"
}
Set-Content -LiteralPath "$msiPath.productcode.txt" -Value $productCode -Encoding Ascii
Write-Host "MSI ProductCode: $productCode"
Write-Host "Built MSI installer: $msiPath"
