# SPDX-License-Identifier: Apache-2.0 OR MIT
# Copyright (c) 2026-2027 Stanislav Pidhorskyi and Rhenium contributors
#
# Portable RPM specification for Rhenium prebuilt manylinux_2_28 binaries.
# Designed for clean installation across Fedora 38-44, RHEL/Rocky/AlmaLinux 8/9/10,
# CentOS Stream 9/10, and openSUSE without distro-specific library dependencies.

%global debug_package %{nil}
%global _build_id_links none

# Use universally supported XZ payload (works on RPM 4.8+ across EL8/9/10, Fedora, openSUSE)
%global _binary_payload w6.xzdio

# Do not let host rpmbuild strip/rewrite already-audited portable binaries
%global __os_install_post %{nil}

# Suppress bogus or non-portable shared-library auto-requires; binaries are audited
# by audit_portable_elf.sh to require ONLY core glibc <= 2.28.
%global __requires_exclude ^(libLLVM|libclang|libstdc\+\+|libgcc_s|libzstd|libz\.so|libtinfo|libncurses|libedit|libxml2|libffi).*$
AutoReqProv:    no

%{!?rhenium_version: %global rhenium_version 0.1.0}
%{!?rhenium_release: %global rhenium_release 1}
%{!?rhenium_bin_dir: %global rhenium_bin_dir %{_builddir}/bin}
%{!?rhenium_std_ifaces_dir: %global rhenium_std_ifaces_dir %{nil}}
%{!?rhenium_lib_dir: %global rhenium_lib_dir %{nil}}
%{!?rhenium_src_dir: %global rhenium_src_dir %{_builddir}/src}
%{!?rhenium_min_glibc: %global rhenium_min_glibc 2.28}

Name:           rhenium
Version:        %{rhenium_version}
Release:        %{rhenium_release}
Summary:        Statically verified systems programming language toolchain
License:        (Apache-2.0 OR MIT) AND Apache-2.0 WITH LLVM-exception AND NCSA AND BSD-3-Clause AND BSD-2-Clause AND Zlib AND Unicode-DFS-2015 AND GPL-3.0-or-later WITH GCC-exception-3.1
URL:            https://rhenium-lang.org
Packager:       Rhenium Maintainers <packages@rhenium-lang.org>

Provides:       bundled(llvm)
Provides:       bundled(zstd)
Provides:       bundled(zlib)
Provides:       bundled(libstdc++)

# Universal core glibc requirement satisfied by Fedora, RHEL/Rocky/Alma 8+, and openSUSE
Requires:       libc.so.6(GLIBC_%{rhenium_min_glibc})(64bit)
Recommends:     gcc
Recommends:     binutils

%description
Rhenium compiles bounds- and overflow-proved systems code directly to native
object files and executables with zero runtime bounds checks and no runtime
library, plus offline-verifiable proof certificates.

This package installs rheniumc, rhenium-fmt, rhenium-lsp, rhenium-verify-cert,
rhenium-doc, rhenium-c-import, the verified standard library sources, and
example programs.

%prep
# Binaries and assets are pre-built and audited before rpmbuild is invoked.

%build
# Pre-built self-contained manylinux_2_28 binaries (STATIC_LLVM=1).

%install
rm -rf %{buildroot}
install -d -m 0755 %{buildroot}%{_bindir}
install -d -m 0755 %{buildroot}%{_datadir}/rhenium/std/core
install -d -m 0755 %{buildroot}%{_datadir}/rhenium/runtime
install -d -m 0755 %{buildroot}%{_docdir}/rhenium/examples
install -d -m 0755 %{buildroot}%{_licensedir}/rhenium

for bin in rheniumc rhenium-fmt rhenium-lsp rhenium-verify-cert rhenium-doc rhenium-c-import; do
  install -m 0755 "%{rhenium_bin_dir}/${bin}" "%{buildroot}%{_bindir}/${bin}"
done

if [ -d "%{rhenium_src_dir}/std" ]; then
  for f in "%{rhenium_src_dir}/std/"*.rhn; do
    [ -f "$f" ] || continue
    install -m 0644 "$f" "%{buildroot}%{_datadir}/rhenium/std/$(basename "$f")"
  done
  for f in "%{rhenium_src_dir}/std/core/"*.rhn; do
    [ -f "$f" ] || continue
    install -m 0644 "$f" "%{buildroot}%{_datadir}/rhenium/std/core/$(basename "$f")"
  done
fi

: > %{_builddir}/rhenium-extra.files

if [ -n "%{rhenium_std_ifaces_dir}" ] && [ -d "%{rhenium_std_ifaces_dir}" ]; then
  has_ifaces=0
  for f in "%{rhenium_std_ifaces_dir}/"*.rhi "%{rhenium_std_ifaces_dir}/"*.rhidoc; do
    [ -f "$f" ] || continue
    if [ "$has_ifaces" -eq 0 ]; then
      install -d -m 0755 %{buildroot}%{_datadir}/rhenium/std/ifaces
      printf '%s %s\n' '%%dir' "%{_datadir}/rhenium/std/ifaces" >> %{_builddir}/rhenium-extra.files
      has_ifaces=1
    fi
    base="$(basename "$f")"
    install -m 0644 "$f" "%{buildroot}%{_datadir}/rhenium/std/ifaces/${base}"
    printf '%s\n' "%{_datadir}/rhenium/std/ifaces/${base}" >> %{_builddir}/rhenium-extra.files
  done
fi

if [ -n "%{rhenium_lib_dir}" ] && [ -d "%{rhenium_lib_dir}" ]; then
  has_libs=0
  for lib in librhenium_std_core.a librhenium_std_hosted.a librhenium_os_runtime.a; do
    if [ -f "%{rhenium_lib_dir}/${lib}" ]; then
      if [ "$has_libs" -eq 0 ]; then
        install -d -m 0755 %{buildroot}%{_prefix}/lib/rhenium
        printf '%s %s\n' '%%dir' "%{_prefix}/lib/rhenium" >> %{_builddir}/rhenium-extra.files
        has_libs=1
      fi
      install -m 0644 "%{rhenium_lib_dir}/${lib}" "%{buildroot}%{_prefix}/lib/rhenium/${lib}"
      printf '%s\n' "%{_prefix}/lib/rhenium/${lib}" >> %{_builddir}/rhenium-extra.files
    fi
  done
fi

if [ -d "%{rhenium_src_dir}/runtime" ]; then
  for f in rhenium_os.c rhenium_os.h; do
    if [ -f "%{rhenium_src_dir}/runtime/${f}" ]; then
      install -m 0644 "%{rhenium_src_dir}/runtime/${f}" "%{buildroot}%{_datadir}/rhenium/runtime/${f}"
    fi
  done
fi

if [ -d "%{rhenium_src_dir}/examples" ]; then
  for f in "%{rhenium_src_dir}/examples/"*.rhn "%{rhenium_src_dir}/examples/README.md"; do
    [ -f "$f" ] || continue
    install -m 0644 "$f" "%{buildroot}%{_docdir}/rhenium/examples/$(basename "$f")"
  done
fi

for doc in README.md GOVERNANCE.md; do
  if [ -f "%{rhenium_src_dir}/${doc}" ]; then
    install -m 0644 "%{rhenium_src_dir}/${doc}" "%{buildroot}%{_docdir}/rhenium/${doc}"
  fi
done

for lic in LICENSE-APACHE LICENSE-MIT THIRD_PARTY_NOTICES.md; do
  if [ -f "%{rhenium_src_dir}/${lic}" ]; then
    install -m 0644 "%{rhenium_src_dir}/${lic}" "%{buildroot}%{_licensedir}/rhenium/${lic}"
    install -m 0644 "%{rhenium_src_dir}/${lic}" "%{buildroot}%{_docdir}/rhenium/${lic}"
  fi
done

%files -f %{_builddir}/rhenium-extra.files
%defattr(-,root,root,-)
%{_bindir}/rheniumc
%{_bindir}/rhenium-fmt
%{_bindir}/rhenium-lsp
%{_bindir}/rhenium-verify-cert
%{_bindir}/rhenium-doc
%{_bindir}/rhenium-c-import
%dir %{_datadir}/rhenium
%dir %{_datadir}/rhenium/std
%dir %{_datadir}/rhenium/std/core
%{_datadir}/rhenium/std/*.rhn
%{_datadir}/rhenium/std/core/*.rhn
%dir %{_datadir}/rhenium/runtime
%{_datadir}/rhenium/runtime/rhenium_os.c
%{_datadir}/rhenium/runtime/rhenium_os.h
%dir %{_docdir}/rhenium
%dir %{_docdir}/rhenium/examples
%{_docdir}/rhenium/examples/*
%{_docdir}/rhenium/README.md
%{_docdir}/rhenium/GOVERNANCE.md
%{_docdir}/rhenium/THIRD_PARTY_NOTICES.md
%{_docdir}/rhenium/LICENSE-APACHE
%{_docdir}/rhenium/LICENSE-MIT
%dir %{_licensedir}/rhenium
%license %{_licensedir}/rhenium/LICENSE-APACHE
%license %{_licensedir}/rhenium/LICENSE-MIT
%license %{_licensedir}/rhenium/THIRD_PARTY_NOTICES.md

%changelog
* Fri Jan 01 2027 Rhenium Maintainers <packages@rhenium-lang.org> - 0.1.0-1
- Initial portable Linux (manylinux_2_28) RPM release for Rhenium.
