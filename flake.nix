{
  description = "Bryant–Tupper diversities in Lean";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";
    flake-utils.url = "github:numtide/flake-utils";
  };

  outputs = { nixpkgs, flake-utils, ... }:
    flake-utils.lib.eachDefaultSystem (system:
      let pkgs = nixpkgs.legacyPackages.${system};
      in {
        devShells.default = pkgs.mkShell {
          packages = with pkgs; [ elan git curl python3 zstd ];
          # Let elan follow lean-toolchain, including in the separate adapter.
          shellHook = ''
            # Select the runtime pool on the host when entering the shell.
            # On hybrid Macs start with the performance-core count. This
            # sizes the pool and leaves thread placement to the OS.
            if [ -z "''${LEAN_NUM_THREADS:-}" ]; then
              LEAN_NUM_THREADS="$(/usr/sbin/sysctl -n hw.perflevel0.physicalcpu 2>/dev/null || true)"
              if [ -z "$LEAN_NUM_THREADS" ]; then
                LEAN_NUM_THREADS="$(python3 -c 'import os
print(max(1, len(os.sched_getaffinity(0)) if hasattr(os, "sched_getaffinity") else os.cpu_count() or 1))')"
              fi
              export LEAN_NUM_THREADS
            fi
            # Each concurrent compiler loads its own environment.
            if [ -z "''${ATG_BUILD_JOBS:-}" ]; then
              ATG_BUILD_JOBS="$(python3 -c 'import os
ram = os.sysconf("SC_PHYS_PAGES") * os.sysconf("SC_PAGE_SIZE")
print(2 if int(os.environ["LEAN_NUM_THREADS"]) > 1 and ram >= 16 * 1024**3 else 1)')"
              export ATG_BUILD_JOBS
            fi
            export ATG_SUPPLEMENT_JOBS="''${ATG_SUPPLEMENT_JOBS:-$ATG_BUILD_JOBS}"
            export ELAN_HOME="$PWD/.local/elan"
            export MATHLIB_CACHE_DIR="$PWD/.local/mathlib-cache"
            export MATHLIB_NO_CACHE_ON_UPDATE=1
          '';
        };
      });
}
