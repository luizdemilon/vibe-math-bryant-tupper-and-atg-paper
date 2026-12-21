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
            export ELAN_HOME="$PWD/.local/elan"
            export MATHLIB_CACHE_DIR="$PWD/.local/mathlib-cache"
            export MATHLIB_NO_CACHE_ON_UPDATE=1
          '';
        };
      });
}
