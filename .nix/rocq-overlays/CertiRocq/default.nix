{
  lib,
  mkCoqDerivation,
  coq,
  wasmcert,
  compcert,
  metarocq-erasure-plugin,
  metarocq-safechecker-plugin,
  ExtLib,
  version ? null,
}:

with lib;
mkCoqDerivation {
  pname = "CertiRocq";
  owner = "CertiRocq";
  repo = "certirocq";
  opam-name = "rocq-certirocq";
  mlPlugin = true;

  inherit version;
  defaultVersion =
    let
      case = coq: mr: wc: out: {
        cases = [
          coq
          mr
          wc
        ];
        inherit out;
      };
    in
    lib.switch
      [
        coq.coq-version
        metarocq-erasure-plugin.version
        wasmcert.version
      ]
      [
        (case "9.1" "1.5.1-9.1" "2.2.0" "0.9.1+9.1")
      ]
      null;
  release = {
    "0.9.1+9.1".hash = "sha256-YsweBaoq8+QG63e7Llp/4bHldAFnSQSyMumJkb+Bsp0=";
  };
  releaseRev = v: "v${v}";

  propagatedBuildInputs = [
    wasmcert
    compcert
    ExtLib
    metarocq-erasure-plugin
    metarocq-safechecker-plugin
  ];

  useDune = true;

  configurePhase = ''
    for f in plugins/plugin/extraction.v plugins/cplugin/extraction.v; do
      grep -q 'Archi.ptr64' "''$f" || \
        sed -i '0,/^Separate Extraction/s//Extract Inlined Constant Archi.ptr64 => "true".\n&/' "''$f"
    done
  '';

  buildPhase = ''
    dune build ''${enableParallelBuilding:+-j $NIX_BUILD_CORES} @@compiler
    dune test ''${enableParallelBuilding:+-j $NIX_BUILD_CORES} tests/programs tests/closures tests/axioms tests/ffi tests/ocaml bootstrap
  '';

  installPhase = ''
    echo installing nothing
    # Make an output directory rather than a file, so this is more friendly to buildEnv
    mkdir $out
  '';

  meta = {
    description = "CertiRocq";
    maintainers = with maintainers; [
      womeier
      _4ever2
    ];
    license = licenses.mit;
  };
}
