"""Strictly build and kernel-check the first-read to original-model bridge."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

from rebuild import capture, digest, require, write


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for key in ("build", "packages", "bin", "out"):
        ap.add_argument("--"+key, type=Path, required=True)
    args = ap.parse_args()
    build, packages, bindir, out = (p.resolve() for p in (args.build,args.packages,args.bin,args.out))
    out.mkdir(parents=True, exist_ok=False)
    inventory = json.loads((build / "inventory.json").read_bytes())
    lean = bindir / ("lean.exe" if os.name == "nt" else "lean")
    require(capture([lean,"--version"]) == inventory["toolchain"], "wrong toolchain")
    paths = [out, build / "objects"]
    for n, rev in inventory["external_commits"].items():
        pkg = packages / n
        require(capture(["git","-C",pkg,"rev-parse","HEAD"]) == rev, f"mismatched package {n}")
        lib = pkg / ".lake/build/lib/lean"
        if lib.is_dir():
            paths.append(lib)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,paths)), LEAN_NUM_THREADS="1")
    name = "FirstReadNormalForm"
    src = Path(__file__).resolve().with_name(name+".lean")
    shutil.copyfile(src, out/src.name)
    def run(command, logfile):
        with (out/logfile).open("wb") as f:
            p = subprocess.run(command, cwd=out, env=env, stdout=f, stderr=subprocess.STDOUT)
        raw = (out/logfile).read_text(encoding="utf8", errors="replace")
        require(p.returncode == 0, raw)
        return raw
    raw = run([lean,"-j1","-DwarningAsError=true","-o",name+".olean",src.name],"compile.log")
    axioms = {n: sorted(a.split(", ")) for n,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",raw)}
    required = {"Paper01.FirstReadNormalForm."+n for n in ("normalize","expected_count_and_success","firstRead_to_original")}
    require(set(axioms) == required and all(set(ax) <= {"propext","Classical.choice","Quot.sound"} for ax in axioms.values()),
            "missing or unexpected theorem axioms")
    (out / "ReplayFirstRead.lean").write_text('import LeanChecker\nopen Lean\n#eval do\n'
        '  replayFromImports `FirstReadNormalForm\n  IO.println "replayed FirstReadNormalForm"\n',encoding="utf8")
    check = run([lean,"-j1","-DwarningAsError=true","ReplayFirstRead.lean"],"kernel.log")
    require(check.strip() == "replayed FirstReadNormalForm", "missing kernel replay message")
    write(out/"verification.json",{"toolchain":inventory["toolchain"],"source_sha256":digest(src),
          "object_sha256":digest(out/(name+".olean")), "kernel_replay":True,"theorem_axioms":axioms})
    print(check.strip(),len(required),"public declarations")


if __name__ == "__main__":
    main()
