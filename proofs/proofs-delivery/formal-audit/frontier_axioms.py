"""Inspect the bodies of every local declaration occurrence, including repeated names."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess

from rebuild import capture, digest, require, write


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for k in ("build","bin","packages","out"):
        ap.add_argument("--"+k, type=Path, required=True)
    args = ap.parse_args()
    base, bindir, packages, out = (p.resolve() for p in (args.build,args.bin,args.packages,args.out))
    out.mkdir(parents=True, exist_ok=False)
    inventory = json.loads((base/"inventory.json").read_bytes())
    build = json.loads((base/"rebuild.json").read_bytes())
    names = sorted(inventory["source_modules"])
    libraries = [base/"objects"]
    tool = bindir/("lean.exe" if os.name == "nt" else "lean")
    require(capture([tool,"--version"]) == inventory["toolchain"], "toolchain mismatch")
    for pkg,rev in inventory["external_commits"].items():
        p = packages/pkg
        require(capture(["git","-C",p,"rev-parse","HEAD"]) == rev, f"revision mismatch for {pkg}")
        lib = p/".lake/build/lib/lean"
        if lib.is_dir():
            libraries.append(lib)
    for n in names:
        require(digest(libraries[0]/(n+".olean")) == build["modules"][n]["olean_sha256"], f"changed object {n}")
    template = Path(__file__).with_name("FrontierAxioms.lean.in")
    src = out/"RawFrontier.lean"
    module_names = "#[" + ",".join("`"+n for n in names) + "]"
    src.write_text("import Lean.Util.CollectAxioms\n"+"".join("import "+n+"\n" for n in names)
                   +template.read_text(encoding="utf8").replace("__MODULES__",module_names),encoding="utf8")
    env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,libraries)),LEAN_NUM_THREADS="1")
    with (out/"frontier.log").open("wb") as f:
        p = subprocess.run([tool,"-j1","-DwarningAsError=true",src.name],cwd=out,env=env,stdout=f,stderr=subprocess.STDOUT)
    raw = (out/"frontier.log").read_text(encoding="utf8").strip()
    require(p.returncode==0,raw[-1500:])
    match = re.fullmatch(r"raw frontier OK: (\d+) modules, (\d+) declaration occurrences, (\d+) distinct names, (\d+) external constants, (\d+) unsafe or partial occurrences",raw)
    require(match is not None and int(match[1])==len(names),"incomplete output")
    report = dict(zip(("modules","occurrences","distinct_names","external_names","unsafe_or_partial"),map(int,match.groups())))
    report.update(template_sha256=digest(template),toolchain=inventory["toolchain"],source_sha256=digest(src))
    write(out/"frontier.json",report)
    print(raw)


if __name__ == "__main__":
    main()
