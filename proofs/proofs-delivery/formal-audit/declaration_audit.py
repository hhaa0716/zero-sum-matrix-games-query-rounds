"""Ask Lean for the transitive axiom set of each named local declaration."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import time

from rebuild import capture, digest, free_memory_gib, require, write


BODY = r"""
open Lean
run_cmd do
  let env ← getEnv
  let names : Array String := __NAMES__
  for moduleName in names do
    let some idx := env.getModuleIdx? moduleName.toName | throwError "missing named module {moduleName}"
    let data := env.header.moduleData[idx.toNat]!
    IO.println s!"M\t{moduleName}\t{data.constNames.size}"
    for n in data.constNames do
      let some ci := env.find? n | throwError "missing declaration {n}"
      let axs ← Lean.collectAxioms n
      let kind := match ci with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | .defnInfo _ => "definition"
        | .opaqueInfo _ => "opaque"
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "constructor"
        | .recInfo _ => "recursor"
        | .quotInfo _ => "quotient"
      let a := String.intercalate "," (axs.toList.map toString)
      IO.println s!"A\t{moduleName}\t{n}\t{kind}\t{ci.isUnsafe || ci.isPartial}\t{a}"
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for k in ("build", "bin", "packages", "out"):
        parser.add_argument("--"+k, type=Path, required=True)
    parser.add_argument("--group-size", type=int, default=64)
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--min-free-gib", type=float, default=5)
    parser.add_argument("--modules", nargs="+", help="Limit to a smoke-test subset.")
    args = parser.parse_args()
    build, bindir, packages, out = (p.resolve() for p in (args.build,args.bin,args.packages,args.out))
    out.mkdir(parents=True, exist_ok=args.resume)
    inventory = json.loads((build/"inventory.json").read_bytes())
    allnames = sorted(args.modules or inventory["source_modules"])
    if not args.modules:
        require((build/"rebuild.json").is_file(), "finish strict local build first")
    lean = bindir / ("lean.exe" if os.name == "nt" else "lean")
    require(capture([lean,"--version"]) == inventory["toolchain"], "wrong toolchain")
    libs = [build/"objects"]
    for pkg, rev in inventory["external_commits"].items():
        root = packages / pkg
        require(capture(["git","-C",root,"rev-parse","HEAD"]) == rev, f"changed package {pkg}")
        lib = root/".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(lib)
    env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,libs)),LEAN_NUM_THREADS="1")
    allow = {"propext","Classical.choice","Quot.sound"}
    rows = {}
    for i in range(0,len(allnames),args.group_size):
        group = allnames[i:i+args.group_size]
        prefix = f"AxiomGroup{i//args.group_size:03d}"
        src = out / (prefix+".lean")
        proof = out / (prefix+".json")
        src_text = "import Lean.Util.CollectAxioms\n"+"".join("import "+m+"\n" for m in group)
        src_text += BODY.replace("__NAMES__","#["+ ",".join(json.dumps(m) for m in group)+"]")
        hashes = {m:digest(libs[0]/(m+".olean")) for m in group}
        require(all(hashes[m] == json.loads((build/"strict-receipts"/(m+".json")).read_bytes())["olean_sha256"]
                    for m in group), "source build receipt mismatch")
        if args.resume and proof.exists():
            data = json.loads(proof.read_bytes())
            require(data["objects"] == hashes and src.read_text(encoding="utf8") == src_text, "changed audit group")
            rows.update(data["declarations"])
            continue
        src.write_text(src_text,encoding="utf8")
        while min(free_memory_gib()) < args.min_free_gib:
            time.sleep(2)
        logfile = out/(prefix+".log")
        with logfile.open("wb") as f:
            run = subprocess.run([lean,"-j1","-DwarningAsError=true",src.name],cwd=out,env=env,stdout=f,stderr=subprocess.STDOUT)
        raw = logfile.read_text(encoding="utf8",errors="replace")
        require(run.returncode == 0,raw[-1000:])
        totals = {}
        items = {m:{} for m in group}
        for line in raw.splitlines():
            fields = line.split("\t")
            if fields[0] == "M" and len(fields) == 3:
                totals[fields[1]] = int(fields[2])
            elif fields[0] == "A" and len(fields) == 6:
                _, m, name, kind, outside, axioms = fields
                deps = [] if not axioms else axioms.split(",")
                require(name not in items[m] and kind != "axiom" and set(deps) <= allow,
                        f"unexpected declaration {m}/{name}, kind={kind}, axioms={deps}")
                items[m][name] = {"kind":kind, "axioms":deps, "unsafe_or_partial":outside=="true"}
            else:
                raise ValueError(f"unrecognized output {line}")
        require(totals == {m:len(xs) for m,xs in items.items()}, "declaration count mismatch")
        require(all(hashes[m] == digest(libs[0]/(m+".olean")) for m in group), "object changed during audit")
        write(proof,{"objects":hashes,"declarations":items})
        rows.update(items)
        print(f"{len(rows)} modules, {sum(map(len,rows.values()))} complete declaration checks", flush=True)
    write(out/"declarations.json",{"toolchain":inventory["toolchain"],"allowed_axioms":sorted(allow),
          "modules":len(rows),"declaration_records":sum(map(len,rows.values())),
          "theorem_records":sum(info["kind"]=="theorem" for vals in rows.values() for info in vals.values()),
          "declarations":rows})


if __name__ == "__main__":
    main()
