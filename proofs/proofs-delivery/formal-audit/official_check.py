"""Cross-check selected central modules with the release's leanchecker CLI."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import time

from rebuild import capture, digest, free_memory_gib, require, write


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for k in ("build","bin","packages","out"):
        ap.add_argument("--"+k,type=Path,required=True)
    ap.add_argument("--modules",nargs="+",default=["FrontAllPrecision","CrossMain","PairWholeWindow","TightValueMain"])
    ap.add_argument("--min-free-gib",type=float,default=7.5)
    ap.add_argument("--resume", action="store_true")
    args = ap.parse_args()
    build,bindir,packages,out = (p.resolve() for p in (args.build,args.bin,args.packages,args.out))
    out.mkdir(parents=True,exist_ok=args.resume)
    ext = ".exe" if os.name == "nt" else ""
    checker = bindir/("leanchecker"+ext)
    inventory = json.loads((build/"inventory.json").read_bytes())
    require(capture([bindir/("lean"+ext),"--version"]) == inventory["toolchain"],"wrong toolchain")
    libs = [build/"objects"]
    for pkg,rev in inventory["external_commits"].items():
        p = packages/pkg
        require(capture(["git","-C",p,"rev-parse","HEAD"])==rev, f"wrong commit for {pkg}")
        lib = p/".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(lib)
    env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,libs)), LEAN_NUM_THREADS="1")
    result = {}
    for mod in args.modules:
        require(mod in inventory["source_modules"], f"unknown target {mod}")
        receipt_file = build/"strict-receipts"/(mod+".json")
        require(receipt_file.is_file(),f"{mod} has not completed compilation")
        expected = json.loads(receipt_file.read_bytes())["olean_sha256"]
        require(digest(libs[0]/(mod+".olean"))==expected,f"changed object for {mod}")
        log = out/(mod+".log")
        record = out/(mod+".json")
        if args.resume and record.exists():
            stored = json.loads(record.read_bytes())
            require(stored["olean_sha256"]==expected and digest(log)==stored["log_sha256"],"changed cross-check")
            result[mod]=stored
            continue
        while min(free_memory_gib()) < args.min_free_gib:
            time.sleep(2)
        with log.open("wb") as f:
            proc = subprocess.run([checker,"--verbose",mod],cwd=out,env=env,stdout=f,stderr=subprocess.STDOUT)
        text = log.read_text(encoding="utf8",errors="replace")
        require(proc.returncode==0 and ("replaying "+mod) in text.splitlines(), text[-700:])
        result[mod]={"olean_sha256":expected,"log_sha256":digest(log),"exit_code":0}
        write(record,result[mod])
        print(f"official leanchecker: {mod}",flush=True)
    write(out/"official-cross-check.json",{"toolchain":inventory["toolchain"],"modules":result})


if __name__=="__main__":
    main()
