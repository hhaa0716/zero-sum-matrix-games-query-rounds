"""Kernel-replay strict build outputs in small groups; may follow a running rebuild."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import subprocess
import time

from rebuild import capture, digest, free_gib, require, write


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for key in ("build", "bin", "packages", "out"):
        ap.add_argument("--" + key, type=Path, required=True)
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--group-size", type=int, default=8)
    ap.add_argument("--min-free-gib", type=float, default=5)
    ap.add_argument("--resume", action="store_true")
    args = ap.parse_args()
    base, bindir, packages, out = (p.resolve() for p in (args.build, args.bin, args.packages, args.out))
    out.mkdir(parents=True, exist_ok=args.resume)
    inventory = json.loads((base / "inventory.json").read_bytes())
    lean = bindir / ("lean.exe" if os.name == "nt" else "lean")
    require(capture([lean, "--version"]) == inventory["toolchain"], "different Lean toolchain")
    libs = [base / "objects"]
    for pkg, rev in inventory["external_commits"].items():
        require(capture(["git", "-C", packages / pkg, "rev-parse", "HEAD"]) == rev, f"changed {pkg}")
        lib = packages / pkg / ".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(lib)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)), LEAN_NUM_THREADS="1")
    for key in ("LEAN_SRC_PATH", "LAKE_PACKAGES_DIR"):
        env.pop(key, None)
    expected = set(inventory["source_modules"])
    done = {}
    if args.resume:
        for receipt in out.glob("group-*.json"):
            data = json.loads(receipt.read_bytes())
            for name, fingerprint in data.items():
                require(name in expected and name not in done, f"unexpected or duplicate module {name}")
                require(digest(libs[0] / (name + ".olean")) == fingerprint, f"changed module {name}")
                done[name] = fingerprint
    grouped = set(done)
    next_id = max([int(p.stem.split("-")[1]) for p in out.glob("group-*.lean")] + [-1]) + 1

    def verify(idx, entries):
        stem = f"group-{idx:04d}"
        command = ["import LeanChecker", "open Lean", "#eval do"]
        for name, fingerprint in entries.items():
            require(name.isidentifier(), f"invalid module {name}")
            require(digest(libs[0] / (name + ".olean")) == fingerprint, f"object changed {name}")
            command.extend([f"  replayFromImports `{name}", f'  IO.println "replayed {name}"'])
        source = out / (stem + ".lean")
        source.write_text("\n".join(command) + "\n", encoding="utf8")
        log = out / (stem + ".log")
        with log.open("wb") as f:
            run = subprocess.run([lean, "-j1", "-DwarningAsError=true", source.name], cwd=out,
                                 env=env, stdout=f, stderr=subprocess.STDOUT)
        results = log.read_text(encoding="utf8", errors="replace").splitlines()
        require(run.returncode == 0 and results == ["replayed " + n for n in entries],
                f"kernel replay failed for {stem}: {results[-4:]}")
        for name, fingerprint in entries.items():
            require(digest(libs[0] / (name + ".olean")) == fingerprint, f"object changed during replay {name}")
        write(out / (stem + ".json"), entries)
        return entries

    active = {}
    with ThreadPoolExecutor(args.jobs) as pool:
        while set(done) != expected:
            if len(active) < args.jobs and free_gib() >= args.min_free_gib:
                ready = sorted(p.stem for p in (base / "strict-receipts").glob("*.json")
                               if p.stem not in grouped and p.stem in expected)
                if ready:
                    names = ready[:args.group_size]
                    entries = {n: json.loads((base / "strict-receipts" / (n+".json")).read_bytes())["olean_sha256"]
                               for n in names}
                    active[pool.submit(verify, next_id, entries)] = next_id
                    next_id += 1
                    grouped.update(names)
                    continue
            if not active:
                time.sleep(2)
                continue
            for fut in wait(active, timeout=2, return_when=FIRST_COMPLETED).done:
                idx = active.pop(fut)
                done.update(fut.result())
                print(f"replayed {len(done)}/{len(expected)}, group {idx}", flush=True)
    write(out / "replay.json", {"completed_utc": datetime.now(timezone.utc).isoformat(),
          "method":"Lean.replayFromImports", "toolchain":inventory["toolchain"],
          "module_count":len(done), "modules":dict(sorted(done.items()))})


if __name__ == "__main__":
    main()
