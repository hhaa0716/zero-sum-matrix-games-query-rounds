"""Strictly elaborate each distinct module in the eleven shipped projects and the bridge.

Only pinned third-party .olean files may be reused. Run with Python 3.11+.
All generated project objects go into a new build directory supplied by the caller.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time
import tomllib
import ctypes


def require(test, message):
    if not test:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def write(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf8")


def capture(cmd):
    return subprocess.check_output(cmd, text=True, encoding="utf8").strip()


def free_memory_gib():
    if os.name != "nt":
        return float("inf"), float("inf")
    class Status(ctypes.Structure):
        _fields_ = [("length", ctypes.c_ulong), ("load", ctypes.c_ulong),
                    *[(x, ctypes.c_ulonglong) for x in ("total", "avail", "commit", "freecommit",
                                                          "virtual", "freevirtual", "extended")]]
    status = Status()
    status.length = ctypes.sizeof(status)
    if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(status)):
        raise OSError("GlobalMemoryStatusEx failed")
    return status.avail / 2**30, status.freecommit / 2**30


def free_gib():
    return min(free_memory_gib())


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for key in ("formal", "packages", "bin", "out"):
        ap.add_argument("--" + key, type=Path, required=True)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--lean-threads", type=int, default=2)
    ap.add_argument("--import-read-retries", type=int, default=3,
                    help="Retry a failed read of an existing compiled dependency on Windows.")
    ap.add_argument("--resume", action="store_true", help="Resume this run's own checked sources and objects.")
    ap.add_argument("--min-free-gib", type=float, default=0,
                    help="On Windows, wait before launching a worker when free RAM or commit is below the threshold.")
    ap.add_argument("--min-ram-gib", type=float,
                    help="Separate physical RAM threshold; --min-free-gib remains the commit threshold.")
    ap.add_argument("--scale-at-gib", type=float,
                    help="Launch additional workers only after two high-headroom samples, one worker per interval.")
    args = ap.parse_args()
    formal, packages, bindir, base = [p.resolve() for p in (args.formal, args.packages, args.bin, args.out)]
    base.mkdir(parents=True, exist_ok=args.resume)
    objects, sources, logs = (base / name for name in ("objects", "sources", "logs"))
    for path in (objects, sources, logs):
        path.mkdir(exist_ok=args.resume)
    lean = bindir / ("lean.exe" if os.name == "nt" else "lean")
    version = capture([lean, "--version"])
    require("version 4.33.1," in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version, version)
    env = dict(os.environ)
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LAKE_PACKAGES_DIR"):
        env.pop(key, None)
    env["LEAN_NUM_THREADS"] = str(args.lean_threads)
    roots = sorted(c.parent for c in formal.rglob("lean-toolchain") if ".lake" not in c.parts)
    require(len(roots) == 11, f"unexpected project count {len(roots)}")
    paths = [str(objects)]
    def pins(project):
        return {v["name"]: v["rev"] for v in json.loads((project / "lake-manifest.json").read_bytes())["packages"] if v["type"] == "git"}
    lock = pins(formal / "project")
    require(len(lock) == 9, "wrong number of external packages")
    for name, rev in lock.items():
        package = packages / name
        require(capture(["git", "-C", package, "rev-parse", "HEAD"]) == rev, f"wrong revision {name}")
        require(capture(["git", "-C", package, "diff", "--name-only", "HEAD", "--"]) == "", f"tracked edits in {name}")
        lib = package / ".lake/build/lib/lean"
        if lib.is_dir():
            paths.append(str(lib))
    env["LEAN_PATH"] = os.pathsep.join(paths)
    catalog = {}
    projects = {}
    def insert(p):
        name = p.stem
        refs = catalog.setdefault(name, {"source_sha256": digest(p), "origins": []})
        require(refs["source_sha256"] == digest(p), f"different local modules share the name {name}")
        refs["origins"].append(p.relative_to(formal).as_posix())
        target = sources / p.name
        if args.resume:
            require(target.is_file() and digest(target) == digest(p), f"resume source mismatch in {p.name}")
        else:
            target.write_bytes(p.read_bytes())
    for root in roots:
        require((root / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1", f"wrong toolchain {root}")
        require(pins(root) == lock, f"different external locks in {root}")
        spec = tomllib.loads((root / "lakefile.toml").read_text(encoding="utf8"))
        local = sorted(root.glob("*.lean"))
        names = sorted(p.stem for p in local)
        listed = sorted({m for v in spec["lean_lib"] for m in v.get("roots", [v["name"]])})
        require(names == listed, f"unexpected roots in {root}")
        projects[root.relative_to(formal).as_posix()] = names
        for p in local:
            insert(p)
    insert(formal / "one-percent/revision/bridge/PairWholeWindow.lean")
    imports = {}
    for name in catalog:
        true_imports = re.findall(r"^\s*(?:(?:public|meta)\s+)*import\s+([\w.]+)", (sources / (name + ".lean")).read_text(encoding="utf-8-sig"), re.M)
        imports[name] = set(true_imports).intersection(catalog)
    metadata = {"toolchain": version, "external_commits": lock, "lake_projects": projects,
                "additional_source": "one-percent/revision/bridge/PairWholeWindow.lean", "source_modules": catalog,
                "local_module_count": len(catalog), "jobs": args.jobs, "strict_warnings": True}
    if args.resume:
        old = json.loads((base / "inventory.json").read_bytes())
        require(all(old[k] == metadata[k] for k in ("toolchain","external_commits","source_modules","lake_projects")),
                "source, toolchain, or external commits changed")
    else:
        write(base / "inventory.json", metadata)
    print(f"Preparing {len(catalog)} distinct local modules, {len(roots)} project roots plus one bridge", flush=True)
    receipts = base / "strict-receipts"
    receipts.mkdir(exist_ok=True)
    def record_success(name, info):
        write(receipts / (name + ".json"), info)
        return info
    def build(name):
        begin = time.monotonic()
        log = logs / (name + ".log")
        target = objects / (name + ".olean")
        command = [lean, "-j" + str(args.lean_threads), "-DwarningAsError=true", "-o", target, name + ".lean"]
        for attempt in range(max(0, args.import_read_retries) + 1):
            with log.open("wb") as dest:
                result = subprocess.run(command, cwd=sources, env=env, stdout=dest, stderr=subprocess.STDOUT)
            if result.returncode == 0:
                break
            diagnostic = log.read_text(encoding="utf8", errors="replace")
            match = re.search(r"failed to read file '([^']+\.olean(?:\.private|\.server)?)'", diagnostic)
            if (os.name != "nt" or attempt >= args.import_read_retries or not match
                    or not Path(match.group(1)).is_file()):
                break
            (logs / f"{name}.read-attempt-{attempt + 1}.txt").write_bytes(log.read_bytes())
            time.sleep(4 * (attempt + 1))
            while free_gib() < max(6.0, args.min_free_gib):
                time.sleep(2)
        require(result.returncode == 0 and target.is_file(), f"Failed {name}, see {log}: {log.read_text(encoding='utf8', errors='replace')[-1200:]}")
        return record_success(name, {"seconds": round(time.monotonic() - begin, 3), "olean_sha256": digest(target)})
    todo = set(catalog)
    done = {}
    if args.resume:
        # A child compiler was launched only after every imported project module
        # had returned exit 0 to the scheduler. This also recovers old receipts
        # from runs predating explicit per-module checkpoint files. Merely finding
        # an object without a receipt or a started dependent is insufficient.
        witnessed = set().union(*(imports[p.stem] for p in logs.glob("*.log") if p.stem in imports))
        for m in sorted(catalog):
            obj = objects / (m + ".olean")
            receipt = receipts / (m + ".json")
            if receipt.is_file():
                info = json.loads(receipt.read_bytes())
                require(obj.is_file() and digest(obj) == info["olean_sha256"], f"changed completed object {m}")
                done[m] = info
            elif m in witnessed:
                require(obj.is_file(), f"missing strictly compiled prerequisite {m}")
                done[m] = record_success(m, {"receipt": "strict_success_witnessed_by_started_dependent",
                                          "olean_sha256": digest(obj)})
        todo.difference_update(done)
        print(f"Resuming {len(done)} strictly compiled project objects from this run.", flush=True)
    pending = {}
    begin = time.monotonic()
    previous_headroom = 0.0
    last_extra = 0.0
    with ThreadPoolExecutor(args.jobs) as pool:
        while todo or pending:
            # Start high-fanout prerequisites first.
            ready = sorted((m for m in todo if imports[m] <= done.keys()),
                           key=lambda m: (-sum(m in x for x in imports.values()), m))
            capacity = args.jobs - len(pending)
            if args.min_free_gib > 0:
                ram, commit = free_memory_gib()
                margin = min(ram - (args.min_ram_gib if args.min_ram_gib is not None else args.min_free_gib),
                             commit - args.min_free_gib)
                capacity = min(capacity, int(margin / 2.5) + 1 if margin >= 0 else 0)
                if args.scale_at_gib is not None:
                    headroom = min(ram, commit)
                    if pending and (min(headroom, previous_headroom) < args.scale_at_gib
                                    or time.monotonic() - last_extra < 2):
                        capacity = 0
                    else:
                        capacity = min(capacity, 1)
                    previous_headroom = headroom
            for m in ready[:capacity]:
                last_extra = time.monotonic()
                pending[pool.submit(build, m)] = m
                todo.remove(m)
            if not pending and ready:
                time.sleep(2)
                continue
            require(pending, "cyclic imports")
            for fut in wait(pending, timeout=2 if args.scale_at_gib is not None else None,
                            return_when=FIRST_COMPLETED).done:
                name = pending.pop(fut)
                done[name] = fut.result()
                if len(done) % 25 == 0:
                    print(f"{len(done)}/{len(catalog)} in {time.monotonic()-begin:.0f}s", flush=True)
    report = {"completed_utc": datetime.now(timezone.utc).isoformat(), "toolchain": version,
              "local_modules_from_source": len(done), "elapsed_seconds": round(time.monotonic()-begin, 2),
              "inventory_sha256": digest(base / "inventory.json"), "modules": dict(sorted(done.items()))}
    write(base / "rebuild.json", report)
    print(f"Completed {len(done)} modules from source.", flush=True)


if __name__ == "__main__":
    main()
