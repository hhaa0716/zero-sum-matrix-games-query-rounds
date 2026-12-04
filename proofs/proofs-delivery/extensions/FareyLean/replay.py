"""Rebuild these addenda and replay their declarations against a built frozen library."""
import argparse
from contextlib import nullcontext
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import time


def order_sources(sources):
    pending = dict(sources)
    done = []
    while pending:
        ready = [name for name, code in pending.items()
                 if not any(dep in pending for line in code.splitlines()
                            if line.startswith("import ") for dep in line.split()[1:])]
        if not ready:
            raise ValueError("Cycle between proof modules")
        for name in sorted(ready):
            pending.pop(name)
            done.append(name)
    return done


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def save(path, value):
    pending = path.with_suffix(".new")
    pending.write_text(json.dumps(value, ensure_ascii=False, indent=2), encoding="utf8")
    pending.replace(path)


def frozen_libraries(root):
    for folder, children, names in os.walk(root):
        children[:] = sorted(c for c in children if c not in {".lake", ".git"})
        if "lakefile.toml" in names:
            yield Path(folder) / ".lake/build/lib/lean"


def run_stage(command, cwd, env, directory, stage):
    for attempt in range(1, 5):
        result = subprocess.run(command, cwd=cwd, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        output = result.stdout.decode("utf8", errors="replace")
        (directory / (stage + ".log")).write_text(output, encoding="utf8")
        if result.returncode == 0:
            return output
        print(output, end="", file=sys.stderr, flush=True)
        (directory / (stage + f".failed-{time.time_ns()}.log")).write_text(output, encoding="utf8")
        transient = any(word in output.lower() for word in
                        ("failed to read file", "bad_alloc", "out of memory", "failed to allocate"))
        if attempt == 4 or not transient:
            raise RuntimeError(f"{stage} exited with status {result.returncode}")
        time.sleep(5 * attempt)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-bin", required=True, type=Path)
    parser.add_argument("--frozen", required=True, type=Path,
                        help="The formal directory containing the built frozen projects")
    parser.add_argument("--packages", required=True, type=Path,
                        help="The pinned third-party .lake/packages directory")
    parser.add_argument("--lib", action="append", default=[], type=Path,
                        help="Additional .olean directory, for a non-Lake frozen rebuild")
    parser.add_argument("--report", required=True, type=Path)
    parser.add_argument("--work-dir", type=Path,
                        help="Keep objects and logs here. Resume the same source and library configuration.")
    parser.add_argument("--target", action="append", default=[],
                        help="Build a chosen module and its local imports; may be repeated")
    args = parser.parse_args()
    direct = [p.resolve() for p in args.lib]
    built = list(frozen_libraries(args.frozen))
    external = [p / ".lake/build/lib/lean" for p in sorted(args.packages.iterdir())]
    root = Path(__file__).resolve().parent
    lean = (args.lean_bin / ("lean.exe" if os.name == "nt" else "lean")).resolve()
    version = subprocess.check_output([str(lean), "--version"], text=True, encoding="utf8").strip()
    if "4.33.1" not in version or "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise ValueError("Toolchain does not match the frozen Lean revision")
    sources = {p.stem: p.read_text(encoding="utf8") for p in root.glob("*.lean")}
    if not sources:
        raise ValueError("No sources found")
    if args.target:
        selected = set()
        remaining = list(args.target)
        while remaining:
            name = remaining.pop()
            if name not in sources:
                raise ValueError(f"Unknown module {name}")
            if name in selected:
                continue
            selected.add(name)
            remaining.extend(dep for line in sources[name].splitlines()
                             if line.startswith("import ") for dep in line.split()[1:]
                             if dep in sources and dep not in selected)
        sources = {name: sources[name] for name in selected}
    order = order_sources(sources)
    report = {"lean": version, "jobs": 1, "modules": {}, "kernel": []}
    env = os.environ.copy()
    env["PATH"] = str(lean.parent) + os.pathsep + env["PATH"]
    if args.work_dir:
        args.work_dir.mkdir(parents=True, exist_ok=True)
    with (nullcontext(args.work_dir) if args.work_dir else TemporaryDirectory()) as temp:
        objects = Path(temp).resolve()
        paths = [objects] + [p.resolve() for p in direct + built + external if p.is_dir()]
        env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
        env["LEAN_NUM_THREADS"] = "1"
        source_hashes = {name: digest(root / (name + ".lean")) for name in order}
        configuration = {"lean": version, "source_sha256": source_hashes,
                         "libraries": [str(p) for p in paths[1:]]}
        checkpoint_file = objects / "checkpoint.json"
        if checkpoint_file.exists():
            checkpoint = json.loads(checkpoint_file.read_text(encoding="utf8"))
            if checkpoint["configuration"] != configuration:
                raise ValueError("Source or library configuration changed. Select a fresh work directory.")
        else:
            if any(objects.iterdir()):
                raise ValueError("Select an empty work directory for a fresh verification.")
            checkpoint = {"configuration": configuration, "modules": {}, "kernel": {}}
            save(checkpoint_file, checkpoint)
        for name in order:
            obj = objects / (name + ".olean")
            saved = checkpoint["modules"].get(name)
            if saved:
                if not obj.is_file() or digest(obj) != saved["object_sha256"]:
                    raise ValueError(f"Checkpoint object changed: {name}")
            else:
                print(f"Building {name}", flush=True)
                args_lean = [str(lean), "-j1", "-DwarningAsError=true", "-o", str(obj), name + ".lean"]
                result = run_stage(args_lean, root, env, objects, name + ".compile")
                allowed = {"propext", "Classical.choice", "Quot.sound"}
                for listing in re.findall(r"depends on axioms:\s*\[([^\]]*)\]", result):
                    if set(listing.split(", ")) - allowed:
                        raise ValueError(f"Unexpected axiom in {name}: {listing}")
                saved = {"source_sha256": source_hashes[name], "object_sha256": digest(obj),
                         "output": result.strip()}
                checkpoint["modules"][name] = saved
                save(checkpoint_file, checkpoint)
            report["modules"][name] = saved
        for name in order:
            mark = "checked " + name
            if name not in checkpoint["kernel"]:
                print(f"Replaying {name}", flush=True)
                driver = objects / ("Replay_" + name + ".lean")
                driver.write_text("import LeanChecker\nopen Lean\n#eval do\n  replayFromImports " +
                                  json.dumps(name) + ".toName\n  IO.println " + json.dumps(mark) + "\n",
                                  encoding="utf8")
                output = run_stage([str(lean), "-j1", "-DwarningAsError=true", driver.name],
                                   objects, env, objects, name + ".kernel")
                if mark not in output.splitlines():
                    raise ValueError("Missing kernel confirmation: " + name)
                checkpoint["kernel"][name] = mark
                save(checkpoint_file, checkpoint)
            report["kernel"].append(checkpoint["kernel"][name])
        if any(digest(root / (name + ".lean")) != source_hashes[name] for name in order):
            raise ValueError("Sources changed during verification.")
    args.report.parent.mkdir(parents=True, exist_ok=True)
    save(args.report, report)
    print(f"Rebuilt and kernel-replayed {len(order)} proof modules.")


if __name__ == "__main__":
    main()
