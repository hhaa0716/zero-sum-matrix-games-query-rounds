"""Compile and kernel-replay the 01 one-percent corollary from an empty bridge directory."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess


HERE = Path(__file__).resolve().parent
MODULE = "PairWholeWindow"
SOURCE_DIGEST = "66da62522432c8f4a0be28359c35ae6a134e0ea33aef9f9dd7032e8f7e367b05"
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
NAMES = ["BinaryReduction.PairWholeWindow.lower", "BinaryReduction.PairWholeWindow.one_percent"]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(ok, why):
    if not ok:
        raise ValueError(why)


def read_json(path):
    return json.loads(path.read_bytes())


def save(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def roots(args):
    formal = args.formal.resolve()
    one = args.one_percent.resolve()
    cache = (args.pair_workspace or one).resolve()
    return [
        ("full", formal, (args.formal_cache or formal).resolve()),
        ("cross", one / "Lean01-NearLinear-Complete/lean", None),
        ("gap", one / "01-批数差距/Lean", cache / "01-批数差距/Lean"),
        ("pair", one / "01-201批/Lean", cache / "01-201批/Lean"),
    ]


def locked_packages(manifest):
    return {p["name"]: p["rev"] for p in read_json(manifest)["packages"] if p["type"] == "git"}


def run(args):
    project_roots = roots(args)
    base = project_roots[0][1]
    pkgs = (args.packages or base / ".lake/packages").resolve()
    executable = "lean.exe" if os.name == "nt" else "lean"
    lean = str(args.lean_bin.resolve() / executable) if args.lean_bin else shutil.which(executable)
    check(lean, "Lean not found")
    ver = subprocess.check_output([lean, "--version"], text=True).strip()
    check("version 4.33.1," in ver and LEAN_COMMIT in ver, "unexpected Lean release")
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    project = out / "bridge"
    lib = out / "local-imports"
    project.mkdir()
    lib.mkdir()
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LAKE_PACKAGES_DIR"):
        env.pop(key, None)
    env["LEAN_NUM_THREADS"] = "2"
    lock = locked_packages(base / "lake-manifest.json")
    check(len(lock) == 9, "unexpected package lock")
    paths = [project, lib]
    for name, expected in lock.items():
        path = pkgs / name
        rev = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
        check(rev == expected, f"wrong {name} revision")
        objects = path / ".lake/build/lib/lean"
        if objects.is_dir():
            paths.append(objects)
    env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
    inventory = {}
    counts = {}
    shared = []
    for label, src, cache in project_roots:
        check((src / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1", f"wrong {label} toolchain")
        check(locked_packages(src / "lake-manifest.json") == lock, f"mismatched package locks in {label}")
        sources = sorted(src.glob("*.lean"))
        counts[label] = len(sources)
        for source in sources:
            name = source.stem
            sha = digest(source)
            if name in inventory:
                check(sha == inventory[name]["source_sha256"], f"source collision for {name}")
                shared.append(name)
                continue
            check(cache is not None and (cache / source.name).is_file(), f"missing cache source for {name}")
            check(digest(cache / source.name) == sha, f"cache source changed for {name}")
            obj = cache / ".lake/build/lib/lean" / (name + ".olean")
            check(obj.is_file(), f"first build the {label} project; missing {name}.olean")
            shutil.copyfile(obj, lib / obj.name)
            inventory[name] = {"project": label, "source_sha256": sha, "olean_sha256": digest(lib / obj.name)}
    check(counts == {"full": 286, "cross": 114, "gap": 17, "pair": 49}, "precursor source counts differ from release")
    check(len(inventory) == 352 and len(shared) == 114, "unexpected shared sources")
    source = HERE / (MODULE + ".lean")
    check(MODULE not in inventory and digest(source) == SOURCE_DIGEST, "bridge source or preexisting module mismatch")
    shutil.copyfile(source, project / source.name)
    check(not (project / (MODULE + ".olean")).exists(), "bridge cache must start empty")
    cmd = [lean, "-DwarningAsError=true", "-o", MODULE + ".olean", source.name]
    with (out / "compile.log").open("w", encoding="utf-8") as log:
        subprocess.run(cmd, cwd=project, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
    dependencies = {}
    for line in (out / "compile.log").read_text(encoding="utf-8").splitlines():
        name, separator, ax = line.partition("' depends on axioms: ")
        check(separator and name.startswith("'") and ax.startswith("[") and ax.endswith("]"), "unexpected compiler output: " + line)
        dependencies[name[1:]] = sorted(x.strip() for x in ax[1:-1].split(","))
    check(list(dependencies) == NAMES and all(set(v) == AXIOMS for v in dependencies.values()), "unexpected principal axioms")
    checker = project / "ReplayBridge.lean"
    checker.write_text("import LeanChecker\nopen Lean\n#eval do\n"
                       '  replayFromImports `PairWholeWindow\n  IO.println "checked PairWholeWindow"\n',
                       encoding="utf-8")
    with (out / "kernel-replay.log").open("w", encoding="utf-8") as log:
        subprocess.run([lean, "-DwarningAsError=true", checker.name], cwd=project, env=env,
                       stdout=log, stderr=subprocess.STDOUT, check=True)
    check((out / "kernel-replay.log").read_text(encoding="utf-8").strip() == "checked PairWholeWindow", "kernel replay failed")
    save(out / "precursor-inventory.json", inventory)
    save(out / "verification.json", {
        "overall_exit": 0, "compile_exit": 0, "kernel_replay_exit": 0,
        "utc": datetime.now(timezone.utc).isoformat(), "lean": ver, "locked_dependencies": lock,
        "initial_bridge_oleans": 0, "bridge_source_sha256": SOURCE_DIGEST,
        "bridge_olean_sha256": digest(project / (MODULE + ".olean")),
        "precursor_module_counts": counts, "duplicate_sources_compared": len(shared),
        "distinct_precursor_modules_staged": len(inventory), "principal_axioms": dependencies,
        "precursor_inventory_sha256": digest(out / "precursor-inventory.json"),
        "kernel_replayed_modules": [MODULE], "warnings_as_errors": True,
        "bridge_source": source.name, "rebuild_scope": "empty bridge output; prebuilt identical-source dependencies",
    })
    print(f"{MODULE} compiled, {len(NAMES)} axiom listings checked, module kernel-replayed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path, help="new directory for build objects and evidence")
    parser.add_argument("--lean-bin", type=Path, help="Lean 4.33.1 bin directory (or use PATH)")
    parser.add_argument("--packages", type=Path, help="locked prebuilt dependency cache, defaults to formal/project/.lake/packages")
    parser.add_argument("--formal", type=Path, default=HERE.parents[2] / "project", help="packaged 286-module project")
    parser.add_argument("--one-percent", type=Path, default=HERE.parents[1], help="directory containing the three original prerequisite projects")
    parser.add_argument("--formal-cache", type=Path, help="built copy of the 286-module project")
    parser.add_argument("--pair-workspace", type=Path, help="built copy of the one-percent workspace with its relative layouts")
    run(parser.parse_args())
