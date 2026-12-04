"""Check the five Farey records and resolve every local import against the sibling release.

Without arguments, verify source and record hashes, replay marks, reported axioms,
and the complete dependency inventory. For a new build give --bin, --packages and
--out. Use --frozen-objects only with the main verifier's strict historical cache.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import types


HERE = Path(__file__).resolve().parent
PROJECT = "FareySupplement"
PREFIX = f"extensions/{PROJECT}/"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def inspect(base):
    ix = read(HERE / "index.json")
    shipped = read(base / "SHA256SUMS.json")["files"]
    locks = {"verify_extensions.py": "base_verifier_sha256",
             "formal/project/lake-manifest.json": "base_lock_sha256",
             "formal-audit/evidence/inventory.json": "base_inventory_sha256"}
    for name, key in locks.items():
        check(ix[key] == shipped[name] == sha(base / name), f"Base metadata differs: {name}")
    copies = {}
    for module, entry in ix["modules"].items():
        check(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", module), f"Invalid module: {module}")
        src = HERE / "sources" / (module + ".lean")
        check(sha(src) == entry["source_sha256"], f"Source changed: {module}")
        for name in entry["identical_in_base"]:
            check(shipped[name] == entry["source_sha256"] == sha(base / name), f"Base copy changed: {name}")
        copies[PREFIX + src.name] = src
    check({p.stem for p in (HERE / "sources").glob("*.lean")} == set(ix["modules"]), "Unexpected source set")
    check(sha(HERE / "sources/replay.py") == ix["original_replay_sha256"], "Original Lean driver changed")
    seen = set()
    for name, digest in ix["receipts"].items():
        path = HERE / "evidence" / name
        check(sha(path) == digest, f"Record changed: {name}")
        report = read(path)
        root = ix["roots"][name]
        check(root in report["modules"] and report["jobs"] == 1 and
              "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in report["lean"], f"Incorrect record: {name}")
        check(sorted(report["kernel"]) == sorted("checked " + m for m in report["modules"]), f"Replay marks: {name}")
        for module, rec in report["modules"].items():
            entry = ix["modules"][module]
            check((rec["source_sha256"], rec["object_sha256"]) == (entry["source_sha256"], entry["olean_sha256"]),
                  f"Different source/object in {name}: {module}")
            lists = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", rec["output"])
            check(module != root or lists, f"No root theorem axiom report in {name}")
            for axioms in lists:
                check(set(filter(None, (a.strip() for a in axioms.split(",")))) <= ALLOWED,
                      f"Unexpected axiom in {name}: {module}")
            seen.add(module)
    check(seen == set(ix["modules"]), "Receipt/source coverage differs")
    driver = types.ModuleType("farey_release_driver")
    driver.__file__ = str(base / "verify_extensions.py")
    exec(compile((base / "verify_extensions.py").read_bytes(), driver.__file__, "exec"), driver.__dict__)
    regular = driver.distributed
    manifest = {**shipped, **{k: sha(p) for k, p in copies.items()}}
    driver.distributed = lambda name, m: copies[name] if name in copies else regular(name, m)
    inventory = read(base / "formal-audit/evidence/inventory.json")
    extension, files, _, order = driver.dependency_plan(PROJECT, manifest, inventory)
    inputs = {**{k: base / k for k in locks}, **copies}
    for source in files.values():
        if source.is_relative_to(base):
            inputs[source.relative_to(base).as_posix()] = source
    for source in extension.values():
        if source.is_relative_to(base):
            owner = source.relative_to(base).parts[1]
            for extra in ("lake-manifest.json", "lakefile.toml"):
                name = f"extensions/{owner}/{extra}"
                if name in shipped:
                    inputs[name] = regular(name, manifest)
    closure = {k: {"origin": ("supplement/sources/" + files[k].name if not files[k].is_relative_to(base)
                             else "base/" + files[k].relative_to(base).as_posix()), "sha256": sha(files[k])}
               for k in order}
    return closure, inputs, manifest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", type=Path, default=HERE.parent.parent / "proofs-delivery")
    parser.add_argument("--bin", type=Path, help="pinned Lean 4.33.1 bin directory")
    parser.add_argument("--packages", type=Path, help="the nine pinned built dependency checkouts")
    parser.add_argument("--out", type=Path, help="fresh directory for inputs, objects, logs and audit")
    parser.add_argument("--frozen-objects", type=Path, help="validated strict historical objects")
    args = parser.parse_args()
    base = args.base.resolve()
    closure, inputs, manifest = inspect(base)
    check(closure == read(HERE / "closure.json"), "Dependency closure differs from the reviewed release")
    print(f"Verified 5 records, {len(read(HERE / 'index.json')['modules'])} proof modules, "
          f"and {len(closure)} distinct local sources in the import closure.", flush=True)
    if all(v is None for v in (args.bin, args.packages, args.out, args.frozen_objects)):
        return
    check(args.bin and args.packages and args.out, "For a new build specify --bin, --packages and --out")
    out = args.out.resolve()
    check(not out.is_relative_to(HERE) and not out.is_relative_to(base), "--out must be outside both releases")
    out.mkdir(parents=True, exist_ok=False)
    stage = out / "input"
    for key, source in inputs.items():
        target = stage / key
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target)
        check(sha(target) == manifest[key], f"Source changed during staging: {key}")
    (stage / "SHA256SUMS.json").write_text(json.dumps({"algorithm": "sha256",
        "files": {key: manifest[key] for key in sorted(inputs)}}, indent=2) + "\n", encoding="utf-8")
    cmd = [sys.executable, "-B", str(stage / "verify_extensions.py"), "--project", PROJECT,
           "--bin", str(args.bin.resolve()), "--packages", str(args.packages.resolve()), "--out", str(out / "build")]
    if args.frozen_objects:
        cmd += ["--frozen-objects", str(args.frozen_objects.resolve())]
    subprocess.run(cmd, check=True)


if __name__ == "__main__":
    try:
        main()
    except (OSError, KeyError, ValueError, subprocess.SubprocessError) as error:
        sys.exit(f"Verification failed: {error}")
