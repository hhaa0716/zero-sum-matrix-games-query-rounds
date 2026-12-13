"""Check saved Lean records, optionally with the two release object archives."""
import argparse
import hashlib
import json
from pathlib import Path
import zipfile

root = Path(__file__).resolve().parent


def need(condition, message):
    if not condition:
        raise ValueError(message)


def load(path):
    return json.loads((root / path).read_text(encoding="utf-8-sig"))


def match(path, digest):
    need(hashlib.sha256((root / path).read_bytes()).hexdigest() == digest, path)


def archive(path, expected):
    with zipfile.ZipFile(path) as z:
        need(len(z.namelist()) == len(expected) and set(z.namelist()) == set(expected), path)
        for name, digest in expected.items():
            need(hashlib.sha256(z.read(name)).hexdigest() == digest, name)
    print("PASS", path.name, len(expected), "objects")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archives", type=Path, help="Folder with both Windows object downloads")
    args = parser.parse_args()
    old = load("baseline/archive-audit/evidence/binding.json")["objects"]
    current = {}
    for src in (root / "baseline/src").glob("*.lean"):
        name = src.stem
        row = load(f"baseline/evidence/{name}.json")
        match(src, row["source_sha256"])
        match(f"baseline/evidence/{name}.log", row["log_sha256"])
        current[name + ".olean"] = row["object_sha256"]
    need(len(current) == 526 and len(old) == 826, "baseline coverage")
    print("PASS 526 baseline sources and logs")
    extra = load("notes/replay-v6/Supplements.json")
    need(len(extra) == 18, "semantic supplements")
    for name, row in extra.items():
        match(f"notes/semantic-lean/{name}.lean", row["source_sha256"])
        match(f"notes/replay-v6/{name}.log", row["log_sha256"])
    print("PASS 18 semantic supplements")
    for folder, count in [("lean", 52), ("lean-add13", 29)]:
        result = load(f"{folder}/evidence/result.json")
        modules = result["compiled"]
        need(result["status"] == "PASS" and modules == result["replayed"], folder)
        need(len(set(modules)) == count == len(modules), "module count")
        for name in modules:
            row = load(f"{folder}/evidence/{name}.json")
            match(f"{folder}/src/{name}.lean", row["source"])
            match(f"{folder}/evidence/{name}.log", row["output"])
        print("PASS", folder, count, "sources, logs and replay list")
    concrete = load("lean/evidence/Concrete.json")
    match("lean/Concrete.lean", concrete["source"])
    match("lean/evidence/Concrete.log", concrete["output"])
    band = load("lean-band/band.json")
    match("lean-add13/evidence/result.json", band["dependency_record"])
    for name, digest in band["sha256"].items():
        if not name.endswith(".olean"):
            match("lean-band/" + name, digest)
    need(band["status"] == "PASS" and band["replayed"] == ["RatioBand"], "RatioBand")
    for name in ("band_min", "ratio_band"):
        axioms = band["axioms"]["Review.Manuscript.Printed." + name]
        need(set(axioms.split(", ")) == {"propext", "Classical.choice", "Quot.sound"}, name)
    print("PASS Concrete and RatioBand records")
    if args.archives:
        original = {m.replace(".", "/") + ".olean": rec["olean_sha256"] for m, rec in old.items()}
        archive(args.archives / "windows-4.33.1-objects.zip", original)
        archive(args.archives / "baseline526-lean4.33.1-win.zip", current)
    print("Record comparison only. Lean was not invoked.")


if __name__ == "__main__":
    main()
