"""Check the source correspondence in the historical cold-build receipt."""
import argparse
import hashlib
import json
from pathlib import Path


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--formal", type=Path, required=True)
    ap.add_argument("--evidence", type=Path, default=Path(__file__).resolve().parent / "evidence")
    args = ap.parse_args()
    inventory_file = args.evidence / "inventory.json"
    catalog = json.loads(inventory_file.read_bytes())
    build = json.loads((args.evidence / "rebuild.json").read_bytes())
    require(build["inventory_sha256"] == digest(inventory_file), "inventory checksum mismatch")
    modules = catalog["source_modules"]
    require(set(modules) == set(build["modules"]), "incomplete compiled modules list")
    seen = []
    for name, meta in modules.items():
        for rel in meta["origins"]:
            src = args.formal / rel
            require(src.stem == name and digest(src) == meta["source_sha256"], f"mismatched source {rel}")
            seen.append(rel)
    expected = {p.relative_to(args.formal).as_posix() for project in catalog["lake_projects"]
                for p in (args.formal / project).glob("*.lean")}
    expected.add(catalog["additional_source"])
    require(len(seen) == len(set(seen)) and set(seen) == expected, "origin list incomplete")
    replay = json.loads((args.evidence / "module-replay.json").read_bytes())
    objects = {m:rec["olean_sha256"] for m,rec in build["modules"].items()}
    require(replay["modules"] == objects, "kernel replay object mismatch")
    receipts = {}
    for receipt in (args.evidence / "module-replay").glob("group-*.json"):
        group = json.loads(receipt.read_bytes())
        require(not set(group).intersection(receipts), "repeated group entry")
        log = receipt.with_suffix(".log").read_text(encoding="utf8").splitlines()
        require(log == ["replayed "+m for m in group], "kernel log disagrees with receipt")
        receipts.update(group)
    require(receipts == objects, "incomplete replay group coverage")
    raw = json.loads((args.evidence / "frontier.json").read_bytes())
    named = json.loads((args.evidence / "declarations.json").read_bytes())
    require(set(named["declarations"]) == set(modules), "missing declaration table")
    require(raw["modules"] == named["modules"] == len(modules), "axiom coverage mismatch")
    require(raw["occurrences"] == named["declaration_records"] == sum(map(len,named["declarations"].values())), "axiom count mismatch")
    print(f"{len(seen)} original local sources, {len(modules)} distinct module hashes, and build-list coverage verified.")
    print(f'{len(receipts)} module kernel logs matched. Both axiom tables cover {raw["occurrences"]} declaration occurrences.')
    print("This receipt check reads sources and saved evidence. Use rebuild.py and replay_modules.py to run Lean.")


if __name__ == "__main__":
    main()
