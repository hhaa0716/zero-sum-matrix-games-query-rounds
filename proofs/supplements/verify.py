"""Check the supplement or rebuild one of its Lean source extensions."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parent
MAIN_SHA = "8c407ecdfabee6786d1a099c539d135cd43be00c09e788163251c7a0f280129e"
PROJECTS = ["HRadius", "GridRank", "Farey"]
sys.dont_write_bytecode = True


def digest(file):
    with file.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def checked_files(tree):
    manifest = tree / "SHA256SUMS.json"
    files = json.loads(manifest.read_bytes())["files"]
    actual = {p.relative_to(tree).as_posix() for p in tree.rglob("*") if p.is_file()}
    if actual != set(files) | {"SHA256SUMS.json"}:
        raise ValueError(f"Unexpected or missing file in {tree}")
    for name, checksum in files.items():
        path = tree / name
        if not path.resolve().is_relative_to(tree) or digest(path) != checksum:
            raise ValueError(f"Unexpected path or digest for {name}")
    return files


def run(args):
    supplement = checked_files(ROOT)
    if args.command == "integrity":
        print(f"Verified {len(supplement)} supplemental files.")
        return
    main = args.main.resolve()
    if digest(main / "SHA256SUMS.json") != MAIN_SHA:
        raise ValueError("The selected main distribution is a different release.")
    manifest = checked_files(main)
    if args.command == "replay" and any(args.out.resolve().is_relative_to(tree) for tree in (main, ROOT)):
        raise ValueError("Choose an output path outside both distributions.")
    with TemporaryDirectory(prefix="paper01-supplement-") as tmp:
        stage = Path(tmp) / "proofs"
        shutil.copytree(main, stage)
        spec = importlib.util.spec_from_file_location("main_checker", stage / "verify_extensions.py")
        checker = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(checker)
        original = checker.extension_index(manifest)
        prefix = args.project + "/sources/"
        for relative, checksum in supplement.items():
            if not relative.startswith(prefix) or not relative.endswith(".lean"):
                continue
            path = Path(relative.removeprefix(prefix))
            module = ".".join(path.with_suffix("").parts)
            dest = "extensions/" + args.project + "/" + path.as_posix()
            copies = [dest, *original.get(module, {}).values()]
            for key in copies:
                # Superseded modules are replaced only inside this temporary tree.
                target = stage / key
                target.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(ROOT / relative, target)
                manifest[key] = checksum
        (stage / "SHA256SUMS.json").write_text(json.dumps({"files": manifest}), encoding="utf8")
        if args.command == "plan":
            inventory = json.loads((stage / "formal-audit/evidence/inventory.json").read_bytes())
            _, _, _, order = checker.dependency_plan(args.project, manifest, inventory)
            print(f"{args.project}: {len(order)} local modules, ending in {order[-1]}")
        else:
            checker.verify(args)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest="command", required=True)
    subs.add_parser("integrity")
    for command in ["plan", "replay"]:
        sub = subs.add_parser(command)
        sub.add_argument("--main", type=Path, default=ROOT.parent / "proofs-delivery")
        sub.add_argument("--project", choices=PROJECTS, required=True)
        if command == "replay":
            sub.add_argument("--bin", type=Path, required=True)
            sub.add_argument("--packages", type=Path, required=True)
            sub.add_argument("--out", type=Path, required=True)
            sub.add_argument("--frozen-objects", type=Path)
    run(parser.parse_args())
