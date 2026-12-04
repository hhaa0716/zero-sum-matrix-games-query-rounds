"""Verify the four frozen Lean packages against the distribution's inventory.

Use the enclosing one-percent directory, or supply the original handoff
archive via --zip. This check does not compile a theorem.
"""
import argparse
import hashlib
import json
import posixpath
import subprocess
from pathlib import Path
from zipfile import ZipFile


HERE = Path(__file__).resolve().parent


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(ok, description):
    if not ok:
        raise ValueError(description)


def audit(read, inventory, whole_read=None, packages=None):
    for name, expected in inventory["members"].items():
        require(digest(read(name)) == expected, "Source hash mismatch: " + name)
    directories = inventory["package_roots"]
    math = {}
    for root in directories:
        def at(name):
            return read(root + "/" + name)
        proof = json.loads(at("verification.json"))
        for name, expected in proof["sha256"].items():
            require(digest(at(name)) == expected, "Manifest discrepancy: " + root + "/" + name)
        for rel, h in proof.get("base_manifests_sha256", {}).items():
            target = posixpath.normpath(root + "/" + rel + "/verification.json")
            require(digest(read(target)) == h, "Prior manifest mismatch: " + target)
        if "base_sha256" in proof:
            require(digest(read("Lean01-NearLinear-Complete/lean/verification.json")) == proof["base_sha256"],
                    "Previous batch-gap proof's predecessor hash differs")
        locks = json.loads(at("lake-manifest.json"))["packages"]
        git = {p["name"]: p["rev"] for p in locks if p["type"] == "git"}
        require(git == inventory["locked_git_dependencies"], "Lock mismatch: " + root)
        require(at("lean-toolchain").decode().strip() == "leanprover/lean4:v4.33.1", "Lean version mismatch")
        for p in locks:
            if p["type"] == "path":
                require(posixpath.normpath(root + "/" + p["dir"]) in directories, "Missing local path dependency")
        for name in proof["sha256"]:
            if name.endswith(".lean"):
                require(name not in math, "Conflicting module in handoff: " + name)
                math[name] = at(name)
    if whole_read is not None:
        for name in inventory["modules_shared_with_main"]:
            require(math[name] == whole_read(name), "Shared module mismatch: " + name)
    if packages:
        for name, rev in inventory["locked_git_dependencies"].items():
            got = subprocess.check_output(["git", "-C", str(packages / name), "rev-parse", "HEAD"], text=True).strip()
            require(got == rev, "Dependency revision mismatch: " + name)
    return {"handoff_members": len(inventory["members"]), "math_source_files_including_drivers": len(math),
            "package_roots":directories,"matching_shared_modules_checked":
            len(inventory["modules_shared_with_main"]) if whole_read else 0,
            "git_revisions_checked":len(inventory["locked_git_dependencies"]) if packages else 0,
            "verified": True}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--zip", type=Path, help="optional original upstream handoff ZIP")
    p.add_argument("--tree", type=Path, default=HERE.parent, help="extracted four-package root")
    p.add_argument("--main", type=Path, help="the 286-file formal/project directory")
    p.add_argument("--packages", type=Path, help="optional locked .lake/packages checkout root")
    args = p.parse_args()
    inventory = json.loads((HERE / "evidence/upstream-inventory.json").read_bytes())
    main_root = args.main or HERE.parent.parent / "project"
    whole = (lambda name: (main_root / name).read_bytes()) if main_root.is_dir() else None
    if args.main:
        require(whole, "Requested main project directory not found")
    if args.zip:
        require(digest(args.zip.read_bytes()) == inventory["original_zip_sha256"], "Handoff archive hash differs")
        with ZipFile(args.zip) as archive:
            require(len(archive.namelist()) == len(inventory["members"]) and
                    set(archive.namelist()) == set(inventory["members"]), "Unexpected handoff contents")
            require(archive.testzip() is None, "CRC failure")
            result = audit(archive.read, inventory, whole, args.packages)
    else:
        result = audit(lambda n: (args.tree / n).read_bytes(), inventory, whole, args.packages)
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
