"""Verify the contents of this paper's Lean source supplement or rebuild the frozen sources."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
AUDIT = ROOT / "formal-audit"


def integrity():
    records = json.loads((ROOT / "SHA256SUMS.json").read_bytes())["files"]
    for name, expected in records.items():
        path = (ROOT / name).resolve()
        if not path.is_relative_to(ROOT) or not path.is_file():
            raise SystemExit(f"Invalid or missing file: {name}")
        if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
            raise SystemExit(f"Changed file: {name}")
    print(f"Verified the SHA-256 digests of {len(records)} distributed files.", flush=True)


def run(script, *args):
    subprocess.run([sys.executable, "-B", str(AUDIT / script), *map(str, args)], check=True)


def historical(args):
    work = args.work.resolve()
    if work.is_relative_to(ROOT):
        raise SystemExit("Use a fresh working directory outside the distributed source tree.")
    work.mkdir(parents=True, exist_ok=False)
    shared = ["--bin", args.bin.resolve(), "--packages", args.packages.resolve()]
    build = work / "build"
    run("rebuild.py", "--formal", ROOT / "formal", *shared, "--out", build, "--jobs", args.jobs)
    run("summarize_prints.py", build, work / "printed-axioms.json")
    run("replay_modules.py", "--build", build, *shared, "--out", work / "module-replay",
        "--jobs", args.jobs, "--min-free-gib", 0)
    run("declaration_audit.py", "--build", build, *shared, "--out", work / "all-axioms",
        "--min-free-gib", 0)
    run("frontier_axioms.py", "--build", build, *shared, "--out", work / "dependency-frontier")
    run("official_check.py", "--build", build, *shared, "--out", work / "official",
        "--min-free-gib", 0, "--modules", "CrossMain", "PairUniform", "SparseMatching",
        "TightValueMain", "FrontAllPrecision", "PairWholeWindow")
    run("verify_first_read.py", "--build", build, *shared, "--out", work / "first-read")
    print(f"Frozen build, replay and declaration audit plus first-read bridge reports are in {work}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action")
    actions.add_parser("integrity", help="Check the SHA-256 manifest of the extracted distribution.")
    actions.add_parser("list", help="Print the theorem and evidence index.")
    build = actions.add_parser("historical", help="Strictly recompile the frozen local sources and replay them.")
    build.add_argument("--bin", required=True, type=Path, help="Lean 4.33.1 bin directory")
    build.add_argument("--packages", required=True, type=Path, help="Pinned third-party checkouts and compiled libraries")
    build.add_argument("--work", required=True, type=Path, help="New output directory")
    build.add_argument("--jobs", default=2, type=int, help="Positive number of concurrent compilation workers")
    args = parser.parse_args()
    if args.action == "list":
        sys.stdout.reconfigure(encoding="utf-8")
        print((ROOT / "evidence/registry.md").read_text(encoding="utf-8"))
        return
    integrity()
    if args.action == "historical":
        if args.jobs < 1:
            parser.error("--jobs must be positive")
        historical(args)


if __name__ == "__main__":
    main()
