"""Build the packaged tight-budget Lake project and replay the public theorem/audit drivers."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "project"
PROOFS = ROOT / "reproduce"


def call(*args):
    return subprocess.check_output(args, cwd=SRC, text=True, encoding="utf-8", stderr=subprocess.STDOUT)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-bin", type=Path, help="Directory containing the locked lean and lake executables")
    args = parser.parse_args()
    if args.lean_bin:
        os.environ["PATH"] = str(args.lean_bin.resolve()) + os.pathsep + os.environ["PATH"]
    report = json.loads((ROOT / "evidence/verification.json").read_bytes())
    actual = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in SRC.iterdir()
              if p.is_file() and (p.suffix == ".lean" or p.name in
                  {"lakefile.toml", "lake-manifest.json", "lean-toolchain"})}
    if actual != report["source_sha256"]:
        raise ValueError("Project sources differ from the audited source fingerprints.")
    version = call("lean", "--version").strip()
    if not ("4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version):
        raise ValueError("Lean toolchain revision differs from the locked revision: " + version)
    subprocess.run(["lake", "--no-cache", "build"], cwd=SRC, check=True)
    def inspect(driver):
        target = PROOFS / (driver + ".lean")
        if not target.is_file():
            return
        text = call("lake", "env", "lean", "-DwarningAsError=true", str(target))
        expected = (ROOT / "evidence" / (driver + ".log")).read_text(encoding="utf-8")
        if text.split() != expected.split():
            raise ValueError("Audit output differs for " + driver)
    with ThreadPoolExecutor(max_workers=2) as workers:
        list(workers.map(inspect, ("kernel-replay-0", "kernel-replay-1", "inventory", "axioms")))
    print("Verified and replayed", len(report["kernel_replayed"]), "new mathematical modules.", flush=True)
    print("Audited", len(report["public_axioms"]), "public theorems.", flush=True)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as exc:
        if exc.output:
            print(exc.output, file=sys.stderr)
        raise
