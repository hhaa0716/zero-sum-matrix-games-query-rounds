"""Build the packaged gap research Lake project and replay the public theorem/audit drivers."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import re
from concurrent.futures import ThreadPoolExecutor
from threading import Lock


ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "project"
PROOFS = ROOT / "reproduce"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-bin", type=Path, help="Directory containing the locked lean and lake executables")
    parser.add_argument("--jobs", type=int, choices=(1,2,3), default=1,
                        help="Number of concurrent independent audit drivers")
    parser.add_argument("--job-guard", type=Path, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.lean_bin:
        os.environ["PATH"] = str(args.lean_bin.resolve()) + os.pathsep + os.environ["PATH"]
    wrapper = [sys.executable, str(args.job_guard.resolve())] if args.job_guard else []
    def call(*command):
        return subprocess.check_output([*wrapper, *command], cwd=SRC, text=True,
                                       encoding="utf-8", stderr=subprocess.STDOUT)
    report = json.loads((ROOT / "evidence/verification.json").read_bytes())
    actual = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in SRC.iterdir()
              if p.is_file() and (p.suffix == ".lean" or p.name in
                  {"lakefile.toml", "lake-manifest.json", "lean-toolchain"})}
    if actual != report["source_sha256"]:
        raise ValueError("Project sources differ from the audited source fingerprints.")
    modules = {name[:-5] for name in actual if name.endswith(".lean")}
    drivers = set(report["audit_driver_sha256"])
    if drivers != set(report["audit_log_sha256"]) or not {"inventory", "axioms"} <= drivers:
        raise ValueError("An inventory or axiom audit is missing.")
    if (ROOT/"evidence/final-sources-lock.json").is_file() and "endpoint-types" not in drivers:
        raise ValueError("The final source lock requires the endpoint-types audit.")
    kernels = sorted(d for d in drivers if re.fullmatch(r"kernel-replay-\d+", d))
    if not kernels or drivers - set(kernels) - {"inventory", "axioms", "endpoint-types"}:
        raise ValueError("Unexpected or absent kernel audit drivers.")
    checked = []
    for d in kernels:
        for row in (ROOT/"evidence"/(d+".log")).read_text(encoding="utf-8").splitlines():
            if not row.startswith("checked "):
                raise ValueError("Unrecognized replay record in " + d)
            checked.append(row[len("checked "):])
    if sorted(checked) != sorted(modules) or sorted(checked) != sorted(report["kernel_replayed"]):
        raise ValueError("Kernel replay coverage differs from the complete source module list.")
    parent_index = ROOT / "evidence/predecessor-source.json"
    if hashlib.sha256(parent_index.read_bytes()).hexdigest() != report["predecessor_source_registry_file_sha256"]:
        raise ValueError("Predecessor source registry differs from its audit.")
    for tag, registry in json.loads(parent_index.read_bytes()).items():
        directory = ROOT.parent / ("" if tag == "base" else tag) / "project"
        if any(hashlib.sha256((directory / name).read_bytes()).hexdigest() != checksum
               for name, checksum in registry.items()):
            raise ValueError("Predecessor sources or dependency locks differ for " + tag)
    version = call("lean", "--version").strip()
    if not ("4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version):
        raise ValueError("Lean toolchain revision differs from the locked revision: " + version)
    subprocess.run([*wrapper, "lake", "--no-cache", "build"], cwd=SRC, check=True)
    output_lock = Lock()
    def inspect(driver):
        target = PROOFS / (driver + ".lean")
        expected_output = ROOT / "evidence" / (driver + ".log")
        if hashlib.sha256(target.read_bytes()).hexdigest() != report["audit_driver_sha256"][driver]:
            raise ValueError("Lean audit driver differs from its recorded fingerprint: " + driver)
        if hashlib.sha256(expected_output.read_bytes()).hexdigest() != report["audit_log_sha256"][driver]:
            raise ValueError("Expected audit trace differs from its fingerprint: " + driver)
        text = call("lake", "env", "lean", "-DwarningAsError=true", str(target))
        expected = expected_output.read_text(encoding="utf-8")
        if text.split() != expected.split():
            raise ValueError("Audit output differs for " + driver)
        with output_lock:
            if driver in kernels:
                print(driver, "replayed", len(expected.splitlines()), "modules", flush=True)
            else:
                print("Matched", driver, flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as slots:
        list(slots.map(inspect, report["audit_driver_sha256"]))
    print("Verified and replayed", len(report["kernel_replayed"]), "new mathematical modules.", flush=True)
    print("Audited", len(report["public_axioms"]), "public theorems.", flush=True)


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as exc:
        if exc.output:
            print(exc.output, file=sys.stderr)
        raise
