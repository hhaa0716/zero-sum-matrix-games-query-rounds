"""Rebuild the extension and replay its kernel and axiom checks on the resulting .oleans."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
from concurrent.futures import ThreadPoolExecutor


ROOT = Path(__file__).resolve().parents[1]
PROJECT = ROOT / "project"
EVIDENCE = ROOT / "evidence"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-bin", type=Path, help="Directory containing the locked lean and lake binaries")
    parser.add_argument("--compiler-wrapper", type=Path, help=argparse.SUPPRESS)
    parser.add_argument("--jobs",type=int,choices=(1,2,3),default=1,help="Concurrent independent kernel replay drivers")
    args = parser.parse_args()
    env = dict(os.environ)
    if args.lean_bin:
        env["PATH"] = str(args.lean_bin.resolve()) + os.pathsep + env["PATH"]
    env.setdefault("LEAN_NUM_THREADS", "2")
    def run(*cmd):
        import sys
        wrap = [sys.executable, str(args.compiler_wrapper.resolve())] if args.compiler_wrapper else []
        if not wrap:
            cmd = (shutil.which(cmd[0], path=env["PATH"]) or cmd[0], *cmd[1:])
        proc = subprocess.run([*wrap, *map(str,cmd)], cwd=PROJECT, env=env, encoding="utf-8",
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if proc.returncode:
            raise RuntimeError(proc.stdout)
        return proc.stdout
    report = json.loads((EVIDENCE/"verification.json").read_text(encoding="utf-8"))
    actual = {p.name:sha(p) for p in PROJECT.iterdir() if p.is_file()}
    if actual != report["source_sha256"]:
        raise ValueError("Extension sources or dependency lock changed")
    previous = ROOT.parent/"gap"
    if sha(previous/"evidence/verification.json") != report["previous_verification_sha256"]:
        raise ValueError("The preceding gap proof record changed")
    prev = json.loads((previous/"evidence/verification.json").read_text(encoding="utf-8"))
    for file, expected in prev["source_sha256"].items():
        if sha(previous/"project"/file) != expected:
            raise ValueError("Changed predecessor source: " + file)
    registry = previous/"evidence/predecessor-source.json"
    if sha(registry) != prev["predecessor_source_registry_file_sha256"]:
        raise ValueError("The predecessor source registry changed")
    for label, mapping in json.loads(registry.read_text(encoding="utf-8")).items():
        directory = ROOT.parent / ("" if label == "base" else label) / "project"
        for file, expected in mapping.items():
            if sha(directory/file) != expected:
                raise ValueError("Changed earlier source: " + label + "/" + file)
    installed = run("lean", "--version")
    if not all(token in installed for token in ("version 4.33.1,", "819816b2e0a3bf405af45ae5c7af2491d8f5bee6")):
        raise ValueError("Lean version or revision differs")
    modules = set(report["module_order"])
    if modules != {p.stem for p in PROJECT.glob("*.lean")}:
        raise ValueError("Incomplete source module list")
    replay = EVIDENCE/"kernel.log"
    if "kernel_trace_sha256" in report and sha(replay)!=report["kernel_trace_sha256"]:
        raise ValueError("Changed combined kernel trace")
    if sorted(replay.read_text(encoding="utf-8").splitlines()) != sorted("checked "+m for m in modules):
        raise ValueError("Incomplete kernel replay record")
    allowed = {"propext","Classical.choice","Quot.sound"}
    if not set(report["endpoints"]) <= set(report["public_axioms"]):
        raise ValueError("A theorem endpoint is missing")
    if any(set(axioms)-allowed for axioms in report["public_axioms"].values()):
        raise ValueError("An unrecognized axiom appears in the report")
    objects = PROJECT/".lake/build/lib/lean"
    if not all((objects/(m+".olean")).is_file() for m in modules):
        for module in report["module_order"]:
            run("lake","--no-cache","build", "+"+module)
    run("lake","--no-cache","build")
    def inspect(which):
        driver, recorded = ROOT/"reproduce"/(which+".lean"), EVIDENCE/(which+".log")
        if sha(driver)!=report["driver_sha256"][which] or sha(recorded)!=report["trace_sha256"][which]:
            raise ValueError("Changed audit driver or expected trace: " + which)
        trace = run("lake","env","lean","-DwarningAsError=true",driver)
        if trace.split() != recorded.read_text(encoding="utf-8").split():
            raise ValueError("Replay disagrees with recorded audit: " + which)
        print("Verified",which,flush=True)
    for which in ("inventory","axioms","endpoint-types"):
        inspect(which)
    groups=report.get("kernel_drivers",{"kernel":report["module_order"]})
    if sorted(m for group in groups.values() for m in group)!=sorted(modules):
        raise ValueError("Kernel driver union omits or duplicates a module")
    for which, names in groups.items():
        if (EVIDENCE/(which+".log")).read_text(encoding="utf-8").splitlines()!=["checked "+m for m in names]:
            raise ValueError("Unexpected kernel driver module order: "+which)
    with ThreadPoolExecutor(max_workers=args.jobs) as workers:
        list(workers.map(inspect,groups))
    print("Replayed",len(modules),"modules and checked",len(report["public_axioms"]),"public theorems.")


if __name__ == "__main__":
    main()
