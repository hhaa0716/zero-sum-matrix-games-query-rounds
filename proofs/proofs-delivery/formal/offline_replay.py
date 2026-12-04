"""Rebuild the paper-01 proof project from its Lean sources and locked local dependencies."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def run(args, cwd, env, log):
    with log.open("w", encoding="utf-8") as stream:
        subprocess.run(args, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, default=Path(__file__).resolve().parent / "lean")
    parser.add_argument("--packages", type=Path, required=True, help="preprovisioned .lake/packages directory")
    parser.add_argument("--lean-bin", type=Path, required=True, help="Lean 4.33.1 bin directory")
    parser.add_argument("--logs", type=Path, required=True, help="new empty results directory")
    args = parser.parse_args()
    src, cache, runtime, logs = (p.resolve() for p in (args.project, args.packages, args.lean_bin, args.logs))
    logs.mkdir(parents=True, exist_ok=True)
    if list(logs.iterdir()):
        raise SystemExit("--logs directory must be empty")
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LAKE_PACKAGES_DIR"):
        env.pop(key, None)
    env.update(PATH=str(runtime) + os.pathsep + env["PATH"], GIT_CONFIG_NOSYSTEM="1",
               GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_COUNT="1", GIT_CONFIG_KEY_0="protocol.allow",
               GIT_CONFIG_VALUE_0="never", GIT_TERMINAL_PROMPT="0")
    env.setdefault("LEAN_NUM_THREADS", "2")
    exe = ".exe" if os.name == "nt" else ""
    lake = str(runtime / ("lake" + exe))
    version = subprocess.check_output([runtime / ("lean" + exe), "--version"], env=env, text=True).strip()
    if not re.search(r"version 4\.33\.1\b", version):
        raise RuntimeError(version)
    manifest = json.loads((src / "lake-manifest.json").read_text(encoding="utf-8"))
    revisions = {}
    for dep in manifest["packages"]:
        rev = subprocess.check_output(["git", "-C", str(cache / dep["name"]), "rev-parse", "HEAD"],
                                      env=env, text=True).strip()
        if rev != dep["rev"]:
            raise ValueError(f"{dep['name']}: {rev} != {dep['rev']}")
        revisions[dep["name"]] = rev
    sources = sorted(src.glob("*.lean"))
    artifacts = [*sources, *(src / name for name in ("lakefile.toml", "lean-toolchain", "lake-manifest.json"))]
    frozen_info = src / "verification.json"
    frozen_report = None
    if frozen_info.is_file():
        frozen_report = json.loads(frozen_info.read_text(encoding="utf-8"))
        for name, checksum in frozen_report["sha256"].items():
            if checksum != digest(src / name):
                raise ValueError("frozen-file checksum mismatch: " + name)
    theorems = ["CrossMain.queryRule_correct", "CrossMain.complete", "CrossOriginalModel.paper01_tasks",
                "CrossOptimal.five_batch_window", "CrossOptimal.one_percent"]
    fullnames = ["BinaryReduction." + name for name in theorems]
    checked_modules = sorted(p.stem for p in sources if p.stem.startswith("Cross") and p.stem != "CrossCompleteAudit")
    with tempfile.TemporaryDirectory(prefix="lean01-", dir=logs.parent) as temp:
        stage = Path(temp)
        for path in artifacts:
            shutil.copy2(path, stage / path.name)
        (stage / ".lake").mkdir()
        linked = stage / ".lake" / "packages"
        if os.name == "nt":
            import _winapi
            _winapi.CreateJunction(str(cache), str(linked))
        else:
            linked.symlink_to(cache, target_is_directory=True)
        try:
            print(f"Building {len(sources)} local modules from source.", flush=True)
            run([lake, "--no-cache", "build"], stage, env, logs / "build.log")
            if frozen_report:
                run([lake, "--no-cache", "env", "lean", "-DwarningAsError=true", "-o", "driver-recheck.olean",
                     "CrossCompleteAudit.lean"], stage, env, logs / "frozen-driver-axioms.txt")
                observed = (logs / "frozen-driver-axioms.txt").read_text(encoding="utf-8").splitlines()
                recorded = (src / "axioms.txt").read_text(encoding="utf-8").splitlines()
                if observed != recorded:
                    raise RuntimeError("frozen axiom audit differs from the fresh driver run")
            important = "import CrossMain\nimport CrossOptimal\n\n" + "".join(
                f"#print axioms {thm}\n" for thm in fullnames)
            (stage / "CheckPrincipal.lean").write_text(important, encoding="utf-8")
            run([lake, "--no-cache", "env", "lean", "CheckPrincipal.lean"], stage, env, logs / "principal-axioms.txt")
            axlog = (logs / "principal-axioms.txt").read_text(encoding="utf-8")
            ax = dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", axlog))
            if set(ax) != set(fullnames) or any(
                    set(s.strip() for s in ax[name].split(",")) - {"propext", "Quot.sound", "Classical.choice"}
                    for name in fullnames):
                raise RuntimeError("unexpected theorem or axiom list")
            replay = ("import LeanChecker\nopen Lean\n#eval do\n  let mods : List String := " + json.dumps(checked_modules)
                      + '\n  for m in mods do\n    replayFromImports m.toName\n    IO.println s!"checked {m}"\n')
            (stage / "KernelReplay.lean").write_text(replay, encoding="utf-8")
            run([lake, "--no-cache", "env", "lean", "KernelReplay.lean"], stage, env, logs / "kernel-replay.log")
            entries = (logs / "kernel-replay.log").read_text(encoding="utf-8").splitlines()
            if [s.split()[1] for s in entries if s.startswith("checked ")] != checked_modules:
                raise RuntimeError("incomplete kernel replay")
            for f in sources:
                if not (stage / ".lake" / "build" / "lib" / "lean" / f.with_suffix(".olean").name).is_file():
                    raise RuntimeError("missing compiled module: " + f.name)
        finally:
            if os.name == "nt":
                os.rmdir(linked)  # remove the local junction before cleaning the temporary project
            else:
                linked.unlink()
    report = {"lean": version, "locked_dependency_revisions": revisions,
              "freshly_built_local_file_count": len(sources), "replayed_modules": checked_modules,
              "axioms": ax, "source_sha256": {p.name: digest(p) for p in artifacts}}
    if frozen_report:
        report["frozen_public_theorems"] = frozen_report["count"]["public_theorems"]
        report["source_sha256"] = {p.name:digest(p) for p in sorted(src.iterdir()) if p.is_file()}
    (logs / "independent-check.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"{len(sources)} local modules rebuilt, {len(checked_modules)} kernel replays, {len(ax)} theorem audits.", flush=True)


if __name__ == "__main__":
    main()
