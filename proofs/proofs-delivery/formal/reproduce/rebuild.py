"""Rebuild and audit the paper project in a new empty directory, using only locked dependencies."""
import argparse
from datetime import datetime, timezone
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys


STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def dump(path, data):
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def cli():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--project", required=True, type=Path, help="directory containing lakefile.toml and all .lean sources")
    p.add_argument("--lean-bin", required=True, type=Path, help="bin directory of exact Lean 4.33.1 distribution")
    p.add_argument("--packages", required=True, type=Path, help="locked, prebuilt external .lake/packages directory")
    p.add_argument("--out", required=True, type=Path, help="new, initially nonexistent directory for logs and build tree")
    return p.parse_args()


def clean_env(runtime):
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LAKE_PACKAGES_DIR"):
        env.pop(key, None)
    env.update(PATH=str(runtime) + os.pathsep + env["PATH"], GIT_CONFIG_NOSYSTEM="1",
               GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_COUNT="1", GIT_CONFIG_KEY_0="protocol.allow",
               GIT_CONFIG_VALUE_0="never", GIT_TERMINAL_PROMPT="0")
    env.setdefault("LEAN_NUM_THREADS", "2")
    return env


def call(cmd, root, env, log):
    with log.open("w", encoding="utf-8") as output:
        code = subprocess.run(cmd, env=env, cwd=root, stdout=output, stderr=subprocess.STDOUT).returncode
    if code:
        raise RuntimeError(f"Exit {code}; see {log}")


def prepare(src, root, pkgs, expected_sha):
    names = {p.name for p in src.glob("*.lean")} | {"lakefile.toml", "lean-toolchain", "lake-manifest.json"}
    if set(expected_sha) != names:
        raise ValueError("source inventory differs from release")
    root.mkdir()
    for name in sorted(names):
        if digest(src / name) != expected_sha[name]:
            raise ValueError("altered release file: " + name)
        shutil.copyfile(src / name, root / name)
    (root / ".lake").mkdir()
    junction = root / ".lake/packages"
    if os.name == "nt":
        import _winapi
        _winapi.CreateJunction(str(pkgs), str(junction))
    else:
        junction.symlink_to(pkgs, target_is_directory=True)


def audit(root, logs, runtime, env, spec):
    exe = ".exe" if os.name == "nt" else ""
    lake = str(runtime / ("lake" + exe))
    steps = {}
    ld = [lake, "--no-cache", "env", "lean", "-DwarningAsError=true"]
    for driver, expected in spec["frozen_inventory"].items():
        output = logs / (driver + "-axioms.txt")
        call(ld + [driver + ".lean"], root, env, output)
        lines = output.read_text(encoding="utf-8").splitlines()
        normalized = hashlib.sha256(("\n".join(lines) + "\n").encode()).hexdigest()
        if len(lines) != expected["count"] or normalized != expected["normalized_sha256"]:
            raise RuntimeError("frozen axiom inventory changed: " + driver)
        steps[driver] = {"count": len(lines), "normalized_sha256": normalized}

    output = logs / "new-axioms.txt"
    call(ld + [spec["new_driver"] + ".lean"], root, env, output)
    ax = {}
    for line in output.read_text(encoding="utf-8").splitlines():
        match = re.fullmatch(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", line)
        if match:
            ax[match[1]] = [a.strip() for a in match[2].split(",") if a.strip()]
        else:
            match = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
            if not match:
                raise RuntimeError("unexpected audit output: " + line)
            ax[match[1]] = []
    if list(ax) != spec["new_declarations"] or any(set(values) - STANDARD_AXIOMS for values in ax.values()):
        raise RuntimeError("unexpected theorems or axioms in new proof")

    # A separate LeanChecker call replays every declaration local to each named module.
    # Their imports have already been elaborated from source by the clean project build.
    checker_file = root / "Paper01KernelReplayDriver.lean"
    if checker_file.exists():
        raise FileExistsError(checker_file)
    modules = spec["replay_modules"]
    driver = ("import LeanChecker\nopen Lean\n#eval do\n  let mods : List String := " +
              json.dumps(modules) + "\n  for m in mods do\n    replayFromImports m.toName\n" +
              '    IO.println s!"checked {m}"\n')
    checker_file.write_text(driver, encoding="utf-8")
    try:
        call(ld + [checker_file.name], root, env, logs / "kernel-replay.log")
    finally:
        checker_file.unlink()
    if (logs / "kernel-replay.log").read_text(encoding="utf-8").splitlines() != ["checked " + m for m in modules]:
        raise RuntimeError("incomplete LeanChecker replay")
    return {"frozen_drivers": steps, "new_axioms": ax, "kernel_replayed": modules}


def main():
    args = cli()
    src, runtime, pkgs, logs = (x.resolve() for x in (args.project, args.lean_bin, args.packages, args.out))
    if logs.exists():
        raise FileExistsError("--out must name a new directory")
    logs.mkdir(parents=True)
    spec = json.loads(Path(__file__).with_name("audit-spec.json").read_text(encoding="utf-8"))
    root = logs / "project"
    env = clean_env(runtime)
    exe = ".exe" if os.name == "nt" else ""
    version = subprocess.check_output([runtime / ("lean" + exe), "--version"], env=env, text=True).strip()
    if not re.search(r"version 4\.33\.1\b.*\b819816b2e0a3bf405af45ae5c7af2491d8f5bee6\b", version):
        raise RuntimeError("unexpected Lean distribution: " + version)
    deps = {}
    for dep in json.loads((src / "lake-manifest.json").read_text(encoding="utf-8"))["packages"]:
        rev = subprocess.check_output(["git", "-C", str(pkgs / dep["name"]), "rev-parse", "HEAD"],
                                      env=env, text=True).strip()
        if rev != dep["rev"]:
            raise ValueError("locked package version mismatch: " + dep["name"])
        deps[dep["name"]] = rev
    prepare(src, root, pkgs, spec["source_sha256"])
    assert not (root / ".lake/build").exists()
    call([str(runtime / ("lake" + exe)), "--no-cache", "build"], root, env, logs / "build.log")
    names = sorted(p.stem for p in root.glob("*.lean"))
    missing = [n for n in names if not (root / ".lake/build/lib/lean" / (n + ".olean")).is_file()]
    if missing:
        raise RuntimeError("missing compiled modules: " + repr(missing))
    result = audit(root, logs, runtime, env, spec)
    dump(logs / "verification.json", {"lean": version, "utc": datetime.now(timezone.utc).isoformat(),
         "initial_local_build_outputs": 0, "offline": True, "locked_dependencies": deps,
         "default_build_exit": 0, "local_modules_built": len(names), "source_sha256": spec["source_sha256"], **result})
    print(f"{len(names)} local Lean modules built, {len(result['kernel_replayed'])} module replays verified")
    print(logs / "verification.json")


if __name__ == "__main__":
    main()
