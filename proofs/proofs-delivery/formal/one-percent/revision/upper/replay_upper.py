"""Cold-build the 201-batch upper supplement and replay every mathematical module.

Use a fresh --out, the distributed --archive or --sources (parent of 01-201批),
the pinned Lean --lean-bin and a prebuilt directory of locked --packages.
Optional --base-cache has exactly the same two base project paths as --sources.
"""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from zipfile import ZipFile


UPPER = Path("01-201批/Upper")
BASES = [Path("01-批数差距/Lean"), Path("Lean01-NearLinear-Complete/lean")]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(path):
    return json.loads(path.read_bytes())


def save(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def link_packages(root, packages):
    dest = root / ".lake/packages"
    dest.parent.mkdir(exist_ok=True)
    if os.name == "nt":
        import _winapi
        _winapi.CreateJunction(str(packages), str(dest))
    else:
        dest.symlink_to(packages, target_is_directory=True)


def run(cmd, root, env, log):
    with log.open("wb") as stream:
        status = subprocess.run(cmd, cwd=root, env=env, stdout=stream, stderr=subprocess.STDOUT)
    if status.returncode:
        raise RuntimeError(f"{cmd[0]} exited {status.returncode}. See {log}")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    inp = ap.add_mutually_exclusive_group(required=True)
    inp.add_argument("--sources", type=Path)
    inp.add_argument("--archive", type=Path)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--lean-bin", type=Path, required=True)
    ap.add_argument("--packages", type=Path, required=True)
    ap.add_argument("--base-cache", type=Path)
    a = ap.parse_args()
    out = a.out.resolve()
    out.mkdir(parents=True)
    logs = out / "evidence"
    logs.mkdir()
    root = out / "layout"
    bin_dir, pkgs = a.lean_bin.resolve(), a.packages.resolve()
    env = dict(os.environ)
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LAKE_PACKAGES_DIR"):
        env.pop(key, None)
    env.update(PATH=str(bin_dir) + os.pathsep + env["PATH"], GIT_CONFIG_NOSYSTEM="1",
               GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_COUNT="1", GIT_CONFIG_KEY_0="protocol.allow",
               GIT_CONFIG_VALUE_0="never", GIT_TERMINAL_PROMPT="0", LEAN_NUM_THREADS="2")
    exe = ".exe" if os.name == "nt" else ""
    lake = str(bin_dir / ("lake" + exe))
    version = subprocess.check_output([bin_dir / ("lean" + exe), "--version"], env=env, text=True).strip()
    require("version 4.33.1," in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version, version)
    dirs = [UPPER, *BASES]
    if a.archive:
        with ZipFile(a.archive) as z:
            for name in z.namelist():
                path = Path(name)
                if path.parent not in dirs or not path.name:
                    continue
                target = root / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(z.read(name))
    else:
        for rel in dirs:
            d = root / rel
            d.mkdir(parents=True)
            for f in (a.sources / rel).iterdir():
                if f.is_file():
                    shutil.copyfile(f, d / f.name)
    upper = root / UPPER
    udoc = load(upper / "verification.json")
    lock = load(upper / "lake-manifest.json")
    pins = {p["name"]: p["rev"] for p in lock["packages"] if p["type"] == "git"}
    require(pins == udoc["pinned_git_revisions"] and len(pins) == 9, "dependency lock")
    for name, commit in pins.items():
        rev = subprocess.check_output(["git", "-C", pkgs / name, "rev-parse", "HEAD"], env=env, text=True).strip()
        require(rev == commit, name)
    sources_checked = {}
    reused = {}
    for rel in dirs:
        d = root / rel
        record = load(d / "verification.json")
        require((d / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1", str(rel))
        for name, h in record["sha256"].items():
            require(sha(d / name) == h, f"{rel}/{name}")
        sources_checked[rel.as_posix()] = sha(d / "verification.json")
        link_packages(d, pkgs)
        if rel != UPPER:
            require(udoc["base_manifests_sha256"]["../../" + rel.as_posix()] == sha(d / "verification.json"), str(rel))
            if a.base_cache:
                cached = a.base_cache.resolve() / rel
                for f in [*d.glob("*.lean"), d / "lean-toolchain", d / "lakefile.toml", d / "lake-manifest.json"]:
                    require(sha(cached / f.name) == sha(f), f"base cache source {rel}/{f.name}")
                objects = sorted((cached / ".lake/build/lib/lean").glob("*.olean"))
                require({f.stem for f in objects} == {f.stem for f in d.glob("*.lean")}, str(rel))
                reused[rel.as_posix()] = {p.name:sha(p) for p in objects}
                shutil.copytree(cached / ".lake/build", d / ".lake/build")

    require(not (upper / ".lake/build").exists(), "upper build output must start empty")
    require('-DwarningAsError=true' in (upper / "lakefile.toml").read_text(), "warningAsError")
    run([lake, "--no-cache", "build"], upper, env, logs / "build.log")
    modules = sorted(p.stem for p in upper.glob("*.lean") if p.stem != udoc["audit_module"])
    require(modules == sorted(udoc["kernel_replayed_modules"]), "math module mismatch")
    require({m.stem for m in (upper / ".lake/build/lib/lean").glob("*.olean")} == {*modules,udoc["audit_module"]}, "missing upper objects")
    lean = [lake, "--no-cache", "env", "lean", "-DwarningAsError=true"]
    run([*lean, udoc["audit_module"] + ".lean"], upper, env, logs / "axioms.txt")
    lines = (logs / "axioms.txt").read_text(encoding="utf-8").splitlines()
    require(lines == (upper / "axioms.txt").read_text(encoding="utf-8").splitlines(), "published axiom statements differ")
    for line in lines:
        m = re.fullmatch(r"'[^']+' depends on axioms: \[([^\]]*)\]", line)
        require(bool(m) and set(m[1].split(", ")) <= ALLOWED, "unexpected axiom: " + line)
    driver = out / "KernelReplay.lean"
    driver.write_text("import LeanChecker\nopen Lean\n#eval do\n" +
                      "  let mods : List String := " + json.dumps(modules) + "\n" +
                      '  for m in mods do\n    replayFromImports m.toName\n    IO.println s!"kernel-ok {m}"\n',encoding="utf-8")
    run([*lean, driver], upper, env, logs / "kernel-replay.log")
    require((logs / "kernel-replay.log").read_text(encoding="utf-8").splitlines() == ["kernel-ok " + m for m in modules], "missing replays")
    recompiled = sorted(set(re.findall(r"\bBuilt ([A-Za-z_][A-Za-z0-9_]*) \(", (logs / "build.log").read_text(encoding="utf-8"))))
    result = {"utc": datetime.now(timezone.utc).isoformat(), "lean":version, "external_revision_lock":pins,
              "frozen_manifests_sha256":sources_checked, "base_objects_supplied_with_prior_source_checks":reused,
              "initial_upper_objects":0, "upper_math_modules":modules,"upper_audit_driver":udoc["audit_module"],
              "external_cache_reused":True,"warnings_as_errors":True,"lake_build_exit":0,"compiled_upper_files":len(modules)+1,
              "compiled_modules_reported_in_build_log":recompiled,
              "all_upper_modules_replayed_this_run":modules,"axiom_output_matches_frozen_record":True,
              "axiom_statement_count":len(lines),"audited_principals":udoc["principal_theorems"],
              "only_axioms_in_inventory":sorted(ALLOWED),"upper_source_sha256":{f.name:sha(f) for f in sorted(upper.glob("*.lean"))}}
    if a.archive:
        result["input_archive_sha256"] = sha(a.archive)
    save(logs / "verification.json",result)
    print(f"PASS {len(modules)} math kernel replays, {len(lines)} matching axiom statements")


if __name__ == "__main__":
    main()
