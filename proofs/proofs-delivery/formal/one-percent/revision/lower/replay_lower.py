"""Cold-build and replay the percentage-precision lower bound from its delivered zip."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import tomllib
from zipfile import ZipFile


LEE = "01-201批/Lean"
BASE = ("01-批数差距/Lean", "Lean01-NearLinear-Complete/lean")
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def file_hash(path):
    return sha(path.read_bytes())


def write_json(path, data):
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def verify(ok, desc):
    if not ok:
        raise ValueError(desc)


def package_link(source, target):
    if os.name == "nt":
        import _winapi
        _winapi.CreateJunction(str(source), str(target))
    else:
        target.symlink_to(source, target_is_directory=True)


def lines(path):
    return path.read_text(encoding="utf-8").splitlines()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    source = cli.add_mutually_exclusive_group(required=True)
    source.add_argument("--zip", type=Path, help="original lower/upper handoff ZIP")
    source.add_argument("--tree", type=Path, help="unpacked directory containing 01-201批 and both path dependencies")
    cli.add_argument("--lean-bin", required=True, type=Path)
    cli.add_argument("--packages", required=True, type=Path,
                     help="prebuilt external .lake/packages at the exact locked revisions")
    cli.add_argument("--out", required=True, type=Path, help="new initially nonexistent directory")
    cli.add_argument("--gap-cache", type=Path, help="optional matching previously built gap project")
    cli.add_argument("--cross-cache", type=Path, help="optional matching previously built cross project")
    args = cli.parse_args()
    out, runtime, packages = (x.resolve() for x in (args.out, args.lean_bin, args.packages))
    out.mkdir(parents=True, exist_ok=False)
    layout, evidence = out / "workspace", out / "evidence"
    evidence.mkdir()
    zip_hash = None
    if args.zip is not None:
        zip_hash = file_hash(args.zip)
        with ZipFile(args.zip) as archive:
            verify(archive.testzip() is None, "zip CRC")
            for item in archive.infolist():
                k = PurePosixPath(item.filename)
                verify(not k.is_absolute() and ".." not in k.parts and ".lake" not in k.parts,
                       "invalid archive member")
                if any(k.parent.as_posix() == d for d in (LEE, *BASE)) and not item.is_dir():
                    archive.extract(item, layout)
    else:
        for rel in (LEE, *BASE):
            origin, target = args.tree / rel, layout / rel
            target.mkdir(parents=True)
            for path in sorted(origin.iterdir()):
                if path.is_file():
                    shutil.copyfile(path, target / path.name)
    env = os.environ.copy()
    for k in ("LEAN_PATH", "LEAN_SRC_PATH", "LAKE_PACKAGES_DIR"):
        env.pop(k, None)
    env.update(PATH=str(runtime)+os.pathsep+env["PATH"], LEAN_NUM_THREADS="2",
               GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_COUNT="1",
               GIT_CONFIG_KEY_0="protocol.allow", GIT_CONFIG_VALUE_0="never", GIT_TERMINAL_PROMPT="0")
    exe = ".exe" if os.name == "nt" else ""
    lake, lean = runtime / ("lake"+exe), runtime / ("lean"+exe)
    version = subprocess.check_output([lean, "--version"], env=env, text=True).strip()
    verify("4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version, "Lean version")
    root = layout / LEE
    release = json.loads((root / "verification.json").read_bytes())
    pinned = release["pinned_git_revisions"]
    for name, rev in pinned.items():
        actual = subprocess.check_output(["git", "-C", str(packages / name), "rev-parse", "HEAD"],
                                         env=env, text=True).strip()
        verify(rev == actual, "external package revision: " + name)

    manifests, cache_info = {}, {}
    for rel, cache in zip((LEE, *BASE), (None, args.gap_cache, args.cross_cache)):
        directory = layout / rel
        manifest = directory / "verification.json"
        rec = json.loads(manifest.read_bytes())
        manifests[rel] = file_hash(manifest)
        if rel != LEE:
            verify(manifests[rel] == release["base_manifests_sha256"]["../../"+rel], rel)
        lock = json.loads((directory / "lake-manifest.json").read_bytes())
        verify({dep["name"]: dep["rev"] for dep in lock["packages"] if dep["type"] == "git"} == pinned, rel + " lock")
        files = rec["sha256"]
        for name, digest in files.items():
            verify(file_hash(directory / name) == digest, f"{rel}/{name}")
        verify({p.name for p in directory.glob("*.lean")} == {k for k in files if k.endswith(".lean")},
               "complete source inventory: "+rel)
        lakedir = directory / ".lake"
        lakedir.mkdir()
        package_link(packages, lakedir / "packages")
        if cache is None:
            continue
        for name, digest in files.items():
            if name.endswith(".lean") or name in {"lakefile.toml","lake-manifest.json","lean-toolchain"}:
                verify(file_hash(cache / name) == digest, f"cache source/config differs: {rel}/{name}")
        src_objects = cache / ".lake/build"
        shutil.copytree(src_objects, lakedir / "build")
        cache_info[rel] = {p.relative_to(src_objects).as_posix(): file_hash(p)
                           for p in sorted(src_objects.rglob("*.olean"))}
    mods = sorted(p.stem for p in root.glob("*.lean"))
    frozen = sorted(release["sources_in_default_target"])
    audit = release["audit_module"]
    cfg = tomllib.loads((root / "lakefile.toml").read_text(encoding="utf-8"))
    verify(set(cfg["lean_lib"][0]["roots"]) == set(mods) == set([*frozen, audit]), "roots")
    verify("-DwarningAsError=true" in cfg["moreLeanArgs"], "warnings")
    verify(not (root / ".lake/build").exists(), "prebuilt add-on outputs")

    def call(command, log):
        with log.open("wb") as stream:
            code = subprocess.run(command, cwd=root, env=env, stdout=stream, stderr=subprocess.STDOUT).returncode
        verify(code == 0, f"exit {code}: {log}")

    write_json(evidence / "cold-start.json", {"initial_local_oleans": 0, "source_zip_sha256": zip_hash,
               "source_manifest_sha256": manifests, "reused_base_oleans": cache_info, "pinned_revisions": pinned,
               "target_roots": mods, "version": version})
    call([lake, "--no-cache", "build"], evidence / "build.log")
    objects = root / ".lake/build/lib/lean"
    verify(all((objects / (m+".olean")).is_file() for m in mods), "compiled local modules")
    basecmd = [lake, "--no-cache", "env", "lean", "-DwarningAsError=true"]
    call([*basecmd, audit+".lean"], evidence / "axioms.txt")
    actual = lines(evidence / "axioms.txt")
    expected = lines(root / "axioms.txt")
    verify(actual == expected, "public theorem inventory mismatch")
    all_axioms = {}
    for line in actual:
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]*)\]", line)
        if match:
            all_axioms[match[1]] = [v.strip() for v in match[2].split(",") if v.strip()]
            verify(set(all_axioms[match[1]]) <= ALLOWED, "unexpected axiom")
        else:
            match = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
            verify(match, "unexpected output: " + line)
            all_axioms[match[1]] = []
    def replay(group):
        i, chunk = group
        driver = root / f"IndependentReplay{i}.lean"
        verify(not driver.exists(), "driver collision")
        driver.write_text("import LeanChecker\nopen Lean\n#eval do\n  let mods : List String := " +
                          json.dumps(chunk) + "\n  for m in mods do\n    replayFromImports m.toName\n" +
                          '    IO.println s!"kernel-ok {m}"\n', encoding="utf-8")
        log = evidence / f"kernel-{i}.log"
        call([*basecmd, driver.name], log)
        verify(lines(log) == ["kernel-ok " + m for m in chunk], "kernel output " + str(i))
        return chunk
    with ThreadPoolExecutor(max_workers=2) as pool:
        completed = sorted(m for group in pool.map(replay, enumerate((frozen[::2], frozen[1::2]))) for m in group)
    verify(completed == frozen == sorted(release["kernel_replayed_modules"]), "incorrect kernel inventory")
    result = {"lean": version, "source_zip_sha256": zip_hash, "initial_local_oleans": 0,
              "local_compiled_modules":len(mods), "default_build_exit": 0, "configuration_warnings_as_errors": True,
              "kernel_replayed_modules": completed, "kernel_replay_exit": 0, "new_compile_origin": "all add-on Lean files from zip",
              "path_cache_module_counts":{k: len(v) for k,v in cache_info.items()}, "external_dependencies":pinned,
              "source_manifest_sha256": manifests, "axiom_inventory_rows":len(actual),
              "matched_frozen_axiom_file":True, "principal_axioms":{p: all_axioms[p] for p in release["principal_theorems"]}}
    write_json(evidence / "verification.json", result)
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
