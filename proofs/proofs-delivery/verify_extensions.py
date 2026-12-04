"""Strictly rebuild and kernel-replay one packaged paper-01 extension, offline.

Use Python 3.11+, the pinned Lean binary directory, Git, and the nine locked
dependency checkouts with compiled libraries. Supply a new --out directory.
By default the required historical imports are built from the distributed
sources. To reuse a strict historical build, pass its build/objects directory
to --frozen-objects; inventory.json and strict-receipts/ must be its siblings.
Every module distributed in the selected extension and its transitive imports
from sibling extensions are built from source and replayed. Historical imports
outside the selected extension may use the strict cache described above. See
audit.json after success and logs/ for the compiler, replay and axiom checks.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath, PureWindowsPath
import re
import shutil
import subprocess
import sys
import tomllib


ROOT = Path(__file__).resolve().parent
LEAN_COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MODULE = re.compile(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*")
IMPORT = re.compile(r"^[ \t]*(?:(?:public|meta|private)\s+)*import[ \t]+(.+)$", re.M)
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read_json(path):
    return json.loads(path.read_bytes())


def available_projects(manifest):
    projects = set()
    for name in manifest:
        parts = name.split("/")
        if len(parts) >= 3 and parts[0] == "extensions" and parts[-1].endswith(".lean"):
            require(re.fullmatch("[A-Za-z][A-Za-z0-9_-]*", parts[1]), f"Invalid extension name: {name}")
            projects.add(parts[1])
    return sorted(projects)


def distributed(name, manifest):
    parts = PurePosixPath(name).parts
    require(parts and not PureWindowsPath(name).drive and not name.startswith("/")
            and "\\" not in name and ".." not in parts, f"Invalid distribution path: {name}")
    path = (ROOT / name).resolve()
    require(path.is_relative_to(ROOT) and path.is_file(), f"Missing distribution file: {name}")
    require(manifest.get(name) == digest(path), f"Unlisted or changed distribution file: {name}")
    return path


def lock(path):
    packages = [p for p in read_json(path)["packages"] if p["type"] == "git"]
    pins = {p["name"]: p["rev"] for p in packages}
    require(len(pins) == len(packages) == 9, f"Expected nine distinct locked repositories in {path}")
    for name, rev in pins.items():
        require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_-]*", name) and re.fullmatch("[a-f0-9]{40}", rev),
                f"Invalid repository name or revision: {name}")
    return pins


def extension_index(manifest):
    """Index shipped source paths without reading unrelated projects' modules."""
    index = {}
    for name in sorted(manifest):
        if not name.startswith("extensions/") or not name.endswith(".lean"):
            continue
        _, project, relative_name = name.split("/", 2)
        relative = PurePosixPath(relative_name)
        if relative.parts[0] == "bridges":
            relative = relative.relative_to("bridges")
        module = ".".join(relative.with_suffix("").parts)
        require(MODULE.fullmatch(module), f"Invalid module path: {name}")
        providers = index.setdefault(module, {})
        require(project not in providers, f"Repeated module in {project}: {module}")
        providers[project] = name
    return index


def source_header(source):
    """Read the import header and distinguish import-only indices from proof files."""
    depth = 0
    imports = []
    index = True
    for line in source.splitlines():
        visible = []
        pos = 0
        for mark in re.finditer(r"/-|-/|--", line):
            if not depth:
                visible.append(line[pos:mark.start()])
                if mark[0] == "--":
                    pos = len(line)
                    break
            if mark[0] == "/-":
                depth += 1
                visible.append(" ")
            elif mark[0] == "-/":
                if not depth:
                    raise ValueError("Unmatched Lean block-comment terminator in import header")
                depth -= 1
            pos = mark.end()
        if not depth:
            visible.append(line[pos:])
        code = "".join(visible).strip()
        if code:
            if code in {"module", "prelude"}:
                index = False
                continue
            match = IMPORT.fullmatch(code)
            if not match:
                return imports, False
            names = match[1].split()
            require(names and all(MODULE.fullmatch(item) for item in names), f"Unrecognized import: {code}")
            imports.extend(names)
    require(not depth, "Unclosed Lean block comment in import header")
    return imports, index and bool(imports)


def project_root(owner, module, name, manifest):
    if "." in module or name != f"extensions/{owner}/{module}.lean":
        return False
    spec = f"extensions/{owner}/lakefile.toml"
    if spec in manifest:
        lake = tomllib.loads(distributed(spec, manifest).read_text(encoding="utf-8-sig"))
        roots = {m for lib in lake.get("lean_lib", [])
                 if lib["name"] in lake.get("defaultTargets", [lib["name"]])
                 for m in lib.get("roots", [lib["name"]])}
        return module in roots
    return module == owner or module == "Main" or any(
        key.startswith(f"extensions/{owner}/{module}/") and key.endswith(".lean") for key in manifest)


def dependency_plan(project, manifest, inventory):
    index = extension_index(manifest)
    roots = sorted(m for m, providers in index.items() if project in providers)
    require(roots, f"No Lean sources listed in SHA256SUMS.json for {project}")
    historical = inventory["source_modules"]
    extension, files = {}, {}
    resolution = {}
    graph = {}
    visiting = set()
    order = []

    def resolve(module):
        providers = index.get(module, {})
        paths = {owner: distributed(key, manifest) for owner, key in providers.items()}
        hashes = {owner: manifest[key] for owner, key in providers.items()}
        # Proof modules must denote the identical source wherever shipped.
        # Independent import-only project entry points are kept local to their root.
        incompatible = set()
        if len(set(hashes.values())) > 1:
            require(project in providers and module not in historical and
                    all(project_root(owner, module, key, manifest) and
                        source_header(paths[owner].read_text(encoding="utf-8-sig"))[1]
                        for owner, key in providers.items()),
                    f"Conflicting sources for {module}: {', '.join(providers.values())}")
            incompatible = {owner for owner, h in hashes.items() if h != hashes[project]}
        if module in historical:
            entry = historical[module]
            require(all(h == entry["source_sha256"] for h in hashes.values()), f"Historical source mismatch: {module}")
            if project not in providers:
                origin = next((p for p in entry["origins"] if "formal/" + p in manifest), None)
                require(origin or providers, f"No shipped source for historical module {module}")
            else:
                origin = None
            if origin:
                require(PurePosixPath(origin).name == module + ".lean", f"Bad historical origin: {origin}")
                src = distributed("formal/" + origin, manifest)
                require(digest(src) == entry["source_sha256"], f"Historical source mismatch: {module}")
                return src, None, incompatible
        owner = project if project in providers else min(providers)
        extension[module] = paths[owner]
        return paths[owner], owner, incompatible

    def visit(module, caller):
        if module not in resolution:
            resolution[module] = resolve(module)
        src, owner, incompatible = resolution[module]
        require(caller not in incompatible, f"{caller} imports its own incompatible project index {module}")
        if module in graph:
            return
        require(module not in visiting, f"Cyclic local import: {module}")
        visiting.add(module)
        files[module] = src
        imports, _ = source_header(src.read_text(encoding="utf-8-sig"))
        for dep in imports:
            if dep in index or dep in historical:
                visit(dep, owner)
            else:
                require(dep.split(".")[0] in {"Mathlib", "Lean", "Std", "Init"},
                        f"Unknown local or external import in {module}: {dep}")
        visiting.remove(module)
        graph[module] = imports
        order.append(module)

    for name in roots:
        visit(name, project)
    return extension, files, graph, order


def capture(cmd, env):
    return subprocess.check_output(cmd, env=env, encoding="utf8").strip()


def run_logged(cmd, cwd, env, log):
    with log.open("wb") as stream:
        result = subprocess.run(cmd, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT)
    require(result.returncode == 0, f"Exit {result.returncode}, see {log}")


def lean_environment(bindir, packages, objects, pins):
    env = dict(os.environ)
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_PACKAGES_DIR"):
        env.pop(key, None)
    env.update(PATH=str(bindir) + os.pathsep + env.get("PATH", ""), LEAN_NUM_THREADS="1")
    lean = bindir / ("lean.exe" if os.name == "nt" else "lean")
    version = capture([lean, "--version"], env)
    require("version 4.33.1," in version and LEAN_COMMIT in version, f"Wrong Lean: {version}")
    paths = [objects]
    for name, rev in pins.items():
        pkg = packages / name
        git = ["git", "-C", pkg]
        require(capture([*git, "rev-parse", "HEAD"], env) == rev, f"Wrong checkout: {name}")
        require(not capture([*git, "diff", "--name-only", "HEAD", "--"], env), f"Tracked edits: {name}")
        library = pkg / ".lake/build/lib/lean"
        if library.is_dir():
            paths.append(library)
    require((packages / "mathlib/.lake/build/lib/lean/Mathlib").is_dir(), "Missing mathlib object cache")
    env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
    return lean, env, version


def cached_build(objects, version, pins):
    require(objects.is_dir() and objects.name == "objects", "Expected the strict build's objects directory")
    info = read_json(objects.parent / "inventory.json")
    require(info["toolchain"] == version and info["external_commits"] == pins and info["strict_warnings"] is True,
            "Historical object inventory has a different compiler, lock, or warning mode")
    return info["source_modules"]


AUDIT_BODY = r'''
open Lean
run_cmd do
  let env ← getEnv
  let mods : List String := __MODULES__
  for mod in mods do
    let some idx := env.getModuleIdx? mod.toName | throwError "missing {mod}"
    let data := env.header.moduleData[idx.toNat]!
    IO.println s!"MODULE\t{mod}"
    for n in data.constNames do
      let some ci := env.find? n | throwError "missing {n}"
      if ci.isAxiom then throwError "new axiom {n}"
      unless ci.isTheorem do continue
      let axs ← Lean.collectAxioms n
      let names := String.intercalate "," (axs.toList.map toString)
      IO.println s!"THEOREM\t{mod}\t{n}\t{names}"
'''


def verify(args):
    manifest = read_json(ROOT / "SHA256SUMS.json")["files"]
    projects = available_projects(manifest)
    require(args.project in projects, "Choose a project in the distribution: " + ", ".join(projects))
    inventory = read_json(distributed("formal-audit/evidence/inventory.json", manifest))
    pins = lock(distributed("formal/project/lake-manifest.json", manifest))
    require(pins == inventory["external_commits"], "Shipped external locks disagree")
    extension, files, graph, order = dependency_plan(args.project, manifest, inventory)
    source_projects = sorted({p.relative_to(ROOT).parts[1] for p in extension.values()})
    for owner in source_projects:
        lock_name = f"extensions/{owner}/lake-manifest.json"
        if lock_name in manifest:
            require(lock(distributed(lock_name, manifest)) == pins, f"Extension dependency lock differs: {owner}")
    out = args.out.resolve()
    require(not out.is_relative_to(ROOT), "--out must be outside the source distribution")
    out.mkdir(parents=True, exist_ok=False)
    sources, objects, logs = [out / n for n in ("sources", "objects", "logs")]
    for folder in (sources, objects, logs):
        folder.mkdir()
    lean, env, version = lean_environment(args.bin.resolve(), args.packages.resolve(), objects, pins)
    strict = [lean, "-j1", "-DwarningAsError=true"]
    frozen = args.frozen_objects.resolve() if args.frozen_objects else None
    previous = cached_build(frozen, version, pins) if frozen else {}
    records = {}
    for i, module in enumerate(order, 1):
        rel = Path(*module.split("."))
        built = (objects / rel).with_suffix(".olean")
        built.parent.mkdir(parents=True, exist_ok=True)
        source_hash = digest(files[module])
        reused = bool(frozen and module not in extension)
        if reused:
            require(previous.get(module, {}).get("source_sha256") == source_hash,
                    f"Historical object was built from different source: {module}")
            receipt = read_json(frozen.parent / "strict-receipts" / (module + ".json"))
            shutil.copyfile(frozen / (module + ".olean"), built)
            require(digest(built) == receipt["olean_sha256"], f"Historical strict receipt mismatch: {module}")
        else:
            src = (sources / rel).with_suffix(".lean")
            src.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(files[module], src)
            require(digest(src) == source_hash, f"Source changed during staging: {module}")
            run_logged([*strict, "-o", built, src.relative_to(sources)], sources, env, logs / (module + ".build.log"))
        records[module] = {"source": files[module].relative_to(ROOT).as_posix(), "source_sha256": source_hash,
                           "olean_sha256": digest(built), "reused_strict_object": reused, "imports": graph[module]}
        print(f"{i}/{len(order)} {module}", flush=True)

    replayed = sorted(extension)
    for module in replayed:
        driver = out / "KernelReplay.lean"
        driver.write_text("import LeanChecker\nopen Lean\n#eval do\n"
                          f"  replayFromImports `{module}\n"
                          f'  IO.println "replayed {module}"\n', encoding="utf8")
        log = logs / (module + ".kernel.log")
        run_logged([*strict, driver.name], out, env, log)
        require(log.read_text(encoding="utf8").splitlines() == ["replayed " + module], f"Incomplete replay: {log}")

    driver = out / "DeclarationAudit.lean"
    driver.write_text("import Lean\nimport Lean.Util.CollectAxioms\n" + "".join(f"import {m}\n" for m in replayed)
                      + AUDIT_BODY.replace("__MODULES__", json.dumps(replayed)), encoding="utf8")
    log = logs / "axioms.log"
    run_logged([*strict, driver.name], out, env, log)
    names = []
    theorems = {m: {} for m in replayed}
    for line in log.read_text(encoding="utf8").splitlines():
        fields = line.split("\t")
        if len(fields) == 2 and fields[0] == "MODULE":
            names.append(fields[1])
        elif len(fields) == 4 and fields[0] == "THEOREM":
            _, m, n, axioms = fields
            used = sorted(axioms.split(",")) if axioms else []
            require(m in theorems and n not in theorems[m] and set(used) <= ALLOWED_AXIOMS,
                    f"Unexpected theorem/axioms: {line}")
            theorems[m][n] = used
        else:
            raise ValueError(f"Unexpected output in {log}: {line}")
    require(names == replayed and any(theorems.values()), "Incomplete declaration audit")
    report = {"project": args.project, "source_projects": source_projects,
              "compiler": version, "strict_warnings": True, "external_commits": pins,
              "manifest_sha256": digest(ROOT / "SHA256SUMS.json"), "modules": records,
              "kernel_replay": replayed, "theorems": theorems, "allowed_axioms": sorted(ALLOWED_AXIOMS)}
    (out / "audit.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf8")
    print(f"Replayed {len(replayed)} modules; report: {out / 'audit.json'}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path, required=True, help="exact Lean 4.33.1 bin directory")
    parser.add_argument("--packages", type=Path, required=True, help="locked .lake/packages with compiled libraries")
    parser.add_argument("--out", type=Path, required=True, help="new directory for objects, logs and audit.json")
    parser.add_argument("--project", required=True, help="project name listed under extensions/ in the distribution")
    parser.add_argument("--frozen-objects", type=Path, help="verified strict historical build/objects directory")
    try:
        verify(parser.parse_args())
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
        sys.exit(f"Verification failed: {error}")


if __name__ == "__main__":
    main()
