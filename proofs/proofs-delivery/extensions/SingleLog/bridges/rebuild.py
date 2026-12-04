"""Clean rebuild and independent kernel replay of the original-model scanner bridge."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))


def save(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def locate(override, candidates, marker):
    for path in ([override] if override is not None else candidates):
        if (path / marker).is_file():
            return path.resolve()
    raise ValueError(f"Cannot find {marker} in " + ", ".join(map(str, [override] if override else candidates)))


def imports(path):
    """Read Lean header declarations, skipping nested block comments and line comments."""
    depth = 0
    for line in path.read_text(encoding="utf-8-sig").splitlines():
        code = []
        i = 0
        while i < len(line):
            pair = line[i:i+2]
            if pair == "/-":
                depth += 1
                i += 2
            elif depth and pair == "-/":
                depth -= 1
                i += 2
            elif depth:
                i += 1
            elif pair == "--":
                break
            else:
                code.append(line[i])
                i += 1
        cmd = "".join(code).strip()
        if not cmd or cmd in {"module", "prelude"}:
            continue
        match = re.fullmatch(r"(?:(?:public|meta|private)\s+)*import\s+([\w.]+)", cmd)
        if match:
            yield match[1]
        else:
            require("import " not in cmd, f"Unsupported import syntax in {path}: {cmd}")
            break


def revisions(manifest):
    return {p["name"]: p["rev"] for p in read_json(manifest)["packages"]}


def closure(bridge, single, historical):
    shared = sorted({p.name for p in single.glob("*.lean")} & {p.name for p in historical.glob("*.lean")})
    for file in shared:
        require((single/file).read_bytes() == (historical/file).read_bytes(), f"Conflicting local module: {file}")
    frozen = read_json(single/"frozen-imports.json")
    for name, digest in frozen.items():
        require(sha(single/(name + ".lean")) == digest, f"Changed frozen SingleLog input: {name}")
    sources, origins, order, active, external = {}, {}, [], set(), set()
    index = historical/"verification.json"
    archived = read_json(index).get("sha256", {}) if index.is_file() else {}

    def visit(name):
        require(name not in active, f"Cyclic import of {name}")
        if name in sources:
            return
        rel = Path(*name.split(".")).with_suffix(".lean")
        if name == bridge.stem:
            file, origin = bridge, "bridge"
        else:
            paths = [p/rel for p in (single, historical) if (p/rel).is_file()]
            if not paths:
                require(name.split(".")[0] in {"Mathlib", "Lean", "Init", "Std", "Batteries", "Aesop",
                                               "Qq", "Plausible", "ProofWidgets", "ImportGraph",
                                               "LeanSearchClient", "Cli"}, f"Missing local module: {name}")
                external.add(name)
                return
            require(len(paths) == 1 or paths[0].read_bytes() == paths[1].read_bytes(),
                    f"Conflicting local module: {name}")
            file = paths[0]
            origin = "shared" if len(paths) == 2 else ("historical" if file == historical/rel else "singlelog")
            if (historical/rel).is_file() and rel.as_posix() in archived:
                require(sha(file) == archived[rel.as_posix()], f"Frozen verification hash mismatch: {name}")
        active.add(name)
        for dependency in imports(file):
            visit(dependency)
        active.remove(name)
        sources[name], origins[name] = file, origin
        order.append(name)

    visit(bridge.stem)
    return sources, origins, order, sorted(external)


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--module", choices=["ScannerOriginalModel", "ZeroOriginalModel"], default="ScannerOriginalModel")
    parser.add_argument("--bridge", type=Path, help="Override location of the selected bridge source")
    parser.add_argument("--singlelog", type=Path)
    parser.add_argument("--historical", type=Path)
    parser.add_argument("--bin", type=Path, help="Lean 4.33.1 bin directory (otherwise use PATH)")
    parser.add_argument("--packages", type=Path, help="Pinned Lake .lake/packages directory")
    parser.add_argument("--out", type=Path, help="New audit directory (must not yet exist)")
    parser.add_argument("--plan", action="store_true", help="Check the source closure only, without writing files")
    args = parser.parse_args()
    name = args.module
    targets = ["bridge", "window", "classical_budget"]
    if name == "ZeroOriginalModel":
        targets.insert(1, "joint")
    theorem_names = [f"Paper01.SingleLog.{name}.{thm}" for thm in targets]
    bridge = (args.bridge or here/(name+".lean")).resolve()
    require(bridge.is_file() and bridge.name == name+".lean", f"Missing bridge source: {bridge}")
    declared = re.findall(r"^#print axioms\s+(\w+)\s*$", bridge.read_text(encoding="utf-8-sig"), re.M)
    require(sorted(declared) == sorted(targets), f"Bridge #print axioms declarations differ: {declared}")
    single = locate(args.singlelog, [here.parent, here.parent/"SingleLog"], Path("SingleLog/ScannerMain.lean"))
    bases = [single.parent, *single.parents[1:3]]
    candidates = [base/suffix for base in bases for suffix in
                  ("formal/lean", "formal/project", "proofs-delivery/formal/lean", "proofs-delivery/formal/project")]
    historical = locate(args.historical, candidates, "CrossOriginalModel.lean")
    require((single/"lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.1", "Wrong toolchain lock")
    pins = revisions(single/"lake-manifest.json")
    require(len(pins) == 9, "Expected nine locked git dependencies")
    require(pins.get("mathlib") == MATHLIB, "Wrong mathlib revision")
    if (historical/"lake-manifest.json").is_file():
        require(revisions(historical/"lake-manifest.json") == pins, "Historical dependency revisions differ")
    sources, origins, order, external = closure(bridge, single, historical)
    digests = {name: sha(sources[name]) for name in order}
    closure_hash = hashlib.sha256(json.dumps(digests, sort_keys=True).encode()).hexdigest()
    plan = {"source_roots": {"historical": str(historical), "singlelog": str(single), "bridge": str(bridge)},
            "order": order, "origin": origins, "external_imports": external,
            "revisions": pins, "source_sha256": digests, "closure_sha256": closure_hash}
    print(f"Source closure: {len(order)} modules, {len(external)} direct external imports; SHA-256 {closure_hash}",
          flush=True)
    print(f"Frozen sources: {historical}\nSingleLog: {single}\nBridge: {bridge}", flush=True)
    if args.plan:
        return
    require(args.out, "Provide --out for a new build directory")
    output = args.out.resolve()
    require(not output.exists(), f"Build directory must be new: {output}")
    if args.bin:
        bindir = args.bin.resolve()
    else:
        executable = shutil.which("lean")
        require(executable, "Provide --bin or place the pinned lean on PATH")
        bindir = Path(executable).resolve().parent
    suffix = ".exe" if os.name == "nt" else ""
    lean, checker = [bindir/(name+suffix) for name in ("lean", "leanchecker")]
    require(lean.is_file() and checker.is_file(), f"Missing lean or leanchecker in {bindir}")
    version = subprocess.check_output([str(lean), "--version"], text=True).strip()
    require("4.33.1" in version and COMMIT in version, f"Wrong compiler: {version}")
    packages = (args.packages or (single/".lake/packages")).resolve()
    libs = []
    for name, rev in pins.items():
        root = packages/name
        actual = subprocess.check_output(["git", "-C", str(root), "rev-parse", "HEAD"], text=True).strip()
        require(actual == rev, f"{name}: expected {rev}, got {actual}")
        edited = subprocess.check_output(["git", "-C", str(root), "diff", "--name-only", "HEAD", "--"], text=True)
        require(not edited.strip(), f"Modified tracked dependency sources in {root}")
        lib = root/".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(lib)
    require((packages/"mathlib/.lake/build/lib/lean/Mathlib").is_dir(), "Missing mathlib object cache")
    output.mkdir(parents=True, exist_ok=False)
    src, obj, logs = [output/d for d in ("src", "lib", "logs")]
    for d in (src, obj, logs):
        d.mkdir()
    save(output/"plan.json", plan)
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(map(str, [obj, *libs]))
    env["PATH"] = str(bindir) + os.pathsep + env.get("PATH", "")
    env["LEAN_NUM_THREADS"] = "1"
    for variable in ("LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_PACKAGES_DIR"):
        env.pop(variable, None)

    def run(label, command):
        log = logs/(label+".txt")
        with log.open("wb") as stream:
            result = subprocess.run(list(map(str, command)), cwd=obj, env=env, stdout=stream,
                                    stderr=subprocess.STDOUT)
        require(result.returncode == 0, f"{label} failed (exit {result.returncode}); see {log}")
        return log

    built = {}
    for i, name in enumerate(order, 1):
        rel = Path(*name.split(".")).with_suffix(".lean")
        file, module = src/rel, (obj/rel).with_suffix(".olean")
        file.parent.mkdir(parents=True, exist_ok=True)
        module.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(sources[name], file)
        require(sha(file) == digests[name], f"Source changed while preparing build: {name}")
        run(name+".compile", [lean, "-j1", "-DwarningAsError=true", "-R", src, "-o", module, file])
        built[name] = sha(module)
        print(f"[{i}/{len(order)}] {name}", flush=True)
    kernel = run(args.module+".kernel", [checker, "-v", args.module])
    audit = src/"ScannerBridgeAxiomAudit.lean"
    audit.write_text(f"import {args.module}\n" + "".join("#print axioms " + n + "\n" for n in theorem_names),
                     encoding="utf-8")
    log = run(args.module+".axioms", [lean, "-j1", "-DwarningAsError=true", "-R", src, audit])
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log.read_text(encoding="utf-8"))
    require(sorted(name for name, _ in reports) == sorted(theorem_names), f"Incomplete axiom audit; see {log}")
    axioms = {name: sorted(a.strip() for a in items.split(",") if a.strip()) for name, items in reports}
    for name, used in axioms.items():
        require(set(used) <= AXIOMS, f"Unexpected axioms in {name}: {used}")
    save(output/"evidence.json", {"compiler": version, "plan_sha256": sha(output/"plan.json"),
         "closure_sha256": closure_hash, "olean_sha256": built, "kernel_replay": args.module,
         "kernel_log_sha256": sha(kernel), "axioms": axioms, "axiom_log_sha256": sha(log)})
    print(f"Rebuilt {len(order)} modules. Kernel replay and axiom checks passed. Evidence: {output/'evidence.json'}")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
