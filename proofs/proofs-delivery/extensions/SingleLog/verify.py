"""Clean finite-module rebuild with pinned external libraries; replay each new module."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from hashlib import sha256
import argparse
import json
import os
from pathlib import Path
import re
import subprocess


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--bin", type=Path, required=True, help="Lean 4.33.1 bin directory")
    args.add_argument("--packages", type=Path, required=True, help="Pinned Lake package checkouts with olean caches")
    args.add_argument("--out", type=Path, required=True, help="Fresh output directory")
    args.add_argument("--jobs", type=int, default=1)
    config = args.parse_args()
    root = Path(__file__).resolve().parent
    target = config.out.resolve()
    target.mkdir(parents=True, exist_ok=False)
    bindir = config.bin.resolve()
    suffix = ".exe" if os.name == "nt" else ""
    lean, checker = [bindir / (name + suffix) for name in ("lean", "leanchecker")]
    env = dict(os.environ)
    env["PATH"] = str(bindir) + os.pathsep + env["PATH"]
    env["LEAN_NUM_THREADS"] = "1"
    env.pop("LEAN_SRC_PATH", None)
    obj = target / "lib"
    logs = target / "logs"
    obj.mkdir()
    logs.mkdir()
    pins = json.loads((root / "lake-manifest.json").read_text("utf8"))["packages"]
    libs = [str(obj)]
    for package in pins:
        directory = config.packages.resolve() / package["name"]
        rev = subprocess.check_output(["git", "-C", str(directory), "rev-parse", "HEAD"], text=True).strip()
        require(rev == package["rev"], f"External checkout mismatch: {package['name']}")
        library = directory / ".lake/build/lib/lean"
        if library.is_dir():
            libs.append(str(library))
    env["LEAN_PATH"] = os.pathsep.join(libs)
    version = subprocess.check_output([str(lean), "--version"], text=True, env=env)
    require("819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version, "Wrong compiler")
    files = {p.relative_to(root).with_suffix("").as_posix().replace("/", "."): p
             for p in [*root.glob("*.lean"), *(root / "SingleLog").glob("*.lean")]}
    frozen = json.loads((root / "frozen-imports.json").read_text("utf8"))
    digest = lambda p: sha256(p.read_bytes()).hexdigest()
    for module, fingerprint in frozen.items():
        require(digest(files[module]) == fingerprint, f"Archived source changed: {module}")
    deps = {m: set(re.findall(r"^(?:public )?import\s+([\w.]+)", p.read_text("utf8"), flags=re.M)) & files.keys()
            for m, p in files.items()}

    def run(kind, module, cmd):
        with (logs / (module + "." + kind + ".txt")).open("wb") as out:
            status = subprocess.run(cmd, cwd=root, env=env, stdout=out, stderr=subprocess.STDOUT)
        require(status.returncode == 0, f"{kind} failed for {module}; see {logs}")

    def compile_module(module):
        built = obj.joinpath(*module.split(".")).with_suffix(".olean")
        built.parent.mkdir(parents=True, exist_ok=True)
        run("elaboration", module, [str(lean), "-j1", "-DwarningAsError=true", "-o", str(built), str(files[module])])
        return digest(built)

    with ThreadPoolExecutor(config.jobs) as pool:
        ready, pending, complete = set(files), {}, {}
        while ready or pending:
            for m in sorted(ready):
                if deps[m] <= complete.keys() and len(pending) < config.jobs:
                    ready.remove(m)
                    pending[pool.submit(compile_module, m)] = m
            require(pending, "Cyclic imports")
            done, _ = wait(pending, return_when=FIRST_COMPLETED)
            for job in done:
                name = pending.pop(job)
                complete[name] = job.result()
                print(f"compiled {name}", flush=True)
        fresh = sorted(name for name in complete if name.startswith("SingleLog."))
        list(pool.map(lambda m: run("kernel", m, [str(checker), "-v", m]), fresh))
    declarations = target / "DeclarationAudit.lean"
    declarations.write_text("import SingleLog\nimport Lean\nopen Lean\nrun_cmd\n"
        + "  let mods : List String := " + json.dumps(fresh) + "\n"
        + """  let env ← getEnv
  for mod in mods do
    let some idx := env.getModuleIdx? mod.toName | throwError "Unknown extension module {mod}"
    for ci in env.header.moduleData[idx]!.constants do
      unless ci.isTheorem do continue
      let nm := ci.name
      unless !nm.isInternal && !isPrivateName nm do continue
      let axioms ← Lean.collectAxioms nm
      IO.println s!"AUDIT {mod} {nm} {String.intercalate "," (axioms.toList.map toString)}"
""", encoding="utf8")
    run("axioms", "SingleLog", [str(lean), "-j1", "-DwarningAsError=true", str(declarations)])
    theorem_axioms = {}
    for line in (logs / "SingleLog.axioms.txt").read_text(encoding="utf8").splitlines():
        if line.startswith("AUDIT "):
            parts = line.split(maxsplit=3)
            _, module, name = parts[:3]
            used = sorted(parts[3].split(",")) if len(parts) > 3 else []
            require(set(used) <= {"propext", "Classical.choice", "Quot.sound"},
                    f"Unexpected axiom in {name}: {used}")
            theorem_axioms[name] = {"module": module, "axioms": used}
    require(theorem_axioms, "Empty kernel theorem inventory")
    audit = {"compiler": version.strip(), "external_revisions": {p["name"]: p["rev"] for p in pins},
             "source_sha256": {m: digest(p) for m, p in files.items()}, "olean_sha256": complete,
             "kernel_replay": fresh, "frozen_sources": frozen, "public_theorems": theorem_axioms}
    (target / "evidence.json").write_text(json.dumps(audit, ensure_ascii=False, indent=2)+"\n", encoding="utf8")


if __name__ == "__main__":
    main()
