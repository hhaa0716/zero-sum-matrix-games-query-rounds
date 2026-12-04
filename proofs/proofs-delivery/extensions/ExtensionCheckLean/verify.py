"""Rebuild and replay the mathematical modules and the original-model bridges.

Use the pinned Lean distribution and prebuilt mathlib cache. The separate
historical Lean rebuild supplies the objects imported by the bridges.
All per-extension local objects are written into a new directory.
"""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time


ROOT = Path(__file__).resolve().parent
COMMIT = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
FLAGS = ["-j1", "-DwarningAsError=true"]


def axiom_audit(names, out, lean, env, headroom):
    driver = out / "AuditLocalDeclarations.lean"
    body = r'''
open Lean
run_cmd do
  let env ← getEnv
  let mods : List String := MODULE_LIST
  for mod in mods do
    let some idx := env.getModuleIdx? mod.toName | throwError "unknown module {mod}"
    for n in env.header.moduleData[idx.toNat]!.constNames do
      let some ci := env.find? n | throwError "unknown declaration {n}"
      if ci.isAxiom then throwError "local axiom {n}"
      unless ci.isTheorem do continue
      let axioms ← Lean.collectAxioms n
      let labels := axioms.toList.map toString
      for label in labels do
        unless ["Classical.choice", "propext", "Quot.sound"].contains label do
          throwError "{n} depends on {label}"
      IO.println s!"{mod}\t{n}\t{String.intercalate "," labels}"
'''
    driver.write_text("import Lean\n" + "".join("import " + m + "\n" for m in names) +
                      body.replace("MODULE_LIST", json.dumps(names)), encoding="utf-8")
    log = out / "theorem-axioms.tsv"
    checked([lean, *FLAGS, driver], log, out, env, headroom)
    return {"path": log.name, "sha256": sha(log),
            "theorems": len(log.read_text(encoding="utf-8").splitlines())}


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def free_gib():
    if os.name != "nt":
        return float("inf")
    class Status(ctypes.Structure):
        _fields_ = [("length", ctypes.c_uint32), ("load", ctypes.c_uint32),
                    *[(n, ctypes.c_uint64) for n in
                      ("total", "available", "commit", "free_commit", "virtual", "free_virtual", "extended")]]
    status = Status()
    status.length = ctypes.sizeof(status)
    if not ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(status)):
        raise OSError("Unable to read Windows memory status")
    return min(status.available, status.free_commit) / 2**30


def checked(command, log, cwd, env, headroom):
    for attempt in range(3):
        while free_gib() < headroom:
            time.sleep(5)
        with log.open("wb") as stream:
            result = subprocess.run(command, env=env, cwd=cwd, stdout=stream, stderr=subprocess.STDOUT)
        if result.returncode == 0:
            return
        error = log.read_text(encoding="utf-8", errors="replace")
        if attempt == 2 or not any(marker in error for marker in ("failed to read file", "out of memory")):
            raise RuntimeError(f"Verification failed. See {log}")
        log.rename(log.with_name(log.stem + f".retry{attempt+1}-{time.time_ns()}.log"))
        time.sleep(5)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bin", required=True, type=Path)
    p.add_argument("--packages", required=True, type=Path)
    p.add_argument("--historical-objects", required=True, type=Path)
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--module", action="append", help="Select a local module and its prerequisites.")
    p.add_argument("--resume", action="store_true", help="Validate and reuse completed module receipts.")
    p.add_argument("--min-free-gib", type=float, default=4, help="Windows memory headroom.")
    a = p.parse_args()
    out = a.out.resolve()
    out.mkdir(parents=True, exist_ok=a.resume)
    objects = out / "objects"
    objects.mkdir(exist_ok=a.resume)
    bins = a.bin.resolve()
    ext = ".exe" if os.name == "nt" else ""
    lean = bins / f"lean{ext}"
    history = a.historical_objects.resolve()
    for required in ("AdaptiveTranscript", "GapEndSymmetry"):
        if not (history / (required + ".olean")).is_file():
            raise ValueError(f"Missing historical object {required}")
    manifest = json.loads((ROOT / "lake-manifest.json").read_bytes())
    libs = [objects, history]
    pins = {}
    for pkg in manifest["packages"]:
        directory = a.packages.resolve() / pkg["name"]
        rev = subprocess.check_output(["git", "-C", directory, "rev-parse", "HEAD"], text=True).strip()
        if rev != pkg["rev"]:
            raise ValueError(f"Incorrect checkout {directory}")
        subprocess.run(["git", "-C", directory, "diff", "--quiet", "HEAD", "--"], check=True)
        lib = directory / ".lake/build/lib/lean"
        if lib.is_dir():
            libs.append(lib)
        pins[pkg["name"]] = rev
    env = dict(os.environ)
    env.update(LEAN_PATH=os.pathsep.join(map(str, libs)), LEAN_NUM_THREADS="1",
               PATH=str(bins) + os.pathsep + env.get("PATH", ""))
    version = subprocess.check_output([lean, "--version"], env=env, text=True).strip()
    if COMMIT not in version or "version 4.33.1," not in version:
        raise ValueError(f"Incorrect compiler {version}")
    sources = {"ExtensionCheck." + f.stem: f for f in (ROOT / "ExtensionCheck").glob("*.lean")}
    sources.update({f.stem: f for f in (ROOT / "bridges").glob("*.lean")})
    sources["ExtensionCheck"] = ROOT / "ExtensionCheck.lean"
    local_imports = {}
    historical_imports = {}
    for name, src in sources.items():
        imports = re.findall(r"^import ([\w.]+)", src.read_text(encoding="utf-8-sig"), re.M)
        local_imports[name] = set(imports).intersection(sources)
        historical_imports[name] = {m for m in imports if m not in sources and
                                    (history / (m.replace(".", "/") + ".olean")).is_file()}
    pending = set()
    def select(name):
        if name not in sources:
            raise ValueError(f"Unknown local module {name}")
        if name not in pending:
            pending.add(name)
            for dep in local_imports[name]:
                select(dep)
    for name in a.module or list(sources):
        select(name)
    expected = {m: sha(sources[m]) for m in pending}
    (out / "run-plan.json").write_text(json.dumps(expected, indent=2, sort_keys=True), encoding="utf-8")
    direct_history = set().union(*(historical_imports[m] for m in pending))
    records = {}
    while pending:
        ready = []
        for mod in sorted(pending):
            if not pending.intersection(local_imports[mod]):
                ready.append(mod)
        if not ready:
            raise ValueError(f"Cyclic import among {pending}")
        for mod in ready:
            src = sources[mod]
            obj = objects / (mod.replace(".", "/") + ".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            receipt = out / (mod + ".receipt.json")
            inputs = dict(toolchain=version, pins=pins, source_sha256=expected[mod],
                          local_objects={m: records[m]["object_sha256"] for m in sorted(local_imports[mod])},
                          historical_objects={m: sha(history / (m.replace(".", "/") + ".olean"))
                                              for m in sorted(historical_imports[mod])})
            kernel_log = out / (mod + ".kernel.log")
            if a.resume and receipt.is_file() and obj.is_file() and kernel_log.is_file():
                previous = json.loads(receipt.read_bytes())
                if (previous["inputs"] == inputs and previous["record"]["object_sha256"] == sha(obj)
                        and previous["kernel_log_sha256"] == sha(kernel_log)):
                    records[mod] = previous["record"]
                    pending.remove(mod)
                    continue
            checked([lean, *FLAGS, "-R", src.parent if src.parent.name == "bridges" else ROOT,
                     "-o", obj, src], out / (mod + ".compile.log"), out, env, a.min_free_gib)
            kernel_driver = out / "ReplayOne.lean"
            kernel_driver.write_text(
                "import LeanChecker\nopen Lean\n#eval do\n"
                + f"  replayFromImports `{mod}\n"
                + f'  IO.println "replayed {mod}"\n', encoding="utf-8")
            checked([lean, *FLAGS, kernel_driver], kernel_log, out, env, a.min_free_gib)
            if kernel_log.read_text(encoding="utf-8").splitlines() != [f"replayed {mod}"]:
                raise ValueError(f"Unexpected kernel output in {kernel_log}")
            if sha(src) != expected[mod]:
                raise ValueError(f"Source changed during rebuild: {mod}")
            records[mod] = {"source": src.relative_to(ROOT).as_posix(),
                            "source_sha256": sha(src), "object_sha256": sha(obj)}
            receipt.write_text(json.dumps({"inputs": inputs, "record": records[mod],
                                           "kernel_log_sha256": sha(kernel_log)}, indent=2), encoding="utf-8")
            print(f"Rebuilt and replayed {mod}", flush=True)
            pending.remove(mod)
    for m, fingerprint in expected.items():
        if sha(sources[m]) != fingerprint:
            raise ValueError(f"Source changed after replay: {m}")
    audit = axiom_audit(sorted(records), out, lean, env, a.min_free_gib)
    report = dict(toolchain=version, external_commits=pins, modules=records, transitive_axioms=audit,
                  historical_dependencies={m: sha(history / (m.replace(".", "/") + ".olean"))
                                           for m in sorted(direct_history)})
    (out / "strict-replay.json").write_text(json.dumps(report, ensure_ascii=False, indent=2),
                                            encoding="utf-8")


if __name__ == "__main__":
    main()



