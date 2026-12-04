"""Recompile selected J.2 modules from source and invoke the release kernel checker.

Use from the pinned project after `lake exe cache get`:
  lake env python replay_j2.py --out audit-j2 RankCheck.Capped RankCheck.J2Proxy
Each successful module immediately writes an independent JSON receipt.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
RELEASE = "4.33.1"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def capture(command, cwd, env):
    run = subprocess.run(command, cwd=cwd, env=env, capture_output=True, text=True,
                         encoding="utf8", errors="replace")
    output = run.stdout + run.stderr
    if run.returncode:
        raise RuntimeError(f"{command}: {output}")
    return output


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("modules", nargs="+")
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    lean, checker = shutil.which("lean"), shutil.which("leanchecker")
    if not (lean and checker):
        raise ValueError("Run inside lake env with the pinned toolchain on PATH")
    version = capture([lean, "--version"], ROOT, os.environ).strip()
    if f"version {RELEASE}," not in version:
        raise ValueError(version)
    deps = []
    for item in os.environ["LEAN_PATH"].split(os.pathsep):
        full = (ROOT / item).resolve()
        if full != (ROOT / ".lake/build/lib/lean").resolve() and full.is_dir():
            deps.append(str(full))

    def replay(module):
        if not re.fullmatch(r"RankCheck\.(Capped|J2\w+)", module):
            raise ValueError(module)
        suffix = module.split(".")[1]
        file = Path("RankCheck") / (suffix + ".lean")
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            (work / "RankCheck").mkdir()
            source = work / file
            shutil.copyfile(ROOT / file, source)
            compiled = source.with_suffix(".olean")
            env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), *deps]),
                       LEAN_NUM_THREADS="1")
            imported = re.findall(r"^import (RankCheck\.\w+)$", source.read_text("utf8"), re.M)
            prerequisites = {}
            for dep in imported:
                depfile = Path(*dep.split(".")).with_suffix(".lean")
                receipt = json.loads((out / (depfile.stem + ".json")).read_bytes())
                shutil.copyfile(ROOT / depfile, work / depfile)
                if digest(work / depfile) != receipt["source_sha256"]:
                    raise ValueError("Dependency changed since independent check: "+dep)
                dep_obj = (work / depfile).with_suffix(".olean")
                capture([lean, "-DwarningAsError=true", "-o", dep_obj, depfile], work, env)
                if digest(dep_obj) != receipt["object_sha256"]:
                    raise ValueError("Rebuilt dependency object differs: "+dep)
                prerequisites[dep] = receipt["source_sha256"]
            log = capture([lean, "-DwarningAsError=true", "-o", compiled, file], work, env)
            replay_log = capture([checker, "--verbose", module], work, env)
            if "replaying " + module not in replay_log.splitlines():
                raise ValueError(replay_log)
            declarations = re.findall(r"^theorem\s+(\w+)", source.read_text("utf8"), re.M)
            audit = work / "Audit.lean"
            audit.write_text("import " + module + "\n" + "".join(
                f"#print axioms {module}.{name}\n" for name in declarations), encoding="utf8")
            axlog = capture([lean, "-DwarningAsError=true", audit], work, env)
            axioms = {}
            for name in declarations:
                full = f"{module}.{name}"
                match = re.search("'" + re.escape(full) + "' depends on axioms: \\[([^]]*)\\]", axlog)
                if match:
                    items = [a.strip() for a in match.group(1).split(",") if a.strip()]
                elif f"'{full}' does not depend on any axioms" in axlog:
                    items = []
                else:
                    raise ValueError(axlog)
                if not set(items) <= {"propext", "Classical.choice", "Quot.sound"}:
                    raise ValueError((full, items))
                axioms[name] = items
            if digest(source) != digest(ROOT / file):
                raise ValueError("Source changed during replay: "+str(file))
            receipt = dict(module=module, source=file.as_posix(), source_sha256=digest(source),
                           object_sha256=digest(compiled), toolchain=version,
                           manifest_sha256=digest(ROOT / "lake-manifest.json"),
                           public_theorems=axioms, strict_compile=log, kernel=replay_log,
                           checked_prerequisites=prerequisites)
            (out / f"{suffix}.json").write_text(json.dumps(receipt, indent=2, ensure_ascii=False)+"\n",
                                                encoding="utf8")
            print(module, receipt["source_sha256"], "kernel + axioms passed", flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(replay, args.modules))


if __name__ == "__main__":
    main()
