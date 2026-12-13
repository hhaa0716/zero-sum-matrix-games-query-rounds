"""Recheck RatioBand on top of the v13 baseline and the Lean addendum.
Windows, Python 3.10+, Lean 4.33.1. Paths are supplied explicitly.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def read(p):
    return json.loads(p.read_text(encoding="utf-8-sig"))


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


parser = argparse.ArgumentParser()
for key in ["bin", "packages", "objects", "base-build", "prior-build", "add-build", "work"]:
    parser.add_argument("--" + key, type=lambda s: Path(s).resolve(), required=True)
x = parser.parse_args()
src = Path(__file__).resolve().parent
work = x.work
work.mkdir(parents=True, exist_ok=False)
lean = x.bin / "lean.exe"
concrete = x.prior_build.with_name(x.prior_build.name + "-concrete")
pins = read(x.add_build/"evidence"/"result.json")
need(pins["status"] == "PASS" and len(pins["compiled"]) == 29 and
     pins["compiled"] == pins["replayed"], "expected 29 rechecked Lean addendum modules")
libs = [work, x.add_build, concrete, x.prior_build, x.base_build, x.objects]
for name in pins["packages"]:
    libs.append(x.packages/name/".lake/build/lib/lean")
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)), LEAN_NUM_THREADS="1",
           PATH=str(x.bin)+os.pathsep+os.environ.get("PATH", ""))
version = subprocess.check_output([str(lean), "--version"], env=env, text=True).strip()
need(version == pins["lean"], "Lean version")
objects = {}
for name in pins["compiled"]:
    objs = read(x.add_build/"evidence"/(name+".json"))
    objects[name] = digest(x.add_build/(name+".olean"))
    need(objects[name] == objs["object"], name+" object")
for name, expect in pins["v13_objects"].items():
    d = concrete if name == "Concrete" else x.prior_build
    need(digest(d/(name+".olean")) == expect, name+" v13 object")


def run(m, build):
    f = m+".lean"
    shutil.copyfile(src/f, work/f)
    command = [str(lean), "-j1", "-DwarningAsError=true"]
    if build:
        command.extend(["-o", m+".olean"])
    result = subprocess.run(command+[f], cwd=work, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (work/(m+".log")).write_bytes(result.stdout)
    out = result.stdout.decode("utf8", errors="replace")
    print(out)
    need(result.returncode == 0, f+" failed")
    return out


raw = run("RatioBand", True)
checks = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", raw)
need(set(n for n, _ in checks) ==
     {"Review.Manuscript.Printed.band_min", "Review.Manuscript.Printed.ratio_band"}, "entry points")
for name, axioms in checks:
    need(set(axioms.split(", ")) == {"propext","Classical.choice","Quot.sound"}, name+" axioms")
need(run("ReplayBand", False).strip() == "replayed RatioBand", "replay")
record = dict(status="PASS", lean=version, axioms=dict(checks), replayed=["RatioBand"],
              sha256={p.name: digest(p) for p in sorted(work.iterdir()) if p.is_file()},
              dependency_record=digest(x.add_build/"evidence"/"result.json"))
(work/"band.json").write_text(json.dumps(record, indent=2)+"\n", encoding="utf8")
print("PASS RatioBand rebuild, two axiom checks and kernel replay")

