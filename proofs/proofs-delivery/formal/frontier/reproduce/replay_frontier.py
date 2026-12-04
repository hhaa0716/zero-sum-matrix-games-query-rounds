"""Cold-build, audit and kernel-replay the frontier overlay without writing to the supplied proof tree."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parent
ALLOWED = {"Classical.choice","Quot.sound","propext"}


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def dump(p,obj):
    p.write_text(json.dumps(obj,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")


def check(x, msg):
    if not x:
        raise ValueError(msg)


def file_inventory(p):
    return {f.name:sha(f) for f in sorted(p.iterdir()) if f.is_file() and
            (f.suffix == ".lean" or f.name in {"lakefile.toml","lake-manifest.json","lean-toolchain"})}


def link_packages(origin,dst):
    if os.name == "nt":
        import _winapi
        _winapi.CreateJunction(str(origin),str(dst))
    else:
        dst.symlink_to(origin,target_is_directory=True)


def arguments():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--release",type=Path,default=ROOT.parent,help="contains project/ and reproduce/source-lock.json")
    p.add_argument("--base-source",type=Path,default=ROOT.parents[1]/"project",help="paper-01 286-module project")
    p.add_argument("--base-cache",type=Path,help="optional matching previously verified base tree with .lake/build")
    p.add_argument("--lean-bin",type=Path,required=True)
    p.add_argument("--packages",type=Path,required=True,help="locked external dependencies with build caches")
    p.add_argument("--out",type=Path,required=True,help="new output directory")
    return p.parse_args()


def main():
    a=arguments()
    release,base_source,runtime,packages,out=(p.resolve() for p in (a.release,a.base_source,a.lean_bin,a.packages,a.out))
    spec=json.loads((release/"reproduce/source-lock.json").read_bytes())
    additions=release/"project"
    check(file_inventory(additions)==spec["overlay_sources"],"overlay source fingerprint mismatch")
    check(file_inventory(base_source)==spec["base_sources"],"base source fingerprint mismatch")
    out.mkdir(parents=True,exist_ok=False)
    root,base,logs=out/"layout/frontier/project",out/"layout/project",out/"evidence"
    root.mkdir(parents=True)
    base.mkdir()
    logs.mkdir()
    env=dict(os.environ)
    for k in ("LEAN_PATH","LAKE_PACKAGES_DIR","LEAN_SRC_PATH"):
        env.pop(k,None)
    env.update(PATH=str(runtime)+os.pathsep+env["PATH"], LEAN_NUM_THREADS="2", GIT_CONFIG_NOSYSTEM="1",
               GIT_CONFIG_GLOBAL=os.devnull,GIT_CONFIG_COUNT="1",GIT_CONFIG_KEY_0="protocol.allow",
               GIT_CONFIG_VALUE_0="never",GIT_TERMINAL_PROMPT="0")
    exe=".exe" if os.name=="nt" else ""
    lean,lake=runtime/("lean"+exe),runtime/("lake"+exe)
    version=subprocess.check_output([lean,"--version"],env=env,text=True).strip()
    check("4.33.1" in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version,"Lean toolchain mismatch")
    for pkg,rev in spec["external_revisions"].items():
        observed=subprocess.check_output(["git","-C",str(packages/pkg),"rev-parse","HEAD"],env=env,text=True).strip()
        check(observed==rev,"external revision mismatch: "+pkg)
    for original,target,registry in ((additions,root,spec["overlay_sources"]),(base_source,base,spec["base_sources"])):
        for name in registry:
            shutil.copy2(original/name,target/name)
        (target/".lake").mkdir()
        link_packages(packages,target/".lake/packages")
    reused={}
    if a.base_cache:
        cache=a.base_cache.resolve()
        check(file_inventory(cache)==spec["base_sources"],"base-cache sources do not match")
        inputs=cache/".lake/build/lib/lean"
        reused={p.stem:sha(p) for p in sorted(inputs.glob("*.olean"))}
        required={Path(n).stem for n in spec["base_sources"] if n.endswith(".lean")}
        check(set(reused)==required,"incomplete or unexpected local base-cache modules")
        # Binary fingerprints are only compared when reusing the published builder's platform.
        if version==spec["producer_lean"]:
            check(reused==spec["producer_base_oleans"],"base object fingerprint mismatch")
        shutil.copytree(cache/".lake/build",base/".lake/build")
    initial=not (root/".lake/build").exists()
    check(initial,"overlay object cache must be empty")
    modules=sorted(p.stem for p in root.glob("*.lean"))
    expected=sorted([spec["audit_driver"],*spec["math_modules"]])
    config=tomllib.loads((root/"lakefile.toml").read_text(encoding="utf-8"))
    check(modules==expected==sorted(config["lean_lib"][0]["roots"]),"unexpected local module root list")
    check("-DwarningAsError=true" in config["moreLeanArgs"],"missing strict warnings")
    dump(logs/"cold-start.json",{"initial_overlay_oleans":0,"source_sha256":file_inventory(root),"base_reused_sha256":reused,
         "lean":version,"external_commits":spec["external_revisions"],"started_utc":datetime.now(timezone.utc).isoformat()})
    def run(cmd,log):
        with (logs/log).open("wb") as stream:
            c=subprocess.run(cmd,cwd=root,env=env,stdout=stream,stderr=subprocess.STDOUT).returncode
        check(c==0,f"command returned {c}: {logs/log}")
    run([lake,"--no-cache","build"],"build.log")
    check(all((root/".lake/build/lib/lean"/(m+".olean")).is_file() for m in modules),"incomplete overlay build")
    strict=[lake,"--no-cache","env","lean","-DwarningAsError=true"]
    run([*strict,spec["audit_driver"]+".lean"],"endpoint-axioms.txt")
    mathematical=spec["math_modules"]
    inventory=root/"InspectOverlayInventory.lean"
    inventory.write_text("import "+spec["audit_driver"]+"\nimport Lean\nopen Lean\nrun_cmd\n"+
        "  let mods : List String := "+json.dumps(mathematical)+"\n"+
        "  let env ← getEnv\n  for (nm, ci) in env.constants.toList do\n"+
        "    unless ci.isTheorem do continue\n    let some idx := env.getModuleIdxFor? nm | continue\n"+
        "    let mod := env.header.moduleNames[idx]!.toString\n    unless mods.contains mod do continue\n"+
        '    unless !nm.isInternal && !isPrivateName nm do continue\n    IO.println s!"DECL {mod} {nm}"\n',encoding="utf-8")
    run([*strict,inventory.name],"public-theorem-inventory.txt")
    entries=sorted((line.split()[1],line.split()[2]) for line in
        (logs/"public-theorem-inventory.txt").read_text(encoding="utf-8").splitlines() if line.startswith("DECL "))
    check(len(entries)>0 and len(dict((t,m) for m,t in entries))==len(entries),"failed public theorem enumeration")
    printer=root/"InspectOverlayAxioms.lean"
    printer.write_text("import "+spec["audit_driver"]+"\n"+"".join("#print axioms "+t+"\n" for _,t in entries),encoding="utf-8")
    run([*strict,printer.name],"all-axioms.txt")
    def parse_log(name,expected):
        lines=[]
        for row in (logs/name).read_text(encoding="utf-8").splitlines():
            if row.startswith((" ","\t")) and lines:
                lines[-1]+=" "+row.strip()
            else:
                lines.append(row)
        ax={}
        for line in lines:
            match=re.fullmatch(r"'(.+)' depends on axioms:\s*\[([^\]]*)\]",line)
            if match:
                ax[match[1]]=[s.strip() for s in match[2].split(",") if s.strip()]
            else:
                match=re.fullmatch(r"'(.+)' does not depend on any axioms",line)
                check(match is not None,"unexpected axiom output: "+line)
                ax[match[1]]=[]
        check(set(ax)==set(expected) and len(ax)==len(expected),"theorem set mismatch in "+name)
        check(all(set(a)<=ALLOWED for a in ax.values()),"unapproved axiom in "+name)
        return ax
    allax=parse_log("all-axioms.txt",[t for _,t in entries])
    endpoint_ax=parse_log("endpoint-axioms.txt",spec["model_endpoints"])
    check(all(allax[k]==v for k,v in endpoint_ax.items()),"endpoint not a public theorem of overlay")
    # Keep the grouping fixed so raw logs can be inspected against the alphabetical inventory.
    groups=[mathematical[i::2] for i in range(min(2,len(mathematical)))]
    def replay(index_group):
        i,group=index_group
        driver=root/f"ReplayFrontier{i}.lean"
        driver.write_text("import LeanChecker\nopen Lean\n#eval do\n  let ms : List String := "+json.dumps(group)+
          '\n  for m in ms do\n    replayFromImports m.toName\n    IO.println s!"checked {m}"\n',encoding="utf-8")
        log=f"kernel-replay-{i}.log"
        run([*strict,driver.name],log)
        check((logs/log).read_text(encoding="utf-8").splitlines()==["checked "+m for m in group],"incomplete kernel replay")
        return group
    with ThreadPoolExecutor(max_workers=len(groups)) as pool:
        replayed=sorted(m for group in pool.map(replay,enumerate(groups)) for m in group)
    check(replayed==sorted(mathematical),"module replay mismatch")
    result={"overall_exit":0,"default_build_exit":0,"kernel_replay_exit":0,
       "initial_overlay_oleans":0,"frozen_build_exit_0":True,"lean":version,"project_olean_count":len(modules),
       "warnings_as_errors":True,"source_sha256":file_inventory(additions),
       "base_source_registry_hash":hashlib.sha256(json.dumps(spec["base_sources"],sort_keys=True).encode()).hexdigest(),
       "reused_base_modules":len(reused),"external_revisions":spec["external_revisions"],
       "model_endpoints":endpoint_ax,"public_theorem_count":len(allax),
       "verbatim_predecessor_modules":spec.get("previously_published_sources",{}),
       "public_theorems_in_verbatim_modules":sum(m in spec.get("previously_published_sources",{}) for m,_ in entries),
       "kernel_replayed":replayed,"finished_utc":datetime.now(timezone.utc).isoformat(),
       "evidence_sha256":{p.name:sha(p) for p in sorted(logs.iterdir()) if p.is_file()}}
    dump(logs/"verification.json",result)
    print(f"{len(modules)} overlay Lean files built; {len(allax)} public theorems audited; {len(replayed)} modules replayed.")
    print(logs/"verification.json")


if __name__=="__main__":
    main()
