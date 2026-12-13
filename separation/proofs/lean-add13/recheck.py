"""Rebuild the G.2 and G.4 addendum against locked v6 and v13 objects, then replay it.
Python 3.10+, Windows x64, Lean 4.33.1. No download, no modification of v6.
"""
import argparse,concurrent.futures as cf,hashlib,json,os,re,shutil,subprocess
from pathlib import Path
def need(ok,msg):
    if not ok: raise RuntimeError(msg)
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p): return json.loads(p.read_text(encoding="utf8"))
def put(p,obj): p.write_text(json.dumps(obj,ensure_ascii=False,indent=2)+"\n",encoding="utf8")
ap=argparse.ArgumentParser()
for k in ["bin","baseline","base-build","objects","packages","work","prior","prior-build"]:
    ap.add_argument("--"+k,type=lambda a:Path(a).resolve(),required=True)
ap.add_argument("--jobs",type=int,default=2)
ap.add_argument("--resume",action="store_true")
x=ap.parse_args()
root=Path(__file__).resolve().parent
w=x.work
need(x.resume or not w.exists(),"Choose a fresh work directory or use --resume")
w.mkdir(parents=True,exist_ok=True)
log=w/"evidence";log.mkdir(exist_ok=True)
refs=read(x.baseline/"archive-audit/evidence/binding.json")
exe=x.bin/"lean.exe"
need(sha(exe)==read(x.baseline/"archive-audit/summary.json")["environment"]["lean_executable_sha256"],"wrong Lean executable")
libs=[]
for pkg,pin in refs['external_pins'].items():
    folder=x.packages/pkg
    need(subprocess.check_output(['git','-C',str(folder),'rev-parse','HEAD'],text=True).strip()==pin,pkg+" commit")
    need(not subprocess.check_output(['git','-C',str(folder),'status','--porcelain','-uno']),pkg+" modified")
    libs.append(folder/'.lake/build/lib/lean')
base={}
for m,rec in refs["objects"].items():
    p=(x.objects/Path(*m.split("."))).with_suffix(".olean")
    need(sha(p)==rec["olean_sha256"],m+" archived object")
    base[m]=sha(p)
for p in (x.baseline/"src").glob("*.lean"):
    m=p.stem; q=x.base_build/(m+".olean")
    rec=read(x.baseline/("evidence/"+m+".json"))
    need(sha(p)==rec["source_sha256"] and sha(q)==rec["object_sha256"],m+" v6 baseline")
    base[m]=sha(q)
prior_extra=x.prior_build.parent/(x.prior_build.name+'-concrete')
prior_map={p.stem:p for p in (x.prior/"src").glob("*.lean")}
prior_map['Concrete']=x.prior/"Concrete.lean"
need(len(base)==1352 and len(prior_map)==53,"unexpected baseline")
for m,p in prior_map.items():
    rec=read(x.prior/"evidence"/(m+".json"))
    obj=(prior_extra if m=='Concrete' else x.prior_build)/(m+".olean")
    need(m not in base and sha(p)==rec['source'] and sha(obj)==rec['object'],m+" v13 baseline")
    base[m]=sha(obj)
for folder in (x.objects,x.base_build,x.prior_build,prior_extra):
    actual={'.'.join(p.relative_to(folder).with_suffix('').parts) for p in folder.rglob('*.olean')}
    need(actual<=base.keys() and not list(folder.rglob("*.olean.*")),str(folder)+" unexpected objects")
    for m in actual:
        need(sha((folder/Path(*m.split("."))).with_suffix(".olean"))==base[m],m+" object shadow")
print("Verified hashes of",len(base),"baseline objects and verified package revisions",flush=True)
files={p.stem:p for p in (root/"src").glob("*.lean")}
need(not set(files)&base.keys(),"name collision")
need(set(w.rglob("*.olean"))<={w/(m+".olean") for m in files},"unexpected objects in work directory")
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[w,prior_extra,x.prior_build,x.base_build,x.objects]+libs)),LEAN_NUM_THREADS="1",
    PATH=str(x.bin)+os.pathsep+os.environ.get("PATH",""))
deps={}
for m,p in files.items():
    s=p.read_text(encoding="utf8")
    need(not re.search(r"\b(sorry|admit|sorryAx|native_decide|axiom)\b",s),m+" proof escape")
    mods=re.findall(r"^import\s+([\w.]+)",s,re.M)
    need(all(k in files or k in base or k.startswith("Mathlib.") for k in mods),m+" import")
    deps[m]=sorted(set(mods)&files.keys())
order=[]
def visit(m):
    if m in order:return
    for k in deps[m]:visit(k)
    order.append(m)
visit("G2Threshold")
visit("G4Explore")
visit("G4Window")
visit("G4Dirac")
visit("G4Real")
visit("G4Result")
visit("Printed20")
visit("Rational8")
need(set(order)==set(files) and len(order)==29,"unexpected modules outside dependency closure")
def run(p,dst,o=None):
    cmd=[str(exe),"-j1","-DwarningAsError=true"]
    if o:cmd+=["-o",o.name]
    cp=subprocess.run(cmd+[p.relative_to(w).as_posix()],env=env,cwd=w,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    dst.write_bytes(cp.stdout)
    raw=cp.stdout.decode("utf8",errors="replace")
    need(cp.returncode==0,p.name+"\n"+raw[-2000:])
    return raw
records={}
def compile_module(m):
    p=w/files[m].name;o=p.with_suffix(".olean")
    rec=log/(m+".json");out=log/(m+".log")
    data=dict(source=sha(files[m]),imports={k:records[k]["object"] for k in deps[m]})
    if x.resume and rec.exists() and o.exists() and out.exists() and read(rec)==dict(data,object=sha(o),output=sha(out)):
        return read(rec)
    shutil.copyfile(files[m],p)
    run(p,out,o)
    data.update(object=sha(o),output=sha(out))
    put(rec,data)
    return data
with cf.ThreadPoolExecutor(max_workers=x.jobs) as pool:
    active={}
    while len(records)<len(order):
        for m in order:
            if m not in records and m not in active.values() and set(deps[m])<=records.keys():
                active[pool.submit(compile_module,m)]=m
        need(active,"cycle")
        ready,_=cf.wait(active,return_when=cf.FIRST_COMPLETED)
        for future in ready:
            m=active.pop(future)
            records[m]=future.result()
            print(len(records),"built",m,flush=True)
audit=log/"Claims.lean"; audit.write_bytes((root/"Claims.lean").read_bytes())
raw=run(audit,log/"Claims.log")
need("PASS printed proof dependency test" in raw,"dependency check missing")
checks=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",raw)
need(len(checks)==76 and len(checks)==audit.read_text(encoding="utf8").count("#print axioms"),"missing check")
for claim,ax in checks: need(set(ax.split(", ")) <= {"propext","Classical.choice","Quot.sound"},claim+" "+ax)
component_checks={}
for m in order:
    lines=(log/(m+".log")).read_text(encoding="utf8")
    xs=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",lines)
    need(len(xs)==files[m].read_text(encoding="utf8").count("#print axioms"),"incomplete component checks: "+m)
    for claim,ax in xs:need(set(ax.split(", ")) <= {"propext","Classical.choice","Quot.sound"},m+" "+claim+" "+ax)
    component_checks[m]=dict(xs)
def replay(group):
    p=log/("Replay"+group[0]+".lean")
    p.write_text("import LeanChecker\nopen Lean\n#eval do\n"+''.join(
        "  replayFromImports "+chr(96)+m+'\n  IO.println "replayed '+m+'"\n' for m in group),encoding="utf8")
    raw=run(p,p.with_suffix(".log"))
    need(re.findall(r"^replayed (\w+)\s*$",raw,re.M)==group,"incomplete replay")
    print("replayed",len(group),group[0],group[-1],flush=True)
    return group
with cf.ThreadPoolExecutor(max_workers=min(2,x.jobs)) as pool:
    groups=list(pool.map(replay,[order[i:i+8] for i in range(0,len(order),8)]))
need(sum(groups,[])==order,"missing replay")
put(log/"result.json",dict(status="PASS",lean=refs["toolchain"],packages=refs["external_pins"],
     base_objects=len(base),v13_objects={m:base[m] for m in prior_map},base_binding=sha(x.baseline/"archive-audit/evidence/binding.json"),
     claims_sha256=sha(audit),checker_sha256=sha(Path(__file__)),compiled=order,replayed=sum(groups,[]),axioms=dict(checks),component_checks=component_checks,dependencies=deps))
print("PASS",len(order),"rebuilds and kernel replays,",len(checks),"entry point axiom checks.")

