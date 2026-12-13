"""Check the concrete corollary after rebuild.py.
Python 3.10+, Windows x64, Lean 4.33.1. No download, no modification of v6.
"""
import argparse,hashlib,json,os,re,shutil,subprocess
from pathlib import Path
def need(ok,msg):
    if not ok: raise RuntimeError(msg)
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p): return json.loads(p.read_text(encoding="utf8"))
def put(p,obj): p.write_text(json.dumps(obj,ensure_ascii=False,indent=2)+"\n",encoding="utf8")
ap=argparse.ArgumentParser()
for k in ["bin","baseline","base-build","objects","packages","work"]:
    ap.add_argument("--"+k,type=lambda a:Path(a).resolve(),required=True)
ap.add_argument("--jobs",type=int,default=2)
ap.add_argument("--resume",action="store_true")
x=ap.parse_args()
root=Path(__file__).resolve().parent
w=x.work
need((w/'evidence/result.json').is_file(),'Run rebuild.py first')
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
for folder in (x.objects,x.base_build):
    actual={'.'.join(p.relative_to(folder).with_suffix('').parts) for p in folder.rglob('*.olean')}
    need(actual<=base.keys() and not list(folder.rglob("*.olean.*")),str(folder)+" unexpected objects")
    for m in actual:
        need(sha((folder/Path(*m.split("."))).with_suffix(".olean"))==base[m],m+" object shadow")
print("Verified hashes of",len(base),"baseline objects and verified package revisions",flush=True)
files={p.stem:p for p in (root/"src").glob("*.lean")}
need(not set(files)&base.keys(),"name collision")
need(set(w.rglob("*.olean"))<={w/(m+".olean") for m in files},"unexpected objects in work directory")
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[w,x.base_build,x.objects]+libs)),LEAN_NUM_THREADS="1",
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
visit("RatioFinal")
need(set(order)==set(files) and len(order)==52,"expected 52 modules in RatioFinal closure")
def run(p,dst,o=None):
    cmd=[str(exe),"-j1","-DwarningAsError=true"]
    if o:cmd+=["-o",str(o)]
    cp=subprocess.run(cmd+[p.relative_to(w).as_posix()],env=env,cwd=w,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    dst.write_bytes(cp.stdout)
    raw=cp.stdout.decode("utf8",errors="replace")
    need(cp.returncode==0,p.name+"\n"+raw[-2000:])
    return raw

for m in order:
    rec=read(log/(m+".json"))
    need(rec['source']==sha(files[m]) and rec['object']==sha(w/(m+".olean")),m)
addon=w.parent/(w.name+"-concrete")
addon.mkdir(exist_ok=True)
need(set(addon.iterdir())<={addon/"Concrete.olean"},"unexpected concrete build files")
env["LEAN_PATH"]=str(addon)+os.pathsep+env["LEAN_PATH"]
p=w/"Concrete.lean"
shutil.copyfile(root/p.name,p)
raw=run(p,log/"Concrete.log",(addon/"Concrete.olean"))
need("'Review.Manuscript.theorem20' depends on axioms: [propext, Classical.choice, Quot.sound]" in raw,raw[:900])
r=log/"ReplayConcrete.lean"
r.write_text('import LeanChecker\nopen Lean\n#eval do\n  replayFromImports '+chr(96)+'Concrete\n  IO.println "replayed Concrete"\n',encoding="utf8")
need("replayed Concrete" in run(r,log/"ReplayConcrete.log"),"kernel replay")
put(log/"Concrete.json",dict(source=sha(p),output=sha(log/"Concrete.log"),object=sha((addon/"Concrete.olean")),status="PASS"))
print(raw)
print("PASS additional concrete specialization and kernel replay")

