"""Offline consistency check for the released artifact. Does not invoke Lean."""
import hashlib,json,re
from pathlib import Path
root=Path(__file__).resolve().parent
def need(ok,label):
    if not ok:raise ValueError(label)
def read(p):return p.read_text(encoding="utf-8-sig")
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def js(p):return json.loads(read(p))
def check():
    files=read(root/'SHA256SUMS.txt').splitlines()
    for r in files:
        digest,name=r.split('  ',1)
        path=root/name
        need(path.resolve().is_relative_to(root) and sha(path)==digest,name)
    ev=root/'evidence'
    res=js(ev/'result.json')
    need(res['status']=='PASS' and res['base_objects']==1405,'status')
    need(res['checker_sha256']==sha(root/'recheck.py'),'checker')
    seq=res['compiled']
    need(res['replayed']==seq and len(set(seq))==len(seq)==29,'coverage')
    need({p.stem for p in (root/'src').glob('*.lean')}==set(seq),'module list')
    objs={}
    for m in seq:
        rec=js(ev/(m+'.json'))
        need(rec['source']==sha(root/'src'/(m+'.lean')),m+' source')
        need(rec['output']==sha(ev/(m+'.log')),m+' log')
        need(rec['imports']=={d:objs[d] for d in res['dependencies'][m]},m+' imports')
        objs[m]=rec['object']
    replay=[]
    for p in ev.glob('Replay*.log'):
        names=re.findall(r'^replayed (\w+)\s*$',read(p),re.M)
        need(names==re.findall(r'replayFromImports '+chr(96)+r'(\w+)',read(p.with_suffix('.lean'))),p.name)
        replay.extend(names)
    need(sorted(replay)==sorted(seq),'replay logs')
    need(sha(root/'Claims.lean')==res['claims_sha256']==sha(ev/'Claims.lean'),'claims source')
    text=read(ev/'Claims.log')
    axs=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text)
    need('PASS printed proof dependency test' in text,'dependency check')
    need(len(axs)==len(dict(axs))==76 and dict(axs)==res['axioms'],'joint checks')
    need(all(set(q.split(', '))=={'propext','Classical.choice','Quot.sound'} for _,q in axs),'axioms')
    rows=js(root/'index.json')
    need(len(rows)==27 and all(c in dict(axs) for r in rows for c in r['lean']),'entry index')
    print('PASS',len(files),'file hashes, 29 build records, 29 replay entries, 76 joint checks, 27 indexed items.')
if __name__=='__main__':check()
