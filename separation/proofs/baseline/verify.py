"""Rebuild the added modules and replay every one using LeanChecker. Python 3.12."""
import argparse, concurrent.futures, hashlib, json, os, re, shutil, subprocess, zipfile
from pathlib import Path
base=Path(__file__).resolve().parent
def require(ok,what):
    if not ok: raise RuntimeError(str(what))
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def dump(p,d): p.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
def main():
    ap=argparse.ArgumentParser()
    for x in ['bin','packages','objects','work']:
        ap.add_argument('--'+x, type=lambda s:Path(s).resolve(),required=True)
    ap.add_argument('--jobs',type=int,default=2)
    ap.add_argument('--resume',action='store_true',help='Reuse only verified identical build records in the same work directory')
    ap.add_argument('--build-only',action='store_true',help='Stop after the source rebuild and per-declaration audit')
    x=ap.parse_args()
    w=x.work
    require(not w.exists() or x.resume,'choose a new work directory')
    w.mkdir(parents=True,exist_ok=True)
    log=w/'evidence'
    log.mkdir(exist_ok=True)
    exe=x.bin/'lean.exe'
    old=base/'archive-audit'
    summary=json.loads((old/'summary.json').read_text(encoding='utf8'))
    refs=json.loads((old/'evidence/binding.json').read_text(encoding='utf8'))
    bundle=base/summary['input_file']
    require(sha(bundle)==summary['input_sha256'],'archive')
    require(sha(exe)==summary['environment']['lean_executable_sha256'],'toolchain')
    obj={k:x.objects/Path(*k.split('.')).with_suffix('.olean') for k in refs['objects']}
    require(set(obj.values())==set(x.objects.rglob('*.olean')),'object set differs')
    require(not list(x.objects.rglob('*.olean.*')),'unexpected extra parts')
    with zipfile.ZipFile(bundle) as z:
        for m,p in obj.items():
            ref=refs['objects'][m]
            require(sha(p)==ref['olean_sha256'],m)
            b=z.read('proofs-delivery/'+ref['source'])
            require(hashlib.sha256(b).hexdigest()==ref['source_sha256'],ref['source'])
    libs=[]
    for pkg,pin in refs['external_pins'].items():
        folder=x.packages/pkg
        require(subprocess.check_output(['git','-C',str(folder),'rev-parse','HEAD'],text=True).strip()==pin,pkg)
        require(not subprocess.check_output(['git','-C',str(folder),'status','--porcelain','-uno']),pkg+' modified')
        libs.append(folder/'.lake/build/lib/lean')
    source={p.stem:p for p in (base/'src').glob('*.lean')}
    require(set(source).isdisjoint(obj),'name collision')
    require(set(w.rglob('*.olean'))<={w/(m+'.olean') for m in source},'unexpected object in work directory')
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[w,x.objects]+libs)),LEAN_NUM_THREADS='1',
             PATH=str(x.bin)+os.pathsep+os.environ.get('PATH',''))
    allow={'propext','Classical.choice','Quot.sound'}
    def run(file,out,compile=False):
        cmd=[str(exe),'-j1','-DwarningAsError=true']
        if compile: cmd+=['-o',file.stem+'.olean']
        cmd+=[str(file.relative_to(w))]
        cp=subprocess.run(cmd,cwd=w,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        out.write_bytes(cp.stdout)
        raw=cp.stdout.decode('utf8')
        require(cp.returncode==0,raw[:1800])
        return raw
    deps={}
    for m,p in source.items():
        s=p.read_text(encoding='utf8')
        require(not re.search(r'\b(sorry|admit|sorryAx|native_decide|axiom)\b',s),m)
        mods=re.findall(r'^import\s+([\w.]+)',s,re.M)
        require(all(k in obj or k in source or k.startswith('Mathlib.') for k in mods),m+' imports')
        deps[m]=sorted(set(mods)&source.keys())
    done={}
    def ancestors(m):
        seen=set()
        def visit(k):
            if k in seen:return
            seen.add(k)
            for j in deps[k]:visit(j)
        for k in deps[m]:visit(k)
        return seen
    changed=set()
    def build(m):
        p=source[m]
        o=w/(m+'.olean')
        audit=log/(m+'.json')
        txt=log/(m+'.log')
        key={'source_sha256':sha(p),'imports':{k:done[k]['object_sha256'] for k in deps[m]}}
        if (x.resume and audit.exists() and o.exists() and txt.exists()
            and all(k not in changed and (w/(k+'.olean')).stat().st_mtime_ns<=o.stat().st_mtime_ns
                    for k in ancestors(m))):
            saved=json.loads(audit.read_text(encoding='utf8'))
            if all(saved[k]==v for k,v in key.items()) and saved['object_sha256']==sha(o) and saved['log_sha256']==sha(txt):
                return m,saved
        print('compiling',m,flush=True)
        changed.add(m)
        shutil.copyfile(p,w/p.name)
        raw=run(w/p.name,txt,True)
        results={n:sorted(ax.split(', ')) for n,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",raw)}
        for n in re.findall(r"^'([^'\r\n]+)' does not depend on any axioms\s*$",raw,re.M):
            require(n not in results,'duplicate audit '+n)
            results[n]=[]
        require(len(results)==p.read_text(encoding='utf8').count('#print axioms')>0,m+' audit count')
        for name,ax in results.items():require(set(ax)<=allow,name)
        record=dict(**key,object_sha256=sha(o),log_sha256=sha(txt),axioms=results)
        dump(audit,record)
        print('passed',m,flush=True)
        return m,record
    with concurrent.futures.ThreadPoolExecutor(max_workers=x.jobs) as pool:
        running={}
        while len(done)<len(source):
            for m in source:
                if m not in done and m not in running and set(deps[m])<=done.keys():
                    running[m]=pool.submit(build,m)
            require(running,'dependency cycle')
            finished,_=concurrent.futures.wait(list(running.values()),return_when=concurrent.futures.FIRST_COMPLETED)
            for task in finished:
                m,record=task.result()
                done[m]=record
                del running[m]
    if x.build_only:
        print('SOURCE BUILD ONLY',len(done),flush=True)
        return
    order=sorted(done)
    def input_key(m):
        seen=set()
        def track(k):
            if k in seen:return
            seen.add(k)
            for j in deps[k]:track(j)
        track(m)
        return hashlib.sha256(json.dumps({k:done[k] for k in sorted(seen)},sort_keys=True).encode()).hexdigest()
    keys={m:input_key(m) for m in order}
    def driver(group):
        return 'import LeanChecker\nopen Lean\n#eval do\n'+''.join(
            '  replayFromImports '+chr(96)+m+'\n  IO.println "replayed '+m+'"\n' for m in group)
    def checked(group,raw):
        require(re.findall(r'^replayed (\w+)\s*$',raw,re.M)==group,'incomplete replay')
    def replay_group(group):
        name='Kernel'+hashlib.sha256(('\n'.join(keys[m] for m in group)).encode()).hexdigest()[:16]
        file,txt=log/(name+'.lean'),log/(name+'.log')
        file.write_text(driver(group),encoding='utf8')
        raw=run(file,txt)
        checked(group,raw)
        dump(log/(name+'.record'),dict(group=group,keys={m:keys[m] for m in group},log=sha(txt)))
        print('replayed',len(group),group[0],group[-1],flush=True)
        return group
    covered=set()
    if x.resume:
        for rec in sorted(log.glob('Kernel*.record')):
            data=json.loads(rec.read_text(encoding='utf8'))
            group=data['group']
            file,txt=rec.with_suffix('.lean'),rec.with_suffix('.log')
            if (not set(group)<=set(keys) or data['keys']!={m:keys[m] for m in group}
                or not file.exists() or not txt.exists() or sha(txt)!=data['log']
                or file.read_text(encoding='utf8')!=driver(group)):
                continue
            checked(group,txt.read_text(encoding='utf8'))
            covered.update(group)
    todo=sorted(set(order)-covered)
    with concurrent.futures.ThreadPoolExecutor(max_workers=min(x.jobs,2)) as pool:
        for group in pool.map(replay_group,[todo[i:i+10] for i in range(0,len(todo),10)]):
            covered.update(group)
    require(sorted(covered)==order,'incomplete union of replay groups')
    count=sum(len(k['axioms']) for k in done.values())
    report=dict(lean=refs['toolchain'],bundle_sha256=sha(bundle),old_objects=len(obj),
        external_pins=refs['external_pins'],rebuilt_modules=order,axiom_checks=count,replayed=order,
        status='PASS',scope='Only the declarations in src and their stated hypotheses. See README-zh.md.')
    dump(log/'result.json',report)
    print('PASS',len(order),'modules',count,'axiom checks')
if __name__=='__main__': main()

