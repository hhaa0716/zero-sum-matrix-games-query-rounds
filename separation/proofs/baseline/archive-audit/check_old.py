"""Verify the distributed v1.1 proof bundle against strictly built cache roots, then audit A/B."""
from pathlib import Path
from hashlib import sha256
import argparse,sys,os,subprocess,shutil,json,re,time
def req(test,reason):
    if not test:raise RuntimeError(reason)
def h(p):return sha256(p.read_bytes()).hexdigest()
def read(p):return json.loads(p.read_bytes())
def dump(p,d):p.write_text(json.dumps(d,ensure_ascii=False,indent=2)+'\n',encoding='utf8')
def checked(cmd,env=None):return subprocess.check_output(cmd,text=True,encoding='utf8',env=env).strip()
def logcmd(cmd, out, log, env):
    print('START',log.name,flush=True)
    start=time.monotonic()
    with log.open('wb') as stream:
        result=subprocess.run(cmd,cwd=out,env=env,stdout=stream,stderr=subprocess.STDOUT)
    req(result.returncode==0,log.read_text(encoding='utf8',errors='replace')[-1500:])
    print('PASS',log.name,round(time.monotonic()-start,1),'s',flush=True)
def get_env(args,objs,pins):
    lean=args.bin/'lean.exe'
    env=dict(os.environ,LEAN_NUM_THREADS="1")
    for k in ('LEAN_SRC_PATH','LEAN_SYSROOT','LAKE_PACKAGES_DIR','LEAN_PATH'):env.pop(k,None)
    libs=[objs]
    env['PATH']=str(args.bin)+os.pathsep+env.get('PATH','')
    for pkg,sha in pins.items():
        base=args.packages/pkg
        req(checked(['git','-C',base,'rev-parse','HEAD'],env)==sha,pkg)
        req(not checked(['git','-C',base,'diff','--name-only','HEAD','--'],env),'tracked edits '+pkg)
        lib=base/'.lake/build/lib/lean'
        if lib.is_dir():libs.append(lib)
    env['LEAN_PATH']=os.pathsep.join(str(x) for x in libs)
    return lean,env
def arguments():
    p=argparse.ArgumentParser()
    for k in ['proof','historical','single','tight','packages','bin','out']:
        p.add_argument('--'+k,type=lambda s:Path(s).resolve(),required=True)
    p.add_argument('--mode',choices=['stage','audit','joint','entry','frontier','broad','all'],default='all')
    return p.parse_args()
targets={
 'FrontAllPrecision':['Paper01.FrontAllPrecision.optimal_bounds'],
 'FrontBitAllPrecision':['Paper01.FrontBitRates.optimal_window'],
 'FrontPointwise':['Paper01.FrontPointwise.every_dimension'],
 'FrontBitDeadlineCost':['Paper01.FrontBitDeadlineCost.every_dimension'],
 'WholeWindow':['BinaryReduction.WholeWindow.five_batch_window'],
 'WindowLimitAll':['BinaryReduction.WholeWindow.optimal_coefficient_two'],
 'SingleLog.ScannerMain':['Paper01.SingleLog.ScannerMain.classical_budget','Paper01.SingleLog.ScannerMain.window'],
 'SingleLog.ZeroBranchPublic':['Paper01.SingleLog.ZeroBranchPublic.classical_budget','Paper01.SingleLog.ZeroBranchPublic.window'],
 'TightWholeWindow':['BinaryReduction.TightWholeWindow.five_batch_window','BinaryReduction.TightWholeWindow.optimal_coefficient_two'],
 'FirstReadNormalForm':['Paper01.FirstReadNormalForm.normalize','Paper01.FirstReadNormalForm.expected_count_and_success','Paper01.FirstReadNormalForm.firstRead_to_original']}
def objpath(m):return Path(*m.split('.')).with_suffix('.olean')
def main():
    args=arguments()
    root=args.proof
    out=args.out
    objs=out/'objects'
    objs.mkdir(parents=True,exist_ok=True)
    manifest=read(root/'SHA256SUMS.json')['files']
    for n,v in manifest.items(): req(h(root/n)==v,n)
    ev=root/'formal-audit/evidence'
    inv=read(ev/'inventory.json')
    frozen=read(ev/'rebuild.json')
    tight=read(root/'evidence/tight-window/audit.json')
    single=read(root/'evidence/singlelog-all/evidence.json')
    pins=inv['external_commits']
    req(pins==tight['external_commits']==single['external_revisions'],'pin mismatch')
    lean,env=get_env(args,objs,pins)
    version=checked([lean,'--version'],env)
    req(version==inv['toolchain']==frozen['toolchain']==single['compiler']==tight['compiler'],'compiler')
    req(inv['strict_warnings'] and tight['strict_warnings'] and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version,'compiler options')
    req(h(ev/'inventory.json')==h(args.historical/'inventory.json')==frozen['inventory_sha256'],'inventory mismatch')
    req(len(manifest)==2709 and len(pins)==9,'distribution')
    local={}
    counters={}
    def add(name,path,sourcefile,source_hash,object_hash,label):
        req(h(sourcefile)==source_hash,'unbound source '+name)
        req(h(path)==object_hash,'unverified object '+name)
        counters[label]=counters.get(label,0)+1
        record={'source':sourcefile.relative_to(root).as_posix(),'source_sha256':source_hash,'olean_sha256':object_hash,'origin':label}
        if name in local:
            req(source_hash==local[name]['source_sha256'],'repeated source '+name)
            if object_hash!=local[name]['olean_sha256']:
                local[name].setdefault('secondary_hashes',[]).append(object_hash)
            return
        staged=objs/objpath(name)
        staged.parent.mkdir(parents=True,exist_ok=True)
        if not staged.exists():shutil.copyfile(path,staged)
        req(h(staged)==object_hash,'staged '+name)
        local[name]=record
    for m,s in inv['source_modules'].items():
        for loc in s['origins']:req(h(root/'formal'/loc)==s['source_sha256'],loc)
        obj=args.historical/'objects'/objpath(m)
        req(read(args.historical/'strict-receipts'/(m+'.json'))['olean_sha256']==frozen['modules'][m]['olean_sha256'],m)
        add(m,obj,root/'formal'/s['origins'][0],s['source_sha256'],frozen['modules'][m]['olean_sha256'],'historical')
    print('PASS frozen manifest and historical receipts',len(local),flush=True)
    for m,v in single['source_sha256'].items():
        path=root/'extensions/SingleLog'/objpath(m).with_suffix('.lean')
        add(m,args.single/objpath(m),path,v,single['olean_sha256'][m],'singlelog')
    for m,s in tight['modules'].items():
        path=root/'extensions/TightWindowLean'/objpath(m).with_suffix('.lean')
        if not path.is_file():path=root/local[m]['source']
        add(m,args.tight/objpath(m),path,s['source_sha256'],s['olean_sha256'],'tight-window')
    first=read(out/'first-read/verification.json')
    req(first['kernel_replay'] and first['toolchain']==version,'first read')
    add('FirstReadNormalForm',out/'first-read/FirstReadNormalForm.olean',root/'formal-audit/FirstReadNormalForm.lean',first['source_sha256'],first['object_sha256'],'first-read')
    extra={m for m in local if m not in inv['source_modules']}
    req(set(objs.rglob('*.olean'))=={objs/objpath(m) for m in local},'extra object')
    req(not list(objs.rglob('*.olean.*')),'unexpected additional parts')
    sys.path.insert(0,str(root))
    from verify_extensions import source_header
    paths={}
    def visit(m):
        if m in paths:return
        imps,_=source_header((root/local[m]['source']).read_text(encoding='utf-8-sig'))
        paths[m]=[i for i in imps if i in local]
        for i in paths[m]:visit(i)
    for m in targets:visit(m)
    print('PASS source-bound objects',counters,'unique',len(local),'A/B closure',len(paths),flush=True)
    report={'toolchain':version,'external_pins':pins,'manifest_files':len(manifest),'manifest_sha256':h(root/'SHA256SUMS.json'),'selected':targets,'import_closure':paths,'groups':counters,'objects':local}
    dump(out/'binding.json',report)
    (out/'modules.txt').write_text('\n'.join(sorted(paths))+'\n',encoding='utf8')
    (out/'lean_path.txt').write_text(env['LEAN_PATH'],encoding='utf8')
    allowed={'propext','Classical.choice','Quot.sound'}
    if args.mode in {'audit','all'}:
        ns=[n for group in targets.values() for n in group]
        audit=out/'TargetAxioms.lean'
        audit.write_text(''.join('import '+m+'\n' for m in targets)+'\n'+''.join('#check '+n+'\n#print axioms '+n+'\n' for n in ns),encoding='utf8')
        logcmd([lean,'-j1','-DwarningAsError=true',audit.name],out,out/'TargetAxioms.log',env)
        raw=(out/'TargetAxioms.log').read_text(encoding='utf8')
        axs={n:sorted(a.split(', ')) for n,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",raw)}
        req(set(axs)==set(ns) and all(set(a)<=allowed for a in axs.values()),'axiom audit')
        dump(out/'axioms.json',axs)
    if args.mode in {'joint','all'}:
        driver=Path(__file__).with_name('ReplayClosure.lean')
        shutil.copyfile(driver,out/driver.name)
        logcmd([lean,'-j1','-DwarningAsError=true','--run',driver.name,'modules.txt'],out,out/'ReplayClosure.log',env)
        text=(out/'ReplayClosure.log').read_text(encoding='utf8')
        req('PASS replay '+str(len(paths))+' modules' in text,'replay')
    if args.mode in {'entry','all'}:
        src=out/'PublicReplay.lean'
        src.write_text('import LeanChecker\nopen Lean\n#eval do\n'+''.join(f'  replayFromImports {chr(96)}{m}\n  IO.println "replayed {m}"\n' for m in targets),encoding='utf8')
        logcmd([lean,'-j1','-DwarningAsError=true',src.name],out,out/'PublicReplay.log',env)
        req((out/'PublicReplay.log').read_text(encoding='utf8').splitlines()==['replayed '+m for m in targets],'public kernel')
    if args.mode in {'frontier','broad','all'}:
        names=sorted(local) if args.mode in {'broad','all'} else sorted(paths)
        stem='Broad' if args.mode in {'broad','all'} else 'Focused'
        body=(root/'formal-audit/FrontierAxioms.lean.in').read_text(encoding='utf8')
        audit=out/(stem+'Frontier.lean')
        audit.write_text('import Lean.Util.CollectAxioms\n'+''.join('import '+m+'\n' for m in names)+body.replace('__MODULES__','#['+','.join(chr(96)+m for m in names)+']'),encoding='utf8')
        log=out/(stem+'Frontier.log')
        logcmd([lean,'-j1','-DwarningAsError=true',audit.name],out,log,env)
        req(log.read_text(encoding='utf8').startswith(f'raw frontier OK: {len(names)} modules,'),'axioms frontier')
        if args.mode in {'broad','all'}:
            driver=Path(__file__).with_name('ReplayClosure.lean')
            shutil.copyfile(driver,out/driver.name)
            (out/'broad-modules.txt').write_text('\n'.join(names)+'\n',encoding='utf8')
            logcmd([lean,'-j1','-DwarningAsError=true','--run',driver.name,'broad-modules.txt'],out,out/'BroadReplay.log',env)
            req('PASS replay '+str(len(names))+' modules' in (out/'BroadReplay.log').read_text(encoding='utf8'),'broad kernel')
if __name__=='__main__':main()
