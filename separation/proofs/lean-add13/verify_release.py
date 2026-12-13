"""Read-only comparisons with the dated manuscript and its previous review files."""
from pathlib import Path
from hashlib import sha256
import json,sys,re
def need(ok,what):
    if not ok: raise RuntimeError(what)
def sha(p):
    with p.open('rb') as f:
        h=sha256()
        for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
    return h.hexdigest()
def load(p):return json.loads(p.read_text(encoding="utf-8"))
def check(d):
    p=Path(__file__).resolve().parent
    v=next(d.glob('03 *'))
    supplements=next(d.glob('04 *'))/'notes'
    locked=next(v.glob("04 *SHA256.txt"))
    main=locked.read_text(encoding='utf-8-sig').splitlines()
    for r in main:
        sig,file=r.split('  ',1)
        need(sha(d/file)==sig,file)
    folder=supplements/'replay-v6'
    index=folder/'Supplements.json'
    sp=load(index)
    need(len(sp)==18,'semantic supplements')
    for m,r in sp.items():
        need(sha(supplements/'semantic-lean'/(m+'.lean'))==r['source_sha256'],m+' source')
        need(sha(folder/(m+'.log'))==r['log_sha256'],m+' log')
        need(all(set(ax) <= {'Classical.choice','Quot.sound','propext'} for ax in r['axioms'].values()),m+' axioms')
    need('Review.Scan.OpenRule.lemma7_public' in sp['PaperExternalPublic']['axioms'],'7')
    need('Review.lemma22_uniform' in sp['PaperSample']['axioms'],'22')
    checked=(p/'evidence/Claims.log').read_text(encoding='utf-8')
    idx=load(p/'index.json')
    need(len(idx)==27 and len({r['number'] for r in idx})==27,'index')
    for r in idx:
        for nm in r['lean']: need("'"+nm+"' depends on axioms:" in checked,nm)
    for lang in ['zh','en']:
        src=''.join(t.read_text(encoding='utf8') for t in (v/'source').glob('*-'+lang+'.tex'))
        for r in idx:
            need(('\\label{'+r['tex_label']+'}') in src,r['tex_label'])
    return dict(v13_files=len(main),v13_manifest_sha256=sha(locked),
        semantic_sources_and_logs=len(sp),semantic_manifest_sha256=sha(index),
        prior_semantic_checks=sum(len(r['axioms']) for r in sp.values()),
        labelled_claims=len(idx),indexed_entries=sum(len(r['lean']) for r in idx),
        scope="Frozen delivery files, prior semantic sources and logs, printed names and TeX labels. This is not a comparison of mathematical meaning.")
if __name__=='__main__':
    p=Path(__file__).resolve().parent
    out=check(Path(sys.argv[1]) if len(sys.argv)>1 else p.parent)
    if (p/'evidence/binding.json').exists():need(load(p/'evidence/binding.json')==out,'release binding')
    print(json.dumps(out,ensure_ascii=False,indent=2))
