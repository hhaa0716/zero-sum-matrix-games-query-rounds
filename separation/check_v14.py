"""Strict structural checks for the two-volume fourteenth edition. Requires Python >= 3.10.
Structural checks detect notation, numbering and reference regressions.
The additional finite tests are examples only. Neither layer verifies a proof.
"""
from pathlib import Path
import hashlib,json,re,argparse,sys,subprocess
from collections import Counter
root=Path(__file__).resolve().parent

source=root/'source'
statements=root/'tests'/'statements'
def need(ok,label):
    if not ok: raise ValueError(label)
def read(p):return p.read_text(encoding='utf-8-sig')
def norm(x):
    x=re.sub(r'\\text\{[^{}]*\}', '@',x)
    x=re.sub(r'\\(quad|qquad|enspace|,|;|!|:| )','',x)
    return re.sub(r'\s+','',x).rstrip('.,。')
def formulas(x):
    parts=re.findall(r'\$(.*?)\$|\\\[(.*?)\\\]|\\begin\{equation\}(.*?)\\end\{equation\}', x,re.S)
    return Counter(norm(''.join(item)) for item in parts)
def displays(x):
    return [norm(''.join(a)) for a in re.findall(r'\\\[(.*?)\\\]|\\begin\{equation\}(.*?)\\end\{equation\}',x,re.S)]
def claims(x):
    return {k:formulas(body) for env,k,body in re.findall(
    r'\\begin\{(theorem|lemma|proposition|roundthm|corollary)\}(?:\[[^\]]*\])?\s*\\label\{([^}]+)\}(.*?)\\end\{\1\}',x,re.S)}

# The legacy counter is shared by the two volumes. The A/B/C round
# theorems are in a separate namespace, as in the twelfth edition.
numbered = """thm:main thm:edge lem:edge-value lem:edge-spread lem:engine
thm:screen lem:designated thm:critical lem:critical-online thm:vm thm:pilot
lem:hybrid thm:rounds thm:stairs prop:boundary thm:batch prop:general thm:vlb
lem:vlb-hull thm:centered prop:maxlower app:sample app:tail lem:slot-replay
thm:gaussian thm:grow thm:ten thm:hide-rows thm:flat thm:equalize thm:coherent
lem:hidden-test thm:explicit-cap thm:frame-promise thm:support prop:smallvalue
thm:smallsaddle""".split()
rounds = "thm:curve thm:window thm:bridge".split()
appendices = """sec:batch sec:general sec:vlb sec:apps app:curve app:endpoint
app:transfer app:shift app:masks app:profile app:witnesses app:extended app:cap
sec:equalize app:eleven app:distinguish app:support app:smallsaddle""".split()
numbers = {k:str(i) for i,k in enumerate(numbered,1)}
numbers.update({k:chr(65+i) for i,k in enumerate(rounds)})
numbers.update({k:chr(65+i) for i,k in enumerate(appendices)})
numbers.update({'sec:centered':'C.3','sec:observed':'G.4'})
entries = ('paper','companion')
languages = ('en','zh')


def uncomment(s):
    return re.sub(r'(?<!\\)%[^\n]*','',s)


def labels(s):
    return re.findall(r'\\label\{([^}]+)\}',s)


def refs(s):
    # Include the custom table-of-contents macro: an unused or missing
    # target can survive a visual spot check.
    a = re.findall(r'\\(eqref|ref\*?|pageref\*?|guideentry)\{([^}]+)\}',s)
    a += [('hyperref',k) for k in re.findall(r'\\hyperref\[([^]]+)\]',s)]
    a += [('cite',k.strip()) for group in
          re.findall(r'\\cite(?:\[[^]]*\])?\{([^}]+)\}',s)
          for k in group.split(',')]
    return Counter(a)


def volume(name, lang):
    files=[]
    def include(stem):
        stem=stem.removesuffix('.tex')
        need(stem not in files,('duplicate input',stem))
        files.append(stem)
        data=uncomment(read(source/(stem+'.tex')))
        # The layout macros are shared and contain e.g. \ref*{#1}.
        if stem=='layout':return ''
        return re.sub(r'\\input\{([^}]+)\}',lambda m:include(m[1]),data)
    content=include(f'{name}-{lang}')
    return content,files


def assembled():
    ext=re.findall(r'\\mainlabel\{([^}]+)\}\{([^}]+)\}',uncomment(read(source/'mainlinks.tex')))
    imports=dict(ext)
    need(len(imports)==len(ext) and len(ext)>0,'duplicate or missing imported labels')
    for k,v in imports.items():
        need(numbers.get(k)==v,('bad number in mainlinks.tex',k,v,numbers.get(k)))
    docs={}
    for lang in languages:
        seen=[]
        for name in entries:
            x,files=volume(name,lang)
            seen.extend(files)
            if lang=='en':
                docs[name]=x,files
            else:
                need([u.removesuffix('-zh') for u in files]==
                     [u.removesuffix('-en') for u in docs[name][1]],('input order',name))
            keys=labels(x)
            need(len(set(keys))==len(keys),('duplicate label',name,lang))
            eligible=set(keys)
            if name=='companion':
                need(r'\setcounter{theorem}{24}' in x and r'\setcounter{section}{7}' in x,
                     'companion counter reset')
                need(not eligible.intersection(imports),'import shadows local label')
                need(r'\hypertarget{main.link}' in x,'missing main-paper link target')
                eligible.update(imports)
            else:
                need(imports.keys()<=eligible,('unknown import',imports.keys()-eligible))
                need({'cor:maximum','sec:ratio-proof','sec:observed'}<=eligible,
                     'missing maximum-ratio proof or observed-action application')
            references=refs(x)
            unknown={k for typ,k in references if typ!='cite'}-eligible
            need(not unknown,('unresolved targets',name,lang,sorted(unknown)))
            bib=re.findall(r'\\bibitem(?:\[[^]]*\])?\{([^}]+)\}',x)
            need(len(set(bib))==len(bib),('duplicate bibliography key',name))
            missing={k for typ,k in references if typ=='cite'}-set(bib)
            need(not missing,('missing bibliography keys',name,lang,missing))
            expected=(numbered[:13]+rounds+numbered[13:24] if name=='paper' else numbered[24:])
            count=len(re.findall(r'\\begin\{(?:theorem|lemma|proposition|roundthm|corollary)\}',x))
            need(count==len(expected) and list(claims(x))==expected,
                 ('statement order/coverage',name,lang,list(claims(x))))
            sequence=[k for k in keys if k in appendices]
            need(sequence==(appendices[:7] if name=='paper' else appendices[7:]),
                 ('appendix order',name,lang,sequence))
        owned=[u for u in seen if u.endswith('-'+lang)]
        need(Counter(owned)==Counter(f.stem for f in source.glob('*-'+lang+'.tex')),
             ('unpaired, repeated or unused input units',lang))
    print('PASS source graph: 24 numbered claims and A/B/C in the main paper, '
          '25-37 in the companion, appendices A-R,',len(imports),'cross-volume imports.')
    return {k:set(labels(x)) for k,(x,_) in docs.items()},imports


def exports(build,require):
    labels_by_name,imports=assembled()
    paths=[build/f'{name}-{lang}.aux' for name in entries for lang in languages]
    if not require and not any(f.is_file() for f in paths):
        print('SKIP .aux numbering: rebuild all four manuscripts first, then use --require-build.')
        return
    need(all(f.is_file() for f in paths),('missing exported labels',[f.name for f in paths if not f.is_file()]))
    maps={}
    for name in entries:
        for lang in languages:
            pairs=re.findall(r'\\newlabel\{([^}]+)\}\{\{((?:[^{}]|\{[^{}]*\})*)\}',
                             read(build/f'{name}-{lang}.aux'))
            mp=dict(pairs)
            need(len(mp)==len(pairs) and set(mp)==labels_by_name[name],
                 ('source and exported labels differ',name,lang,set(mp)^labels_by_name[name]))
            for k,v in mp.items():
                if k in numbers:need(v==numbers[k],('numbering',name,lang,k,v,numbers[k]))
            if lang=='en':maps[name]=mp
            else:need(maps[name]==mp,('bilingual numbering',name))
    for k,v in imports.items():
        need(maps['paper'][k]==v and k not in maps['companion'],('import mismatch',k,v))
    print('PASS all four .aux files:',len(maps['paper']),'main and',
          len(maps['companion']),'companion labels, including all imported numbers.')

def compare():
    total=shown=commands=0
    keys=set()
    docs=sorted(source.glob('*-en.tex'))
    for en in docs:
        x=uncomment(read(en))
        y=uncomment(read(source/en.name.replace('-en.tex','-zh.tex')))
        need(x.count('$')%2==y.count('$')%2==0,('math delimiters',en.name))
        a,b=formulas(x),formulas(y)
        need(a==b,(en.name,a-b,b-a))
        total+=sum(a.values())
        need(displays(x)==displays(y),(en.name,"display order"))
        shown+=len(displays(x))
        need(claims(x)==claims(y),('statement',en.name))
        keys.update(claims(x))
        need(labels(x)==labels(y),('labels',en.name))
        need(refs(x)==refs(y),(en.name,'references',refs(x)-refs(y),refs(y)-refs(x)))
        commands+=sum(refs(x).values())
    need(len(keys)==40,'numbered statement coverage')
    print('PASS',len(docs),'paired TeX units,',total,'formula occurrences per language,',
          len(keys),'numbered statement bodies,',commands,'reference and citation targets.')
    print('PASS',shown,'ordered display equations per language.')
    print('Per-file and per-statement multisets ignore TeX spacing, text inside math and trailing punctuation.')
    print('The unnumbered ratio and online results enter the per-file comparisons only.')
    def snapshot(folder):
        return {k:hashlib.sha256(json.dumps(dict(sorted(cnt.items())),sort_keys=True).encode()).hexdigest() for f in folder.glob('*-en.tex') for k,cnt in claims(read(f)).items()}
    prev=json.loads(read(statements/'v6_statement_formulas.json'))
    curr=snapshot(source)
    v13=json.loads(read(statements/'v13_statement_formulas.json'))
    need(curr==v13,('edition 13 formulas changed',sorted(k for k in curr.keys()|v13.keys() if curr.get(k)!=v13.get(k))))
    print('PASS vs edition 13: all 40 numbered statement formula multisets retained.')
    v12=json.loads(read(statements/'v12_statement_formulas.json'))
    need(curr==v12,('edition 12 statement formulas changed',
                     sorted(k for k in curr.keys()|v12.keys() if curr.get(k)!=v12.get(k))))
    print('PASS vs edition 12: all 40 previous statement formula multisets retained.')
    need(curr==json.loads(read(statements/'v11_statement_formulas.json')),'edition 11 statements changed')
    print('PASS vs edition 11: all 40 previous statement formula multisets retained.')
    prev10=json.loads(read(statements/"v10_statement_formulas.json"))
    need(all(curr.get(k)==h for k,h in prev10.items()) and len(prev10)==33,"retained edition 10 claims")
    print("PASS vs edition 10: all 33 previous statement formula multisets retained.")
    curr={k:h for k,h in curr.items() if k in prev10}
    for k in ("thm:ten","thm:hide-rows","thm:flat","thm:equalize"):need(curr.pop(k,None) is not None,k)
    need(curr==json.loads(read(statements/"v9_statement_formulas.json")),"retained edition 9 claims")
    print("PASS vs edition 9: 29 previous statement formula multisets retained. Added four theorems.")
    prev8=json.loads(read(statements/'v8_statement_formulas.json'))
    need(curr.keys()==prev8.keys() and [k for k in curr if curr[k]!=prev8[k]]==['thm:grow'],'edition 8 changes')
    print('PASS vs edition 8: only Theorem 26 has revised formula content among 29 numbered statements.')
    need(curr.pop('thm:gaussian',None) is not None,'missing Theorem 25')
    need(curr.pop('thm:grow',None) is not None,'missing Theorem 26')
    need(curr==json.loads(read(statements/'v7_statement_formulas.json')),'edition 7 formulas')
    print('PASS vs edition 7: all 27 previous statement formula multisets retained. Added Theorems 25 and 26 on fixed and growing chains.')
    need(prev.keys()==curr.keys(), 'numbered statement set changed')
    changed=sorted(k for k in curr if curr[k]!=prev[k])
    need(changed==['thm:centered'], ('statement formulas changed',changed))
    print('PASS vs edition 6: only Theorem 20 has revised formula content among 27 numbered statements.')
    print('This check makes no claim about proofs or Lean verification of any new result.')
def tests():
    expected=json.loads(read(root/'tests'/'expected.json'))
    need(set(expected)=={f.name for f in (root/'tests').glob('check*.py')},'test inventory')
    need(not sys.flags.optimize,'use an unoptimized Python interpreter')
    for key, result in sorted(expected.items()):
        result2=subprocess.check_output([sys.executable,'-E','-B','-X','utf8',str(root/'tests'/key)],encoding='utf-8').strip()
        try: result2=json.loads(result2)
        except ValueError: pass
        need(result2==result,(key,'mismatch from stored result'))
        print('PASS',key)
    print('PASS',len(expected),'finite tests match stored results.')
if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--build-dir',type=Path,default=source/'build',help='folder with four XeLaTeX .aux files')
    ap.add_argument('--require-build',action='store_true',help='fail if .aux files are absent')
    ap.add_argument('--structure-only',action='store_true',help='skip finite tests')
    args=ap.parse_args()
    compare()
    exports(args.build_dir,args.require_build)
    if not args.structure_only:tests()
