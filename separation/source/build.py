"""Rebuild the two papers in both languages in a fresh local build directory (Python >=3.10, XeLaTeX)."""
import re
import shutil
import subprocess
from pathlib import Path
root = Path(__file__).resolve().parent
dest = root / 'build'
dest.mkdir(exist_ok=True)
if not shutil.which('xelatex'):
    raise SystemExit("XeLaTeX is required. Use a full TeX Live installation.")
maps = []
for name in ('paper-en','paper-zh','companion-en','companion-zh'):
    for run in range(3):
        cmd = ['xelatex','-no-shell-escape','-interaction=nonstopmode',
               '-halt-on-error','-file-line-error','-output-directory=build',name+'.tex']
        process = subprocess.run(cmd,cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        result = process.stdout.decode('utf-8',errors='replace')
        if process.returncode:
            raise SystemExit(result[-2500:])
    issues = [line for line in result.splitlines() if re.search(
        r'Warning:|Overfull |Missing character:|undefined references|^!',line)]
    if issues:
        raise SystemExit('\n'.join(issues))
    aux = (dest / (name+'.aux')).read_text(encoding='utf-8')
    labels = re.findall(r'\\newlabel\{([^}]+)\}\{\{((?:[^{}]|\{[^{}]*\})*)\}',aux)
    assert len(labels)>30 and len(dict(labels))==len(labels)
    maps.append(dict(labels))
    print('OK',name,len(labels),'labels', (dest / (name+'.pdf')).stat().st_size,'bytes')
if maps[0] != maps[1] or maps[2] != maps[3]:
    raise SystemExit('Bilingual label or numbering mismatch.')
print('MATCH bilingual labels and numbering')
