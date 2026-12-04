"""Build the 01 manuscript with XeLaTeX until its internal references stabilize."""
import argparse
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


def build(source, output, xelatex):
    with tempfile.TemporaryDirectory(prefix="xelatex-", dir=output) as tmp:
        scratch = Path(tmp)
        previous = None
        for attempt in range(1, 5):
            command = [xelatex, "-no-shell-escape", "-interaction=nonstopmode",
                       "-halt-on-error", "-file-line-error",
                       f"-output-directory={scratch}", "paper.tex"]
            run = subprocess.run(command, cwd=source, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT)
            log_path = scratch / "paper.log"
            log = (log_path.read_bytes() if log_path.exists() else run.stdout)
            if run.returncode:
                (output / ("paper.log")).write_bytes(log)
                raise SystemExit(f"{source.name}: XeLaTeX failed; see {output / 'paper.log'}")
            references = tuple((p.name, p.read_bytes()) for p in sorted(scratch.iterdir())
                               if p.suffix in {".aux", ".toc", ".out"})
            if attempt >= 2 and references == previous:
                break
            previous = references
        else:
            raise SystemExit(f"{source.name}: references did not stabilize after four passes")
        (output / ("paper.log")).write_bytes(log)
        if re.search(rb"Missing character:|There were undefined (?:references|citations)|"
                     rb"(?:Reference|Citation) [^\n]+ undefined|multiply defined", log):
            raise SystemExit(f"{source.name}: check references or fonts in {output / 'paper.log'}")
        target = output / ("paper.pdf")
        shutil.copyfile(scratch / "paper.pdf", target)
        print(f"{source.name}: {attempt} passes -> {target.name}", flush=True)



def main():
    source = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, default=source / "build",
                        help="Directory for paper.pdf and the final XeLaTeX log.")
    output = parser.parse_args().output_dir.resolve()
    xelatex = shutil.which("xelatex")
    if not xelatex:
        parser.error("Install XeLaTeX with the packages used by paper.tex, then add xelatex to PATH.")
    output.mkdir(parents=True, exist_ok=True)
    build(source, output, xelatex)


if __name__ == "__main__":
    main()
