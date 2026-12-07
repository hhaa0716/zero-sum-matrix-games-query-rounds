# Optimal Query Rounds for Zero-Sum Matrix Games

This directory contains the English edition of paper 01. The opening gives the full fixed-accuracy tradeoff between queries and adaptive rounds. It explains the transition at budget exponent $a=s$, then gives the round count at the classical query budget and the binary value-estimation lower bound that fixes its leading constant. The final main section identifies the rank ranges with matching bounds at logarithmic accuracy. Appendices A through L contain the proofs and supplementary results. Section and theorem identifiers are shared with the Chinese edition.

## Build

Use Python 3 and a TeX distribution with XeLaTeX, Latin Modern fonts, and the packages loaded in `paper.tex`. Run the following command in this directory.

```console
python build.py
```

The script runs XeLaTeX until the cross-references stabilize, checks the final log for unresolved references and missing glyphs, and writes `build/paper.pdf` and `build/paper.log`. Use `python build.py --output-dir PATH` to choose another output directory.

## Read the proofs

- Appendix A proves the fixed-accuracy budget curve and compares the two near-linear upper bounds with the binary lower bound.
- Appendix F studies accuracy that varies with the dimension. Appendices H and I give the strict-budget estimates, including the separation between two and three nonzero entries per encoded column in I.14.
- Appendix J treats rank and hidden approximate rank. Appendix K gives the rectangular bounds.
- Appendix D states the scope of machine verification and explains what the finite checks establish. The source distribution includes the corresponding proof projects and reproduction materials.
