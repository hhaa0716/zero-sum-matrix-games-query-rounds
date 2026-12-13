# Manuscript 14 · Reproduce the papers

[Main paper](https://github.com/hhaa0716/zero-sum-matrix-games-query-rounds/releases/download/v2.0/paper-en.pdf) · [中文主文](https://github.com/hhaa0716/zero-sum-matrix-games-query-rounds/releases/download/v2.0/paper-zh.pdf) · [Release assets](https://github.com/hhaa0716/zero-sum-matrix-games-query-rounds/releases/tag/v2.0)

Run the commands from this directory, or from the root of the extracted `paper-checks.zip`. The root-level PDFs in the repository are the preprint files. A local build writes to `source/build/`.

## Read or typeset

The [main paper](source/paper-en.tex) proves the separation and the uniform strategy bound. The [companion](source/companion-en.tex) studies value estimation near the critical accuracy. Each has a Chinese edition. Use Python 3.10 or newer and a full TeX Live with XeLaTeX, Fandol, TeX Gyre and newtxmath.

```sh
python -X utf8 -B source/build.py
xelatex -no-shell-escape -interaction=nonstopmode -file-line-error -halt-on-error -output-directory=source/build guide.tex
```

The first command runs three passes for each of the four manuscripts, checks the final log and compares labels between languages. The second produces the one-page Chinese overview. PDF metadata and page breaks can depend on the TeX installation.

## Run the checks

```sh
python -X utf8 -B check_v14.py
python -X utf8 -B check_v14.py --require-build --structure-only
```

The first command compares formula occurrences and displayed equations between the two languages, checks the 40 numbered statements against earlier editions and runs 80 finite tests. The second also requires the auxiliary files from a local build and skips the finite tests. Use an unoptimized Python interpreter. The public script omits the separate checks of unpublished research notes. Comparisons of TeX expressions cannot establish equivalence of the surrounding prose.

The Lean sources and verification records are distributed separately in [proof-bundle.zip](https://github.com/hhaa0716/zero-sum-matrix-games-query-rounds/releases/download/v2.0/proof-bundle.zip). Start with the [Lean guide](https://github.com/hhaa0716/zero-sum-matrix-games-query-rounds/blob/v2.0/separation/proofs/README.md) and Section 11 of the main paper. Computational checks are finite examples. They do not prove the asymptotic results.

## 中文说明

在本目录或 `paper-checks.zip` 解压后的根目录运行上述命令。第一组重排中英文主文、配套稿和一页导读，第二组核对双语结构并运行有限测试。发布包只收录与论文相关的检查，未收录研究札记。形式化材料请另见 [Lean 复核指南](https://github.com/hhaa0716/zero-sum-matrix-games-query-rounds/blob/v2.0/separation/proofs/README.md) 和[中英文页码对照](https://github.com/hhaa0716/zero-sum-matrix-games-query-rounds/blob/v2.0/separation/proofs/index.zh-CN.md)。
