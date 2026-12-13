# Manuscript 14 · Sources and reproducibility

[English home](../README.md) · [中文首页](../README.zh-CN.md) · [Section map / 章节目录](source/README.md) · [All v2.0 downloads](https://github.com/hhaa0716/zero-sum-matrix-games-query-rounds/releases/tag/v2.0)

| Read | English | 中文 |
|:---|:---|:---|
| Separation and uniform query bound | [Main paper](paper-en.pdf) | [主文](paper-zh.pdf) · [导读](overview-zh.pdf) |
| Value estimation at critical accuracy | [Companion](companion-en.pdf) | [配套稿](companion-zh.pdf) |

## Choose a download · 按需下载

| Goal | Download | Guide |
|:---|:---|:---|
| Typeset the papers or run 80 finite checks | [paper-checks.zip](https://github.com/hhaa0716/zero-sum-matrix-games-query-rounds/releases/download/v2.0/paper-checks.zip) | Commands below · 下方命令 |
| Inspect Lean statements and saved records | [proof-bundle.zip](https://github.com/hhaa0716/zero-sum-matrix-games-query-rounds/releases/download/v2.0/proof-bundle.zip) | [Theorem index](proofs/index.md) · [命题索引](proofs/index.zh-CN.md) |
| Rebuild the additional Lean proofs on Windows | Proof bundle plus [826 objects](https://github.com/hhaa0716/zero-sum-matrix-games-query-rounds/releases/download/v2.0/windows-4.33.1-objects.zip) and [526 objects](https://github.com/hhaa0716/zero-sum-matrix-games-query-rounds/releases/download/v2.0/baseline526-lean4.33.1-win.zip) | [Lean setup and commands](proofs/README.md) |
| Verify release files | [SHA256SUMS.txt](https://github.com/hhaa0716/zero-sum-matrix-games-query-rounds/releases/download/v2.0/SHA256SUMS.txt) | Compare the digest for each downloaded file |

Read the PDFs directly above. Both object archives are optional for reading the proofs and checking saved records. The repository's top-level `proofs/` directory belongs to v1.1. Use [this edition's proof directory](proofs/) for v2.0.

## Run the checks · 运行测试

Use Python 3.10 or newer without optimization. Run these commands **inside `separation/`**, or in the root of the extracted `paper-checks.zip`. No Lean or TeX installation is needed for the first two commands.

```sh
# Compare the bilingual manuscripts and the 40 numbered statements
python -X utf8 -B check_v14.py --structure-only

# Repeat the structural checks and run all 80 finite tests
python -X utf8 -B check_v14.py
```

The second command should end with `PASS 80 finite tests match stored results.` The tests compare finite examples with [saved results](tests/expected.json). The [statement snapshots](tests/statements/) preserve digests of earlier statement formulas for regression checks. The v2.0 ZIP stores these snapshots at its root and includes the matching script. Formula comparisons do not check the meaning of the surrounding prose.

## Build the PDFs · 编译论文

Use a full TeX Live installation with XeLaTeX, Fandol, TeX Gyre and newtxmath. From the same directory, run

```sh
python -X utf8 -B source/build.py
python -X utf8 -B check_v14.py --require-build --structure-only
xelatex -no-shell-escape -interaction=nonstopmode -file-line-error -halt-on-error -output-directory=source/build guide.tex
```

The first command builds the main paper and companion in both languages with three passes each. The second compares labels against the local build. The last command typesets the [one-page Chinese overview](guide.tex). Generated PDFs go to `source/build/`, separate from the published files. Fonts and software versions can affect page breaks and metadata.

## 中文复核说明

- **读论文**可直接打开页首 PDF。按章节找源码请看[中英文目录](source/README.md)。
- **检查双语结构或运行有限测试**只需 Python 3.10 以上版本。在本目录或 `paper-checks.zip` 解压目录中运行第一组命令。仓库把历史公式快照收在 `tests/statements/`，原始下载包的快照仍与脚本同级。请使用各自配套的脚本。
- **编译论文**需完整 TeX Live。第二组命令依次生成四份论文、核对本地编译标签、生成一页导读。输出在 `source/build/`。
- **核查 Lean**先读[命题对照](proofs/index.zh-CN.md)和[复核步骤](proofs/README.md)。查看声明或核对已有记录时，只需证明包。重建时才需另外下载两份 Windows 对象包。形式化边界见主文第 11 节。
