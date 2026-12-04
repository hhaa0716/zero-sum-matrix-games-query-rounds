# 单对数查询上界 · Single-logarithmic query bounds

定理 B 同时交付估值和两份策略。给定一个正维数和精度，先固定私有随机带的分布、逐批查询规则以及读取记录的解码器，随后对每张收益在 [0,1] 内的有理方阵运行。同一份输出的估值误差至多为 s/2，满鞍点间隙至多为 s。两种费用口径对应不同协议。

Theorem B returns a value estimate and a pair of strategies on the same run. The private-tape law, batched entry-query rule and transcript decoder are fixed before the unknown rational payoff matrix is supplied. The entries are in [0,1]. The estimate must have absolute error at most s/2 and the strategies full saddle gap at most s.

| 协议 / Protocol | 公开入口 / Public entry | 精度与费用 / Accuracy and payment |
| --- | --- | --- |
| 有界错误 / Bounded error | [ScannerMain](SingleLog/ScannerMain.lean) | 每张输入的联合成功率 ≥ 2/3，每条随机带遵守预算。Both guarantees hold with probability ≥ 2/3 on each input, under a pathwise payment cap. |
| 零错误 / Zero error | [ZeroBranchPublic](SingleLog/ZeroBranchPublic.lean) | 每条随机带联合达标，在每张固定输入上限制期望查询量。Every tape is accurate, with an expected payment bound on each fixed matrix. |

两者的批数均为最坏情形上界，且因缓存，任何路径最多付费 n² 个条目。Both bounds on batches hold on every tape. Caching also gives the deterministic bound of n² paid entries in both protocols. The explicit constants and the interfaces to the paper’s original task definitions are listed in [COVERAGE.md](COVERAGE.md).

## 复现 / Reproduction

使用 Python 3.11 或更新版本、Git、固定版本 Lean 4.33.1 及本目录清单锁定的外部库。下列命令从含 `verify_extensions.py` 的完整证明分发包根目录执行。将大写路径换成本机路径，每次指定一个尚不存在、位于证明分发包以外的输出目录。

Use Python 3.11 or newer, Git, the pinned Lean 4.33.1 binaries, and the compiled Lake dependencies at the commits in `lake-manifest.json`. Run these commands at the proof-distribution root containing `verify_extensions.py`. Replace the uppercase paths and give each run a new output directory outside the proof distribution.

```console
python -B verify_extensions.py --project SingleLog --bin LEAN_BIN --packages LAKE_PACKAGES --out ../singlelog-audit
python -B extensions/SingleLog/bridges/rebuild.py --module ScannerOriginalModel --bin LEAN_BIN --packages LAKE_PACKAGES --out ../bounded-bridge-audit
python -B extensions/SingleLog/bridges/rebuild.py --module ZeroOriginalModel --bin LEAN_BIN --packages LAKE_PACKAGES --out ../zero-bridge-audit
```

第一条命令重建扩展并复核内核环境和定理公理。后两条从各桥的实际导入依赖开始，连同旧模型源码独立重建并重放。可先给桥脚本只传 `--module ScannerOriginalModel --plan` 或 `--module ZeroOriginalModel --plan` 检查目录、源码及依赖。开发工作区内桥脚本位于与本项目并列的 `OriginalScanner/`。

The first command rebuilds the extension and checks kernel replay and theorem axioms. The two bridge commands also bring in the original model definitions. For a source-only inventory, run either bridge with `--module NAME --plan`. The development workspace keeps the bridge script in the sibling `OriginalScanner/` directory. Successful runs write their own audit records and logs under the supplied output paths.

若只展开此独立项目，可在含 `verify.py` 和 `lake-manifest.json` 的同一目录运行下列命令，独立核验本地源模块。两份 §10 桥另需完整分发包中的历史任务定义。For a standalone checkout, run the following command at the project root to verify its local source modules. Rebuilding the §10 bridges also requires the archived definitions shipped in the full distribution.

```console
python -B verify.py --bin LEAN_BIN --packages LAKE_PACKAGES --out ../singlelog-standalone-audit
```