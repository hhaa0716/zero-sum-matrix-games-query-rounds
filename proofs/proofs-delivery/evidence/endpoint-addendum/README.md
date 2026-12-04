# 附录 I.14 增补复核

本包从上一次已完成冷编和重放的 14 模块基线出发，新增以下七份证明源码。原有证明文件逐字保留，入口 `Endpoint14.lean` 补列七条导入，所有输入均在 `extensions/EndpointLean`。完整清单见 `source-sha256.json`，逐定理公理和逐模块重放见 `evidence/audit.json`。

| 模块 | 已证明的范围 |
| --- | --- |
| `BatchSample` | 在均匀有放回的单批抽样中，若 ρ≤1 且 g+2x≤bρ/2，覆盖或分组筛选后剩余比例超过 ρ、同时新发现少于 g 的概率至多为 exp(−2x)。 |
| `Projection` | 在每列至多两项非零、内部有正项覆盖且满足所列外部正项权重条件时，受限博弈值位于 [v−e−1/&#124;O&#124;, v]。 |
| `ReplayPhase` | 对任意批规则和任意轮数，二元物理表与有符号逻辑表能在同样批数内互相模拟，并恢复原记录。模拟一个逻辑查询最多使用两个不同物理地址，反方向最多一个。 |
| `WordFamily` | 对字母表大小 m≥2 的每个隐藏词，给出两张二元表的值，差值为 1/[4(L+1)]。共享层行时，隐藏词以外各列的物理条目相同。 |
| `TreeWeights`、`TreeDual` | 构造树的行权重和配对列证书。每个逻辑列至多三项非零，任意有限树参数 a、k 对应的弱、强核心值为 0 和 1/D；D 是源码中的树权重分母。m≥2 时，对每个隐藏词组和行嵌入仍可得到这两个核心值。 |
| `TreeInstance` | 对 16 种秘密词配置，具体 36×36 物理二元方阵的弱、强博弈值分别为 1/2 和 35/68。 |

上界仍须将单轮抽样、投影和计费接成原模型中的多轮协议，同时控制每张输入的成功率与每条随机路径的查询数。下界仍须对具体隐藏地址树上的任意自适应选址证明冲突概率界，并将维数、密度、值差及预算统一换算为论文的渐近命题。

## 复算

准备 Python 3.11+、Git、Lean 4.33.1 和依赖清单所列九个版本的编译库。在证明包顶层执行以下命令，用本机目录替换占位符，选择尚不存在的输出目录。

```console
python -B verify_extensions.py --project EndpointLean --bin LEAN_BIN --packages LAKE_PACKAGES --out ../recheck-endpoint
```

冷编对全部本地文件启用 `-j1 -DwarningAsError=true`。重放对每个模块调用 `Lean.replayFromImports`。核验摘要见 `evidence/endpoint-addendum/summary.json`，各模块的编译和内核日志在 `evidence/endpoint-addendum/logs`。候选 Coupling 的本次受检版本因第 116 行的可判定存在实例不匹配而在严格编译时失败；该次日志和源码哈希记录在 `evidence/endpoint-addendum/candidate-review.json` 及相邻日志中。
