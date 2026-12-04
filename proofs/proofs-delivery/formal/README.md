# 01 稿数学证明与复现

查询数与批数的过渡区间另有一个[独立的 Lean 扩展工程](frontier/README.md)。相对路径保留原查询模型和既有主定理的定义。各定理适用的输入类、任务、维度与参数量词以该工程入口和随附核验记录为准。

通用精度工程位于 `project/`。百分之一精度的加强定理及其独立核验见 [本版索引](one-percent/本版索引.md)。它在同一套 Lean 4.33.1 和固定版 mathlib 上编译原稿的数学主结果、近线性查询协议，以及两类输入、三种任务的最优批数和右极限。原稿第 5 节的随机规则、稀疏算法和不同查询预算下的下界均在这个工程中。

## 从论文读到 Lean 声明

| 论文中的问题 | 在 `project/` 中查找的文件和声明 |
| --- | --- |
| 一般矩阵的次二次预算与最优批数阶 | `DenseMatching.lean` 的 `square_root_matching`。分组版提前退出见 `EarlyPublic.lean` 的 `query_upper`，零错误版见 `ZeroPublicFinal.lean` 的 `public_solver`。 |
| 稀疏结构与度一分界 | `SparseMatching.lean` 的 `square_root_matching` 和 `DegreeOneOptimal.lean` 的 `exactly_two`。 |
| 一般有理矩阵上的近线性查询上界 | `CrossMain.lean` 的 `queryRule_correct` 与 `complete`。成功事件同时要求估值和策略达标，查询预算涵盖每条随机路径。 |
| 两个输入类、三个任务及最小可行批数 | `WholeModel.lean` 定义输入类、输出类型和允许的随机算法；`WholeWindow.lean` 的 `optimal_isLeast`、`five_batch_window`、`one_percent` 分别给出最小性、一般窗口和该通用定理在百分之一精度下的 198–203 推论。百分之一精度的加强结论由补充工程证明。联合任务下界见 `WholeJointLower.lean`。 |
| 最优批数的首项系数 | `WindowLimit.lean` 给出取整上下界的夹逼。`WindowLimitAll.lean` 的 `optimal_coefficient_two` 与 `six_coefficients` 分别陈述参数化结论与六种组合的右极限。 |

固定精度时，一个可行的批数上限要适用于所有正维度。输入类为全体有理收益矩阵（所有条目在 [0,1] 内）或其二元子类。三个任务分别要求估值误差至多 s/2、策略满鞍点间隙至多 s，以及在同一次运行中同时满足两项。对每个组合，五批窗口适用于 0<s<1/4。右极限沿 s>0 趋于零。

## 构建与复核

将本包完整解压。已安装 `lean-toolchain` 所指定的工具链时，进入 `project/`，用以下命令取得锁定的第三方依赖和 mathlib 缓存，然后编译。

```text
lake exe cache get
lake --no-cache build
```

如已有锁定的依赖目录和相应的库缓存，可在本文件所在目录运行以下命令。把两个占位路径替换成本机实际位置；`replay-01` 为新的输出目录。

```text
python reproduce/rebuild.py --project project --lean-bin "<Lean 4.33.1 的 bin 目录>" --packages "<锁定的 .lake/packages 目录>" --out replay-01
```

该脚本检查工具链、依赖提交及工程源码哈希，在新的目录中编译本项目的所有模块，比较旧主定理的公理清单，并重放新增证明。随稿独立运行的构建和审计原始输出见 `evidence/`。`evidence/finite-checks.log` 保存另外十二项 Python 有限检验的输出。原检查程序可在总包根目录通过 `python verify.py 01 --full` 运行。

## 旧版记录

`history-full-13p/COVERAGE.md` 是原 13 页版本的逐页数学索引，列出了第 2–9 节可以在现行 `project/` 中找到的具体声明。该索引将当时尚缺的近线性上界标为开放问题，现行稿第 10 节已给出证明。

`lean/`、`independent/`、`offline_replay.py` 和《离线复现.md》保留上次第 10 节专题的冻结版本，供核对历史审查报告。该批材料记录一般有理矩阵的联合上界和二元矩阵单项任务的窗口。六种组合的通用窗口与右极限均以 `project/` 为准。
