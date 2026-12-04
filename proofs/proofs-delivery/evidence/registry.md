# 论文声明与证明文件

## 冻结工程中的原模型结果

| 论文结论 | 声明及范围 |
| --- | --- |
| 通用精度的联合上界 | [CrossMain](../formal/project/CrossMain.lean) 的 `BinaryReduction.CrossMain.queryRule_correct` 与 `complete`。对每个正维度及每个 `0<s≤1`，先选随机查询规则与解码器，再量化任意秩、收益在 `[0,1]` 的有理矩阵。每张矩阵上，估值误差至多 `s/2` 及满间隙至多 `s` 的同一事件概率至少为 `2/3`。所有带的批数至多 `2⌈1/s⌉+3`，付费数至多 `min(n²,30000 n ln²(2n)/s⁵)`。 |
| 百分之一精度、所有充分大维度的下界 | [PairUniform](../formal/one-percent/01-201批/Lean/PairUniform.lean) 的 `Paper01.PairUniform.one_percent`。存在共同的正数 `c` 与整数 `N`；在每个 `n≥N` 的二元方阵上，以逐输入成功概率 `2/3` 完成估值或满间隙中的任一项、至多用 200 批，最坏输入的期望查询数至少为 `c n^(1+1/990)`。两项的绝对容差分别为 `1/200` 与 `1/100`。 |
| 百分之一精度、维度无关的最小可行批数 | [PairEndToEnd](../formal/one-percent/01-201批/Lean/PairEndToEnd.lean) 的 `BinaryReduction.PairEndToEnd.one_percent` 给出二元方阵两项任务各自的 201–203 窗口。推广到二元或一般有理输入以及单项或联合输出见 [PairWholeWindow](../formal/one-percent/revision/bridge/PairWholeWindow.lean) 的 `one_percent`，预算为近线性期望查询。六种组合分别取最小值。 |
| 百分之一精度的三种上界补充 | [上界与索引](../formal/one-percent/本版索引.md) 列出允许正余量的 201 批联合保证、实际记录满足极差证书时的 201 批停止、格点隔离承诺下的 201 批估值。极差证书未触发的路径容许至 203 批。格点隔离约束的是完整博弈值。 |
| 旧库其余结果 | [原稿声明索引](../formal/README.md)、[过渡区间](../formal/frontier/README.md)、[对数精度扩展](../formal/gap/README.md) 逐项给出任务、输入类、预算与构建说明。冻结工程保存了各次核验的原始记录。本次比对的源码清单见 [inventory.json](../formal-audit/evidence/inventory.json)，其中多处相同源码按模块去重。 |

## 本次新增的模型桥接

[FirstReadNormalForm](../formal-audit/FirstReadNormalForm.lean) 的 `normalize` 将只依赖已见记录的规则变为查询并缓存首次读取的规则。在每张固定输入、每条固定随机带上，解码输出相同，实际查询数等于原记录内不同地址的数目。`expected_count_and_success` 保持逐输入成功事件与相应期望费用。`firstRead_to_original` 在原模型的可测与可积假设下将按首次读取计费的算法送回 `WholeWindow.HasAlgorithm`。三个公开声明的哈希、公理和内核记录见 [核验结果](../formal-audit/evidence/first-read.json)。

## 本次专项工程

原模型定理可直接审读其查询规则、解码器及对成功事件和资源的联合量化。条件定理的算法或概率假设保留在具体 Lean 类型中。文中只有纸面证明、有限实例或数值检验的进一步推广，应沿论文相应段落阅读。

| 项目 | 证明范围与定位 |
| --- | --- |
| 六项单对数预算批数窗口 | [TightWholeWindow](../extensions/TightWindowLean/TightWholeWindow.lean) 在 `O_s(n ln(2n))` 的最坏输入期望预算下分别量化二元和一般有理输入的估值、策略与同次联合任务。对每个固定精度 `0<s<1/4`，每项最优批数都在 `[2⌈1/s⌉−2,2⌈1/s⌉+3]`，乘以 s 后在 s 右趋零时趋于 2。百分之一精度时各自在 `[201,203]`。[三模块独立回执](tight-window/audit.json) |
| F.5 的二元联合保证 | [CurveLean](../extensions/CurveLean/README.md) 列出 `Paper01.CurveJoint.uniform` 与 `inverse_log` 等结论。二元方阵上，一个维度阈值适用全部 `0<s≤1`，原模型中合格联合输出事件的概率至少为 `2/3`，且所有路径可用 `2050/s` 批、`min(n²,6150 n ln(n)/s²)` 次查询。取 `s=1/ln n` 得严格查询预算下的二元联合上界。 |
| E、给定分母界的精确估值 | [FareyEndpoint.uniform_exact](../extensions/FareyLean/FareyEndpoint.lean) 对任意固定的 `C>0` 用共同的充分大维度门槛处理 `D≥1, D²≤ln n/ln ln n`。对真值分母至多 D 的二元方阵，以至少 `2/3` 概率精确给出该值，用至多 `8200 D²` 批，逐路径支付至多 `min(n²,Cn ln³ n)`。分母承诺约束博弈值。随真值分母自适应的期望批数需要自己的停止与费用论证。[专项重放](../extensions/FareyLean/endpoint-replay.json) |
| E 的分离与停止组件 | [FareySeparation](../extensions/FareyLean/FareySeparation.lean) 给出有界分母的最小正间距及取到性。[FareyDyadic](../extensions/FareyLean/FareyDyadic.lean) 对符合逐历史延续概率前提的阶段过程给出逐输入期望批数上界 `10BqD`。[FareyStopping](../extensions/FareyLean/FareyStopping.lean) 另核验记录证书及回退费用。这些分步声明保留自适应停止律的概率和费用假设。[核验回执](../extensions/FareyLean/stopping-separation-replay.json) |
| F.8 的有限组件 | [CappedBadSteps](../extensions/CappedLean/CappedBadSteps.lean) 从逐历史条件坏步概率至多 `1/64` 推得 T 步中坏步占比至少 `1/8` 的概率至多 `(975/1024)^T`。[CappedSupport](../extensions/CappedLean/CappedSupport.lean) 在非空有限指标集、非负容量与可行总质量下给出最优分布和对偶阈值的存在性。[CappedAsymptotic](../extensions/CappedLean/CappedAsymptotic.lean) 另证明发散 g 的参数选择与渐近费用式。任意发散 g 下完整的一般输入查询算法仍依赖正文论证。[四模块最终核验](../extensions/CappedLean/final-four.json) |
| F.5 的一般有理联合保证 | [CurveRationalConfidence.uniform 和 inverse_log_uniform](../extensions/CurveLean/CurveConfidenceUniform.lean) 在同一个充分大维度门槛下适用于全部 `1/ln n≤τ≤1`。每张有理输入上联合成功概率至少为 `5/6`，所有随机路径的批数至多 `4100/τ`，费用至多 `min(n²,24600 n ln n/τ²)`。在 `τ=1/ln n` 得 `4100 ln n` 批和 `min(n²,24600 n ln³ n)` 个条目。证明使用取整、虚拟相位展开与实际记录解码。正文中直接按分数收益更新的特定实现和阈值 LP 分析需分别阅读其书面证明。 |
| B(i′) 的单对数逐路径费用 | [ScannerMain](../extensions/SingleLog/SingleLog/ScannerMain.lean) 的 `joint, tradeoff, window, classical_all_margins` 先选择私有带、查询规则和译码器，再量化所有正维度下的有理收益方阵。每张输入同次估值和满间隙达标的概率至少为 `2/3`。五批窗口的预算是 `min(n²,426240 n ln(2n)/s⁴)`；固定 `γ>0` 的经典上界用 `2⌈(1+γ)/s⌉+1` 批，费用至多 `min(n²,426240 n ln(2n)/(min(γ,1)²s²))`。两项都约束失败带。[66 模块内核与公理表](singlelog-scanner/audit.json) |
| B(i′) 的零错误期望费用与 §10 接口 | [ZeroBranchPublic](../extensions/SingleLog/SingleLog/ZeroBranchPublic.lean) 在每条随机带上保证联合精度及 `n²` 费用上限，同参数单对数上界按每张输入的期望费用成立。[ScannerOriginalModel](../extensions/SingleLog/bridges/ScannerOriginalModel.lean) 和 [ZeroOriginalModel](../extensions/SingleLog/bridges/ZeroOriginalModel.lean) 用原历史 §10 接口重述有界误差和零错误算法；特化到 `NearModel.HasAlgorithm` 的对应输入类为二元矩阵。[145 模块干净重编](singlelog-original/evidence.json) |
| I.14、公开三项类的原模型下界 | [PaperEndpoint.three_entry_lower_uniform](../extensions/EndpointLean/Endpoint14/PaperEndpoint.lean) 固定任意 C>0，用共同的大维度门槛覆盖全区间 `1/y≤η≤1`，其中 `x=ln n, y=ln ln n`。在公开背景下每个物理列至多三处翻转，行列密度同属宽度至多 `(1+η)/x` 的公开区间。如果所有合规输入的估值误差至多 `1/(2x)` 的概率至少 `2/3`，则少于该尺度的批数在某张输入上使不同物理地址的期望费用超过 `Cnx³`；正式声明给出整数 `T≥x√(η/y)/4096`，覆盖至多 T 批。两项类的完整多轮上界另有书面证明。无附加承诺的一般二元估值严格预算端点仍开放。[36 模块冷编与逐模块重放](endpoint-three-entry/audit.json) |
| H、二元估值的少批半径 | [CurveFewBatchRadius.radius_bounds](../extensions/CurveLean/CurveFewBatchRadius.lean) 对每个固定 `C>0` 和所有充分大的 n 一致覆盖 `1≤b≤ln n/(128 ln ln n)`。在 `Cn ln³n` 的最坏输入期望预算下，二元估值的最优绝对误差半径介于 `1/[4(b+1)]` 与 `1025/b`。这是该范围内的阶结果；I.4 更窄区间中首项常数 1 的书面结论另需证明。[八模块内核记录](../extensions/CurveLean/few-batch-radius-replay.json) |
| 第 J 节、秩约束 | [RankCheck.TwoLines.complete](../extensions/RankLean/bridges/JointTwoLine.lean) 对非负有理输入给出确定性联合算法。若与一个未知秩至多一的实矩阵逐格相差至多 δ，实际两批共付 `2n−1` 次，在同一输出上估值误差至多 `2δ`，满间隙至多 `4δ`。在二元秩至多一的输入上，[OneBatchRank](../extensions/RankLean/bridges/OneBatchRank.lean) 的 `lower` 证明一批估值在容差小于一半时支付的最坏输入期望费用至少为 `n²/3`；`strategy_lower` 单独给出容差 `s<1` 的满间隙下界 `(2/3)n²−n/(1−s)`。 |
| J.1 精确秩与 J.4.1 的网格推论 | [OriginalPivot.joint_end_to_end](../extensions/RankLean/bridges/PivotOriginal.lean) 对每个已知秩上界 r 事前固定规则。在实际秩至多 r 的有理方阵上，`2r` 批、`2nr(r+2)` 次查询给出精确博弈值及零满间隙的策略对。[TwoLines.grid_complete](../extensions/RankLean/bridges/TwoLineGrid.lean) 在秩一近似误差 `4δ<1/h` 及分母为 h 的网格收益承诺下，确定两批给出精确纯鞍点及记录中已读取的相应真值。 |
| J.4.1 的最优两批 | [TwoLineOptimal.exactly_two](../extensions/RankLean/bridges/TwoLineOptimal.lean) 对每个固定 `C>0` 在共同的充分大维度门槛后，取 `s=1/ln n, δ=1/(20 ln n)`，在严格 `Cn ln³ n` 预算下两批给出联合结果，一批对任一单项都不够。[TwoLinePaid](../extensions/RankLean/bridges/TwoLinePaid.lean) 直接允许原记录中重复询问，按不同物理地址计费。18 个扩展模块的重编、公理及内核重放见 [秩证明索引](../extensions/RankLean/rank-results.md)。 |
| K、L 的矩形与图协议 | [矩形对偶](../extensions/ExtensionCheckLean/bridges/RectOriginal.lean) 把转置互补及策略交换接入原记录模型。[星林查询协议](../extensions/ExtensionCheckLean/bridges/StarOriginal.lean) 的 `Paper01.StarForest.Original.adjacency_original` 对 `n≥1, k≥2` 事先固定规则。对每列恰有一邻点、至多 k 行活跃的 n 阶二部图，`2k−2` 批给出最大匹配数，`2k−1` 批给出最大匹配。所有布尔表上的总查询均分别至多 `(2k−2)n`、`(2k−1)n`。 |
| K.3 单批最优期望费用 | [RectOneBatchMain.all_tasks](../extensions/ExtensionCheckLean/bridges/RectOneBatchMain.lean) 对二元和一般有理两种输入、估值、策略与联合三种任务及任意固定成功概率 `0≤p≤1` 给出原模型极限，临界尺度的特例见同文件的 `logarithmic`。长短两边都趋于无穷且精度参数趋于零时，最优单批最坏输入期望费用除以表面积趋于 p。若 `M/(ln N)³→L>0` 并取 `s=1/ln N`，按 `N(ln N)³` 归一后趋于 `pL`。`RectStrategyOptimal.fixed` 另覆盖策略与联合的指定固定精度。K.1、K.2 的长短边完整律还含单批定理之外的论证。 |
| L 的异常度数最大匹配见证 | [ExceptionOptimal.appendix_L](../extensions/ExtensionCheckLean/bridges/ExceptionOptimal.lean) 及同文件 `uniform_remainder` 将最优最坏输入期望费用除以 `nh`，与 `p(b+1)/(2b)` 之差的绝对值至多 `(d+2)/h`。这里 `n>d`，`h≥1` 是给定候选列集合的大小，`b≥1` 是批数，p 是预先固定的逐输入成功概率。固定 d、p 后，令 h 趋于无穷，余项对维度、批数与候选集合一致。 |
| E.2、原查询模型的零错误估值 | [FareyLasVegas.window / margin](../extensions/FareyLean/FareyLasVegas.lean) 对 `D≥2`、`K=D(D−1)`，在真值分母承诺下每条随机带均解出精确真值。`window` 用 `2K+5` 批，每个输入期望费至多 `426240 n ln(2n)(K+1)⁴`。`margin` 给出额外批数与更低期望费用的另一组显式参数。[原模型重放](../extensions/FareyLean/lasvegas-replay.json) |
| F.6、F.7 的预算曲线 | [连续预算量词及证明映射](../extensions/CurveLean/continuous-budget.md) 列出 `Paper01.CurveBudgetOptimal.order`。取 `x=ln n`，预算区间 `nx⁴≤Q≤n²/(1000x²)`，精度参数 `1/x`，两类输入及三种任务各自的最优批数均为 `Θ(x/√ln(Q/n))`，大维度门槛和阶常数同时适用于全部 Q 及六种组合。上界还逐带限费。[38 份源码的严格重编和逐模块内核重放](../extensions/CurveLean/frontier-complete-replay.json)；[依赖与独立入口核验](../extensions/CurveLean/frontier-entry-record.json)；[固定 p>3 的 21 模块重放](../extensions/CurveLean/tier-uniform-replay.json) |
| I.14、一正项配套下界 | [OneEndpoint.one_positive_lower_uniform](../extensions/EndpointLean/Endpoint14/OneEndpoint.lean) 对每个固定 C>0、每个充分大 n 给出整数 `T≥ln n/(64 ln ln n)`。在每物理列至多一处翻转的公开类上，逐输入成功率 `2/3`、误差 `1/(2 ln n)` 的算法若至多使用 T 批，则存在输入的期望不同地址费用超过 `Cn ln³n`。[42 模块独立重放](endpoint-one-positive/audit.json) |
| J.2 的有限组件 | [Capped](../extensions/RankLean/RankCheck/Capped.lean)、[J2Proxy](../extensions/RankLean/RankCheck/J2Proxy.lean) 与 [J2Select](../extensions/RankLean/RankCheck/J2Select.lean) 分别处理有容量约束的目标、扩域值误差、按可观测间隙选择候选后的真实间隙。J2Strong 与 J2Tail 补充确定性推导，随机抽样和费用的端到端衔接仍属书面部分。[局部回执](../extensions/RankLean/evidence/j2-replay/J2Proxy.json) |

## Reading the coverage

The historical all-input double-logarithmic protocol certifies a single joint success event at each input and a worst-tape payment cap. The one-percent binary lower bound quantifies the common constants before every sufficiently large dimension, and concerns worst-input expected payment. The least caps can differ by task. New extension results are qualified by the input class, schedule assumptions, prior information and resources in their theorem types. Each linked package provides its own source map and replay procedure.

## 直接核对运行记录

* [冻结库最终核验状态](../formal-audit/STATUS.json) 对应 754 个去重模块的严格重编和各自导入环境下的内核重放。10,891 条本地声明含 7,361 条 theorem。[逐项公理表](../formal-audit/evidence/declarations.json) 和对类型与证明体的额外检查均只检出三项标准公理。发行版命令行另交叉复查六个不同的重点模块。[原始发行文件比对](frozen-source-identity.json)
* [F.5 有理矩阵](../extensions/CurveLean/rational-joint-replay.json)、[F.5 二元矩阵](../extensions/CurveLean/binary-joint-replay.json) 及 [H 少批半径](../extensions/CurveLean/few-batch-radius-replay.json) 使用不同的输入类和精度范围。这三份内核报告包含 22 个不同模块；F.6 与 F.7 的扩展证明另有回执。
* [秩约束模块](../extensions/RankLean/rank-results.md) 的 J.1、J.4.1 组共 18 个，声明审计计 198 条。其中 14 个模块的回执在同一总表，另外四个原模型桥接各有单独日志。
* [K、L 专项全部模块](../extensions/ExtensionCheckLean/evidence/all-modules/strict-replay.json) 覆盖冻结的 38 份源码。定理审计含自动生成条目，共 736 条。专项报告还给出星林算法和异常度数见证的独立重放。

* [单对数工程全声明记录](singlelog-all/evidence.json) 包含 77 个本地源的严格编译、67 个新增模块的逐模块重放及 441 条公开定理的传递公理。另一次 66 模块审计采用了仅导入 ScannerMain 的入口，原入口副本随该次记录保留。
