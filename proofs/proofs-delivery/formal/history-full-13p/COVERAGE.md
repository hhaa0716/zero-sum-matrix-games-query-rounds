# 01 稿逐页证明索引

对象为《零和矩阵博弈的最优查询批数》的 13 页“查询预算与批数修订版”。PDF 的 SHA-256 为 `fa20f436fe034efe8c7a78a18590685429aeb9d6cb03ea18f66664ba02f97d59`。原稿配套源码的 `01-general/paper.tex` 载入 `introduction.tex`、`explicit_budget.tex` 和 `nearlinear_lower.tex`。第 8 节在第 10 页。

表中 `模块::声明` 指同名 Lean 源文件内的定理或定义。实验行的“复跑”表示重新运行原作者的程序并核对输出。[验证记录](verification.json)保存最终构建和检查结果。

## 第 1 页　查询模型与定理 1

| 原稿的命题或约定 | 证明入口与覆盖范围 |
| --- | --- |
| 正维数、有理矩阵、条目在 [0,1]、整批同时指定、可依赖之前的回答和私有随机性 | 一般矩阵的 `DenseQueryUpper::public_solver`、`GroupedFinalRates::grouped_query_upper` 先给出查询规则再对所有矩阵断言保证。稀疏接口见 `OriginalQueryUpper::sparse_query_upper`。查询和等待批数是这里计量的两项资源，批间计算的时间不计入。 |
| 博弈值、满鞍点间隙、普通逐方遗憾 | 允许任意实数混合策略时，有限博弈的鞍点达到其值，见 `GameAlternative::restricted_saddle`、`HiddenPathValues::real_saddle_of_hasValue`。两方遗憾均非负，其和等于满间隙，见 `ManuscriptIdentities::regret_identity`、`ManuscriptIdentities::ordinary_iff`。满间隙控制每一方的遗憾，见 `OutputMatch::fullGap_implies_ordinary`。估值证书与真实值相接，见 `OutputMatch::certified_value`。 |
| 基本上界、同一输出的满间隙 ≤s 和估值误差 ≤s/2、逐输入成功率 ≥2/3 | 见 `DenseMainSeed::success_probability`、`DenseQueryUpper::public_solver`、`DenseBasicSchedule::queries_order`、`DenseBasicSchedule::batches_le`。基本算法实际证明的成功率下界为 5/6。批数的乘法常数与 n、s 无关，基本条目界的常数可以依赖固定的 s。 |
| 固定 0<a<1 的第二个一般矩阵上界 | 见 `GroupedFinalRates::grouped_query_upper`。私有随机源、两个输出保证、依赖 a 的常数和实际读取条目界在同一算法上成立。 |
| 固定 s 时最坏输入期望读取 o(n²)，再令 s↓0，两类任务各自都需要 Ω(1/√s) 批 | 见 `ValueQueryModel::value_batch_order`、`SearchQueryModel::search_batch_order`。一般矩阵的上界与下界在同一模型下如何匹配，见 `DenseMatching::square_root_matching`。 |
| 摘要的近线性预算 Ω(1/s) | 证据见下文第 12–13 页的分层隐藏列构造。 |

## 第 2 页　逆超额混合和手算例

| 原稿的命题或公式 | 证明入口与覆盖范围 |
| --- | --- |
| 抽样事件同时覆盖所有受容量限制的候选，试探中 Σeₜ ≤ 8/a+3Tδ | 见 `ColumnSampling::column_sampling_lemma`、`DenseTransfer::transfer`、`DenseCenters::actual_centers_charge`、`InverseMix::dense_trial_mixture`。截断质量按各轮实际选出的中心计算。 |
| 基本算法每行至多标记一次，未标记轮收益 ≤v+5δ | 见 `DenseRun::at_most_one_mark`、`DenseRun::good_trace_column`。标记数超出预算时可触发提前停止。 |
| minλ maxₜ λₜeₜ = 1/Σ(1/eₜ) ≤ (Σeₜ)/T²，前提 T>0、每个 eₜ>0 | 柯西界、倒数权重和概率归一化已证，见 `InverseMix::harmonic`、`InverseMix::inverseWeight_simplex`。显示极小极大等号的单独声明见 `ManuscriptMixing::inverse_optimal`。 |
| 5×5 对角阵及一般 T 的对角阵族，比较等权与逆超额权重 | 原脚本已复跑 T=2、3、4、5、8、12、25。任意 T≥2 时总超额为 2，见 `ManuscriptMixing::total_excess`。两种混合的满间隙见 `ManuscriptMixing::diagonal_family`，5×5 特例见 `ManuscriptMixing::five_by_five`。例子中的列预先给定。 |

## 第 3 页　参数表、匹配范围与例子

| 原稿内容 | 证明入口与覆盖范围 |
| --- | --- |
| 表中一般矩阵 Oₛ(n³ᐟ² log(2n)) 以及固定 a 的 Oₐ(n¹⁺ᵃs⁻⁷ᐟ²log²(2n/s)) | 见 `DenseBasicSchedule::queries_order`、`DensePathCost::all_path_cost`、`GroupedFinalRates::grouped_query_upper`。给定查询规则时即可给出批数和查询上限。 |
| 稀疏度界 d≥1 时的 min{n², nd²s⁻³ᐟ²}。若 d²s⁻³ᐟ²=o(n) 则次二次 | 上界见 `OriginalQueryUpper::sparse_query_upper`。允许 d、s 随 n 变化的单独推论见 `ManuscriptBudgets::sparse_varying`。 |
| 若 s(n)≥n⁻ᵝ、0<β<2(1−a)/7，则一般矩阵的该预算亦为 o(n²) | 见 `PrecisionBudget::varying_precision_subquadratic`。a=1/2、s=n⁻¹ᐟ¹⁰ 给出 n³⁷ᐟ²⁰log²(2n)。具体算术例见 `ManuscriptBudgets::exponent_example`。β 是充分范围，原稿未给必要性。 |
| 先固定精度使 n 增长，再比较精度指数，参数 a 固定在 (0,1) | 一般矩阵见 `DenseMatching::square_root_matching`，每个固定 d≥2 见 `SparseMatching::square_root_matching`。条目数的联合最优阶及批内运行时间不在该等阶结论中。 |
| 表中近线性预算下界及 s=1/100 时至少 98、198 批 | 见第 12–13 页的全算法结论 `NearMain::examples_one_percent`。另有原脚本对取整数值的复跑。 |

## 第 4 页　第 2 节的两个抽样引理

| 原稿的证明环节 | 证明入口与覆盖范围 |
| --- | --- |
| 对偶方向的有限网、至少一个经验近似、最多 (2n+1)ᵏ 个有序测试 | 见 `SamplingNet::coordinate_tail`、`SamplingNet::finite_weight_net`、`SamplingNet::signed_test_net`、`SamplingNet::signed_net_card`。随机抽样按放回模型处理。 |
| “只有 n+1 种不同集合”中的上界含义 | **至多 n+1 种。** 若 n>1 且各列分数相同，严格上水平集只有空集与全集。这是对原句数量词的澄清，抽样引理只使用上界。见 `ThresholdCounts::at_most`、`ThresholdCounts::constant_levels`。`ColumnSampling::threshold_failure` 直接枚举每个测试的实际列阈值，足以控制样本最大值。 |
| 单个集合的漏检概率 (1−p(S))ᴺ 与有限族的并界 | 见 `SamplingHit::miss_exact`、`SamplingHit::any_miss_le`。对概率质量达到门槛的集合使用指数上界。样本位置可重复，进入策略的权重可以合并，见 `ColumnSampling::coalesce`。 |
| 引理 1 的容量限制、尾质量、支撑函数界、凸分离、同质量和同时逐行误差 | 见 `DenseSampling::column_hitting_transfer`、`SamplingSeparation::weights_of_dual_tests`、`ColumnSampling::column_sampling_explicit`。成功事件中先对所有 u 量化，再给出依赖 u 的样本支撑向量。取整前的上界是 D/δ 乘以 [log²(2n)/δ²+log(2/(δξ))] 的常数倍，见 `DrawCounts::column_family_budget`。对原稿取整和算法实际使用列数的统一上界，见 `ManuscriptSampleSizes::columns`、`ManuscriptSampleSizes::actual_columns`。 |
| 引理 2 的组内均匀抽样。样本收益均 ≤v+δ 的任意 y，组内收益 >v+3δ 的行所占比例 ≤η | 见 `DenseSampling::row_hitting_transfer`、`RowSampling::row_sampling_ceiling`。组非空时才抽样，预算超过组大小时可整组读取。实际组的读取、逐组失败概率与逐阶段成功事件见 `GroupedRowDraw::readRows_min`、`GroupedRowDraw::group_failure`、`GroupedStageLaw::event_mass`。k=⌈2 log(4n)/δ²⌉，最终需要的行数也向上取整。其统一上界见 `ManuscriptSampleSizes::rows`。 |

## 第 5 页　第 3 节的局部博弈及势

| 原稿的证明环节 | 证明入口与覆盖范围 |
| --- | --- |
| K(B) 空时可用已读行得到对所有列收益 >v 的行策略 | 见 `GameAlternative::row_of_infeasible`、`RowSelector::early_row`、`RowSelector::rowPick_agrees`。同一组已读行得到同一选择。 |
| 非空时可选中心 p。验证 0≤F≤L+1、参考分布 r=(p+1/n)/2 及 D=2^{8+⌈a log₂(2n)⌉} 的增长 | 见 `DenseCenters::center_exists`、`DenseCenters::selectCenter_known_rows`、`DensePotential::potential_nonneg`、`DensePotential::potential_le`、`DyadicParameters::clipping_factor_growth`。有理中心和单侧稀疏中心见 `RationalCenters::dense_center`、`RationalCenters::sparse_center`。沿算法运行出现的门槛 v、误差 e、δ、τ 均为有理数，见 `RationalTrialThresholds::actual_thresholds`。 |
| 未知格填 1 得到局部博弈，其双边最优策略满足 maxᵢ(Ay)ᵢ≤w | 见 `RestrictedSolve::local_solve`、`RestrictedSolve::pick_agrees`、`DenseTransfer::true_primal_le`。局部求解只依赖已读行、列。对有理约束的最优解及有限有理博弈鞍点见 `RationalLP::rational_minimizer`、`RationalGame::rational_saddle`。在真实已读的行、列上，局部受限博弈可取有理的双边策略并达到实数最优值，见 `RationalRestricted::local_solve`。 |
| 两项经验估计各需 O(δ⁻² log(2n/ξ)) 个样本，进而得到 w≤v+2δ+h | 见 `DrawApplications::empirical_payoffs`、`DenseLocalLaw::triple_failure`、`DenseTransfer::transfer`。计入额外一次抽样后的数量见 `ManuscriptSampleSizes::empirical`。在原矩阵中构造同质量替换 z′，后继 q 允许依赖新增查询。 |
| 在每个截断坐标上至少有 log₂D−4 个阈值，逐步残差、总截断质量 ≤8/a | 见 `DyadicCount::dyadic_threshold_count`、`DensePotential::residual_dimension`、`DensePotential::clipping_charge`、`DenseCenterParameters::clipping_total_for_precision`、`DenseCenters::actual_centers_charge`。形式证明可沿可行线段使用单侧斜率推出同一计费。原文中同一个 g 对全部可行 z 的最优性不等式和逐折线分解见 `CommonSubgradient::common_slope`、`CommonSubgradient::selected_center_subgradient`。有理中心按已读行选定且满足同一总计费，见 `RationalDenseCharge::known_rows`、`RationalDenseCharge::total_charge`。 |
| 最后一轮后也检查可行性 | 见 `DenseStageAnswer::answer_sound` 及 `DenseStageAnswer.lean` 中 fuel=0 的出口。分组版本另见 `GroupedEarlyExit::loop_sound`。 |

## 第 6 页　第 4 节简单算法

| 原稿的证明环节 | 证明入口与覆盖范围 |
| --- | --- |
| 一批预抽 K 行（足够大时读全），η=K/n，超出标记预算时先停止 | 见 `DenseBasicCost::preRows_entropy`、`InitialRows::initial_good_probability`、`DenseStageAnswer::cap_at_step`。K 的公式可用常数 32。每份随机带上的读取开销，见 `DenseBasicTrace::execute_spec`。 |
| 每行至多一次异常，按 eₜ⁻¹ 混合，得到误差 5δ+(8/a+3Tδ)/T²。取 δ=e/16，T 按根号向上取整 | 见 `InverseMix::dense_trial_mixture`、`InverseMix::single_mark_parameters`、`DenseStage::feasible_output`。可行域变空时直接输出行证书。 |
| 区间更新、宽度乘 5/8、停止条件与中点精度 | 见 `IntervalSolver::update_width`、`IntervalSolver::output_guarantee`、`StageBudget::stopped`。保留的两方策略同时针对原矩阵。 |
| 对各步条件失败概率求和，每步至多三批，所有路径有预定预算 | 见 `DenseStageAnswer::answer_sound`、`DenseMainSeed::success_probability`、`DensePathCost::path_spec`、`DensePathCost::all_path_cost`、`DenseBasicSchedule::queries_order`、`DenseBasicSchedule::batches_le`。解析上的 Cₐ=8/a 与 a=1/4 均已代入。基本算法实际列数 Oₛ(n¹ᐟ⁴log²(2n)) 的中间界见 `ManuscriptSampleSizes::fixed_columns`。第 6 页所说的精度多项式依赖适用于查询数。第 4 页用来做并界的经验测试族至多有 (2n+1)ᵏ 个，计入所需抽样数的是这个基数的对数。 |

## 第 7 页　第 5 节分组算法和零错误后备

| 原稿的证明环节 | 证明入口与覆盖范围 |
| --- | --- |
| H=⌈1/a⌉+1、η=n⁻ᵃ/T、组内抽行/读全组、更新标记计数，Nₜ,ₕ≤Nₜ₋₁,ₕ+ηNₜ₋₁,ₕ₋₁≤n·C(t,h)ηʰ | 见 `GroupMarks::recurrence`、`GroupMarks::binomial_tail`、`GroupMarks::section_five_no_abort`。当 n>1 时，n^{1−aH}<1 排除了达到 H 次标记的行。n=1 时该幂等于 1，算法直接读唯一条目，一批即得精确解，见 `GroupedSingleton.lean`。 |
| 每行最多 H−1 次标记。取 δ=e/[16(H+1)] 并将 T 向上取整，试探误差 ≤5δ+H(Cₐ+3Tδ)/T² | 见 `InverseMix::multi_mark_parameters`、`GroupedSafeTrial::safe_and_cover`、`GroupedMain::failure_le`。 |
| 采样组、读覆盖列、读经验行列、早停、最终可行性及实际成本 | 见 `GroupedCausality::exec_answer`、`GroupedCausality::exec_cost`、`GroupedStageCompiler::compiled_stage`、`GroupedQueryUpper::public_solver`。参数表中的显式总预算见 `GroupedFinalRates::grouped_query_upper`。按原稿条件在首次不可行或标记达到上限时停止本次试探的查询程序见 `EarlyPublic::decodes_stopped`、`EarlyPublic::query_upper`。 |
| Λ=log(2n/s)，逐步三项整线成本分别为 Oₐ(nᵃe⁻³Λ²)、Oₐ(nᵃe⁻⁵ᐟ²Λ²)、Oₐ(e⁻²Λ)，各阶段几何求和 | 见 `DenseCounts::step_counts`、`DenseSchedule::stageCost`、`StageBudget::total_budget`、`GroupedUniformRates::entry_budget`。查询缓存将实际读取限制到 n²，见 `GroupedFinalRates::grouped_query_upper`。 |
| 零错误核验，给出真实端点 L∗、H∗，核验失败即回退，全部输出正确 | 有限概率树中的核验和正确性见 `ZeroError::observed_lines_suffice`、`ZeroError::verify_always_correct`、`LasVegasActual::always_correct`。按查询记录运行的同一程序对每份随机带都给出正确输出，期望读取数也满足上界，见 `ZeroPublicSolver::realized`、`ZeroPublicFinal::public_solver`。 |
| 内层目标 s/2、ζ=(2n)⁻³、两次经验偏差 ≤s/4、后备概率 ≤3ζ、最多增加两批及期望成本 | 失败概率与开销的分项界见 `ZeroErrorSampling::backup_conditional`、`LasVegasActual::expected_table_charge`、`LasVegasEntries::expected_entries_bound`、`LasVegasEntries::batch_bound`。给定内层返回的候选，两次独立抽样的联合分布、回退概率和检查成本分别见 `ZeroPublicSampler::sample_law`、`ZeroPublicRisk::fallback_mass`、`ZeroPublicCausal::check_cost`。单格可直接读全。 |

## 第 8 页　第 6 节稀疏结构

| 原稿的证明环节 | 证明入口与覆盖范围 |
| --- | --- |
| 定理 2。行列基准未知，d≥1，每行和每列各至多 d 个偏差，精度 0<s<1 为有理数 | 见 `OriginalQueryUpper::sparse_query_upper`。输入为原始有理矩阵，隐藏加性分解的基准允许实数，算法只得到 d 与精度。输出误差 ≤s/2 强于稿中估值误差 ≤s 的写法。 |
| 用固定的 4d+1 个整列和 2d+1 个整行恢复基准，恢复结果允许共同平移。列基准极差 ≤1，背景 ∈[−1,2]，偏差绝对值 ≤2 | 见 `SparseBaseline::recover`、`SparseBaseline::column_spread`、`SparseBaseline::amplitude`、`SparseInput::decoded_facts`。维数不够时第一次改读全表。 |
| M 的取整、选择门槛与最高 M 行、把虚拟行替换为均匀策略，仅损失 U₀d/M | 见 `VirtualRow::top_rows_threshold`、`VirtualRow::replace_column`、`VirtualRow::redistribute_secures`。 |
| 真实行与虚拟行组成的可行域。空时返回行策略，非空时最小化铰链目标。读取权重 ≥τ 的列，计费只取 >τ 的部分 | 见 `SparseDual::empty_row`、`SparseFeasible::exists_sparse_center`、`SparseRun::Problem.batch_eq`、`SparseRun::Problem.rows_read`。先查整列再查邻行，阈值相等时两种集合仍按原定义区分。 |

## 第 9 页　第 7 节稀疏算法计费

| 原稿的证明环节 | 证明入口与覆盖范围 |
| --- | --- |
| 铰链目标的单侧斜率至多为 z(Bℓ)−mℓ。代入最后一轮的可行策略得到 Σmℓ≤1 | 见 `HingeOptimality::hinge_sum_initial_ray`（整段初始直线上斜率等于各折线单侧斜率之和）、`HingeOptimality::hingeSlope_nonneg_of_min`、`SparseMass::hinge_perturb`、`SparseMass::charge_le_removed`、`SparseFeasible::removed_disjoint`、`SparseRun::Problem.run_mass`。 |
| 每行只在发现轮额外损失，mℓ=0 分支及倒数混合分支，最终 max(Ay)≤v+U₀dτ+U₀/T²≤v+ε | 见 `SparsePayoff::available_of_unread`、`SparsePayoff::charge_card_le_one`、`SparsePayoff::row_payoff`、`SparseMix::sparse_output_certificate`、`SparseMix::sparse_parameters`。 |
| 区间每次恰乘 5/8，每轮至多读 1/τ 个整列和 d/τ 个新整行。各次试探成本的几何和给出全程预算 | 见 `SparseCost::batch_card`、`SparseCost::neighbors_card`、`SparseScheduleCost::operational_raw`、`OriginalStageCost::raw_bound`、`SparseRates::batch_rate`、`SparseRates::entry_rate`、`OriginalQueryUpper::sparse_query_upper`。缓存确保不同条目总数至多为 n²。维数过小时直接读全表也在上界内。 |

## 第 10 页　第 8 节隐藏路径下界

| 原稿的证明环节 | 证明入口与覆盖范围 |
| --- | --- |
| 定理 3 适用 k≥1、0<s<1/[4k(k+1)]、至多 2k 批。两种矩阵的值 1/2 与 1/2+1/[2k(k+1)]，困难分布是度二类的合法输入 | 见 `HiddenPathValues::exact_gap`、`PromisedFamily::path_family_facts`、`PathValueBridge::oracle_degree_two`、`HardClass::legal_is_sparse`。 |
| 截短模拟与首个分歧。给定批初已知前缀，剩余行号和列号均匀，总命中概率 ≤2kB₀/(n−2k−1)² | 见 `PathTranscript::same_simulated_prefix`、`AdaptiveTranscript::run_eq_on_simulated_queries`、`UniformCompletion::full_batch_count`、`PathCollision::unseen_count`。计数不另以“迄今从未命中”作为条件。 |
| 隐藏比特的估值区间分离。普通搜索强迫末行质量 ≥2k(Δ−2s)>0，而未揭露的末行仍均匀分布 | 见 `EstimatorBound::capped_estimator_bound`、`SearchWitness::terminal_mass`、`TerminalCompletion::heavy_terminal_fiber_count`、`SearchAggregation::simulated_heavy_count`。 |
| 整批截断 B₀=⌈12q⌉，成功概率至多降低 1/12。对随机带求平均后，固定 k,s 时 q=Ω(n²) | 见 `Truncation::retained_success`、`RandomTransfer::average_after_capping`、`ValueQueryModel::value_query_lower`、`SearchQueryModel::search_query_lower`。两个接口得到显式的 n²/(2304k)，各有适用的维数门槛。 |

## 第 11 页　第 9 节、度零与度一、有限复核

| 原稿的证明环节 | 证明入口与覆盖范围 |
| --- | --- |
| d=0 一批读一行及一列，恢复全部收益，最大行基准与最小列基准构成纯鞍点 | 见 `DegreeZero::cross_identity`、`DegreeZero::readCross_correct`、`DegreeZero::one_batch`。不同条目数为 2n−1。 |
| d=1 的两批上界、两个虚拟行动、保留集合与度一匹配支撑、两侧替换使误差 ≤U₀/M，间隙 ≤2U₀/M | 见 `DegreeOne::retained_closed`、`DegreeOne::determined`、`DegreeOneSaddle::exists_coreCertificate`、`DegreeOne::lift_core`、`DegreeOneCompiled::compiled_degree_one`。 |
| d=1 时一批估值与搜索分别需 Ωₛ(n²)，因而两批最优 | 见 `DegreeOneHard::value`、`DegreeOneHard::heavy`、`DegreeOneCounting::search_count`、`DegreeOneOptimal::exactly_two`。适用 0<s<1/4。单批估值的显式界为 n²/3，见 `DegreeOneOptimal::value_bound`。 |
| 稠密 13 条轨迹共 28 步，120 个列池共 5,030 个顶点，81 张小表共 2,106 个核验候选 | 复跑。对应 `check_general.py`、`check_capped_columns.py`、`check_zero_error_output.py`。零错误程序实测 905 次接受、1,201 次后备。 |
| 四个单侧门槛边界、三个 n=83/127/157 的旧双侧例子、30 个匹配例子 | 复跑。对应 `check_sparse_threshold.py`、`check_end_to_end.py`、`double_audit.py`。三个双侧实例检验另一实现，不充当第 6–7 节单侧算法的证明。原稿包的 11 份脚本均已复跑，各自的 SHA-256 与输出见[复跑记录](replay.txt)。 |

## 第 12–13 页　第 10 节及指定批数推论

本节使用分层隐藏列构造。估值和搜索分别有下界，只要求其中一项时，相应结论仍成立。

| 页 | 原稿的命题或公式 | 证明入口与覆盖范围 |
| --- | --- | --- |
| 12 | 定义 qₛ(n)≤n^{1+o(1)}、逐输入成功率 ≥2/3、每次运行批数上限，以及 n·polylog(n) 的例子 | `NearModel::NearLinear` 量化每个正指数。`NearPolylog::polylog_nearlinear` 代入固定对数幂，`NearRates::forced` 将正幂间距转成批下界。 |
| 12 | 不放回的 r 个行号、嵌套 T₀⊃⋯⊃Tᵣ、tₐ=⌈n^{1−a/r}⌉、充分大时各 Dₐ 非空、tᵣ=1 | 见 `NearAsymptotics::size_zero`、`NearAsymptotics::size_last`、`NearAsymptotics::eventual_sizes`、`NearBoards::Thresholds.layer`、`NearBoards::binary`。一对独立均匀置换同时给出不放回行号和嵌套均匀列组，见 `NearSamplingNested::history_count`、`NearSamplingColumns::next_uniform`、`NearSamplingRows::row_exact`。 |
| 12 | 弱表值为 0，强表值为 1/r。在弱表上，满间隙 s、普通遗憾 s 分别强迫末列质量 ≥1−rs、≥1−2rs。2ε<1/r 时两表估值区间分离 | 弱表满足每个 x 的最低列收益为 0，每个 y 的最高行收益等于 maxₐ y(Dₐ)，见 `NearWeakIdentities::weak_response_identities`。两种值和误差结论见 `NearWeak::weak_value`、`NearStrong::strong_value`、`NearWeak::gap_mass`、`NearWeak::ordinary_mass`、`NearBoardGame::separated`。另有 2、3 层的有限程序复跑。 |
| 12 | 2r−1 批模拟，奇数批揭示行，偶数批揭示下一层。给定批初前缀，单个查询冲突的概率 ≤[r/(n−r)] max(tₐ₊₁/tₐ) ≤2r n⁻¹ᐟʳ/(n−r) | 见 `NearOracle::eq_of_safe`、`NearSimulation::answer_from_prefix`、`NearSimulation::run_actual_eq_of_no_region`、`NearSamplingRows::future_row_ratio`、`NearAsymptotics::ratio`、`NearUnion::adaptive_union`、`NearRiskTrace::risk_trace`。条件概率给定本批开始时已揭露的信息，涵盖此前已碰撞的路径。发生碰撞后，用于比较的模拟可能对同一格给出不同回答。真实输入的同一格始终返回同一值。 |
| 12 | 最终末列在 Tᵣ₋₁ 内均匀，固定模拟策略给其至少 c 质量的概率 ≤1/(ctᵣ₋₁)。估值成功率 ≤1/2+Bpₙ，搜索成功率 ≤Bpₙ+1/(ctᵣ₋₁) | 见 `NearSimulation::same_simulated_prefix`、`NearSamplingColumns::terminal_heavy`、`NearSamplingColumns::terminal_uniform`、`NearRisk::hard_value`、`NearRisk::hard_gap`、`NearRisk::hard_ordinary`。 |
| 13 | B=⌈12qₛ(n)⌉、整批截断和私有带平均推出四种任务固定 r,s 的 Ω(n¹⁺¹ᐟʳ) | 见 `NearExpected::transfer`、`NearAsymptotics::from_capped_budget`、`NearExpectedModel::for_fixed_depth`、`NearMain::fixed_depth`。在各任务相应严格精度条件和至多 2r−1 批时，代码取常数 1/(1152r)。 |
| 13 | r=⌈1/s⌉−1 或 ⌈1/(2s)⌉−1 时，近线性预算下必要批数分别为 2⌈1/s⌉−2、2⌈1/(2s)⌉−2 | 见 `NearCeil::precision`、`NearRates::strong_batches`、`NearRates::ordinary_batches`、`NearMain::nearlinear_batches`。强保证还满足批数 ≥2/s−2，见 `NearMain::strong_real_batches`。s=1/100 时见 `NearMain::examples_one_percent`。 |
| 13 | 指定 R≥2，r=⌊R/2⌋+1，rs<1 时的查询下界。19、197 批分别给出 Ω(n¹¹ᐟ¹⁰)、Ω(n¹⁰⁰ᐟ⁹⁹)，R=⌊C/√s⌋ 时的指数为 1+√s/(C/2+1) | 见 `NearCeil::batches`、`NearCeil::sqrt_batches`、`NearMain::specified_batches`、`NearMain::square_root_batch_cost`、`NearMain::examples_one_percent`。19、197 批两个指数例子都以 s=1/100 为前提。 |

## 引用、开放问题与计算模型

- 第 10 节明确以同组 02 稿第 4 节的隐藏列为构造来源，再针对满间隙给出误差常数。这里形式化了 01 稿所用的构造和结论，未据此判断原创性。
- 引言引用 [1] 的条目算法及其直接批实现、[2] 的期望串行和 EREW 时间、第 3、7 页的 [3]–[4] 整向量乘积结果，以及第 8 页 [5] 的零基准情形。这些结果归属于被引文献。整向量乘积和单格读取的接口不同。判断优先权或引用是否准确，还需核读被引原文。
- 一般矩阵上，近线性查询下是否有 O(1/s) 批上界、所有 R,s 下最佳条目指数、固定 a 上界给出的 β 是否为联合临界点，均为原稿留下的问题。
- 有理最优解的存在、独立随机样本的概率律、公共历史上的查询可实现性属于数学模型的检验。具体 LP 实现、有限位抽样算法、程序运行时间与一份已形式化的源代码实现是不同层次的主张。所有有限复跑只佐证列明实例。
