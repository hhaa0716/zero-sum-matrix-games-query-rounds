# 变精度查询预算的补充结论

本目录提供新结果的 Lean 源码、锁定依赖和核验记录。各定理适用的输入、精度、费用以及额外假设见下列入口。辅助的抽样或势函数估计按各自的数学陈述核验。

- `Paper01.GapInterMain.upper`
- `Paper01.GapInterMain.lower`
- `Paper01.GapTierMain.upper`
- `Paper01.GapTierTransfer.lower`
- `Paper01.GapEndResult.successAt`
- `Paper01.GapEndResult.resourceAt`
- `Paper01.GapEndLowerMatched.trivial`
- `Paper01.GapEndLowerMatched.matched`
- `Paper01.GapEndLowerMain.quantitative`
- `Paper01.GapRationalSparse.uniform`
- `Paper01.GapRationalSparse.growing_exact`
- `Paper01.GapRationalSupport.sparseSide_iff`

## 从完整源码包重建

保留同级的 `formal/project`、`formal/frontier/project`、`formal/diagonal/project`、`formal/tight/project` 和 `formal/gap/project`。安装版本锁中指定的 Lean 4.33.1 与 Python 3，使 `lean`、`lake` 位于 PATH。在本目录运行

```console
python reproduce/verify.py
```

该命令先比对新项目的源码、Lake 配置及版本锁，然后调用 Lake 构建全部入口，再枚举导出的定理、检查公理并逐一做 Lean 内核重放。首次构建需要锁定的依赖，已有的 mathlib 编译缓存可复用。`project/lake-manifest.json` 给出所有依赖的固定提交号。`evidence/verification.json` 提供逐文件指纹、全部定理的公理清单和核验范围。

本次本机核验的所有新模块均从空目标文件目录开始编译，再逐模块独立重放。依赖部分复用了此前已核验的 01 主工程、统一匹配界工程、逆对数精度工程与经典条目预算工程的编译对象，以及版本锁对应的外部依赖缓存。既有项目的重放日期与范围见各自的编译记录。

其中 110 个先行冻结的模块在独立空目录完成了第一遍严格编译；总工程按逐个源码、依赖和对象指纹接入这些产物，随其他新模块一同再做内核重放。常规 Lake 构建另行核验全部源码，沿用先行构建的范围见核验记录。
另有 40 个模块沿用独立空目录中的分段编译产物，逐件比对源码、严格编译记录和传递依赖的对象指纹后合入本次完整内核重放。对应指纹列于 `evidence/prior-attempt-objects.json`。

本版本核验 158 个数学模块。源码显式声明了 505 条公共定理。另有 384 条结构投影及 Lean 生成的等式、化简定理一并接受公理检查。
常规 Lake 构建使用了此前独立 Lake 构建的 110 个相同模块。源码、直接依赖及编译产物指纹逐项匹配，全部模块在本次总工程中再次接受内核重放。

## 通用估值与带承诺的输入

记 $x=\ln n$、$y=\ln x$。通用估值的容差为 $1/(2x)$，下面的渐近界适用于充分大的维度。

- `GapInterMain` 处理所有收益在 $[0,1]$ 的有理矩阵，查询预算为 $O(nx^{13/2})$。上界使用 $O(x/\sqrt y)$ 批，二元输入上的下界已达到这一批数的数量级。
- `GapTierMain.upper` 对二元矩阵给出同一批数的上界。对每个事前固定的 $\varepsilon>0$，查询预算为 $O_\varepsilon(nx^{3+\varepsilon})$。`GapTierTransfer.lower` 给出匹配的批数下界，适用于 $0<\varepsilon\le4$。一般二元输入在 $O(nx^3)$ 预算下的最优批数仍为开放问题。
- `GapEndResult` 考虑 $1\le d\le\sqrt y$ 且 $\min(v,1-v)\le d/x$ 的输入。该规则在同一个概率至少 $5/6$ 的事件上交付估值与策略证书，各条随机路径使用 $O(dx/y)$ 批和 $O(ndx^{5/2})$ 次查询。
- `GapEndLowerMatched` 给出单侧承诺的差别。$v\in[0,1/x]$ 时，输出中点即可零查询估值。将承诺放宽到 $[0,1/(x-1)]$，在 $O(nx^3)$ 查询预算下的最优批数为 $\Theta(x/y)$。`GapEndLowerMain.quantitative` 还给出当 $R\le x/(32y)$ 时的期望查询下界 $nx^8/6912$。
- `GapRationalSparse` 给出一侧具有稀疏最优策略的二元输入上的精确估值结果。`GapRationalSupport.sparseSide_iff` 对应正文中用策略支撑大小表述的承诺。增长范围与逐项资源上限见 `growing_exact` 的类型。

11 个主入口和 1 个支撑等价引理的完整类型一并记录于 `evidence/endpoint-types.log`。每个入口的量词也可从对应的本地 Lean 源码直接核对。

`evidence/final-sources-lock.json` 记录定稿时的源码和开发对象指纹。两套独立构建各自的对象指纹分别列在 `evidence/verification.json` 的 `object_sha256` 与 `lake_artifact_sha256` 中。
