# 经典条目预算下的批查询定理

这份扩展工程在原论文的有理和二元收益条目查询模型中工作。查询预算限制最坏输入上的期望条目数，每张输入均须达到原模型的成功率要求。当前新模块与完整定理的对应关系见下列入口和编译记录。

- `Paper01.TightValueMain.uniform`
- `Paper01.TightValueMain.inverse_log`
- `Paper01.TightValueMain.explicit_curve`
- `Paper01.TightBudgetLower.classical_budget`
- `Paper01.TightActualBinary.finite`
- `Paper01.TightPublicFamily.main`
- `Paper01.TightLargeBinaryCost.exact`
- `Paper01.TightLargeBinaryCost.concrete_diagonal`

## 从完整源码包重建

保留同级的 `formal/project`、`formal/frontier/project`、`formal/diagonal/project` 和 `formal/tight/project`。安装版本锁中指定的 Lean 4.33.1 与 Python 3，使 `lean`、`lake` 位于 PATH。在本目录运行

```console
python reproduce/verify.py
```

该命令先比对新项目的源码、Lake 配置及版本锁，然后调用 Lake 构建全部入口，再枚举导出的定理、检查公理并逐一做 Lean 内核重放。首次构建需要锁定的依赖，已有的 mathlib 编译缓存可复用。`project/lake-manifest.json` 给出所有依赖的固定提交号。`evidence/verification.json` 提供逐文件指纹、全部定理的公理清单和核验范围。

本次本机核验的所有新模块均从空目标文件目录开始编译，再逐模块独立重放。依赖部分复用了此前已核验的 01 主工程、统一匹配界工程与逆对数精度工程的编译对象，以及版本锁对应的外部依赖缓存。既有项目的重放日期与范围见各自的编译记录。

其中 23 个先行冻结的模块在独立空目录完成了第一遍严格编译；总工程按逐个源码、依赖和对象指纹接入这些产物，随其他新模块一同再做内核重放。全部新模块还在另一份没有新项目缓存的 Lake 项目中编译并重放。

本版本新编译 46 个数学模块。源码显式声明了 142 条公共定理。另有 148 条结构投影及 Lean 生成的等式、化简定理一并接受公理检查。
