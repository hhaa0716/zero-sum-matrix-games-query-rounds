# 逆对数精度的批查询定理

这份扩展工程在原论文的有理和二元收益条目查询模型中工作。查询预算限制最坏输入上的期望条目数，每张输入均须达到原模型的成功率要求。当前新模块与完整定理的对应关系见下列入口和编译记录。

- `Paper01.DiagonalValueMain.upper`
- `Paper01.DiagonalValueMain.sublog`
- `Paper01.DiagonalValueMain.lower`
- `Paper01.DiagFiniteUpper.finite_hard`
- `Paper01.DiagonalBinaryLower.every_dimension`

## 从完整源码包重建

保留同级的 `formal/project`、`formal/frontier/project` 和 `formal/diagonal/project`。安装版本锁中指定的 Lean 4.33.1 与 Python 3，使 `lean`、`lake` 位于 PATH。在本目录运行

```console
python reproduce/verify.py
```

该命令先比对新项目的源码、Lake 配置及版本锁，然后调用 Lake 构建全部入口，再枚举导出的定理、检查公理并逐一做 Lean 内核重放。首次构建需要锁定的依赖，已有的 mathlib 编译缓存可复用。`project/lake-manifest.json` 给出所有依赖的固定提交号。`evidence/verification.json` 提供逐文件指纹、全部定理的公理清单和核验范围。

本次本机核验的所有新模块均从空目标文件目录开始编译，再逐模块独立重放。依赖部分复用了此前已核验的 01 主工程与统一匹配界工程的编译对象，以及版本锁对应的外部依赖缓存。既有项目的重放日期与范围见各自的编译记录。

本版本新编译 30 个数学模块。源码显式声明了 73 条公共定理。另有 28 条结构投影及 Lean 生成的等式、化简定理一并接受公理检查。
