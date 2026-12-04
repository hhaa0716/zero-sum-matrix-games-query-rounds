# 附录 E　分母承诺下的精确估值

令 $D$ 为公开的博弈值分母上限，令 $x=\ln n, y=\ln\ln n$。承诺施加于矩阵的博弈值，矩阵条目的分母另无此限制。下表中维度均指方阵的阶。

| 原始回执 | 核验的入口与量词 |
|---|---|
| [lasvegas-main](evidence/lasvegas-main-replay.json) | `Paper01.FareyLasVegas.leading`。若 $D(n)\to\infty$ 且 $D(n)^2=o(x)$，存在同一序列 $R$，使 $R/[D(D-1)]\to2$。每给定 $C>0$，在充分大的维度，对每张收益在 $[0,1]$ 的有理方阵，期望查询数至多 $Cnx^3$，每条随机带至多查询 $n^2$ 次。满足值的分母承诺时，每条带均精确输出。 |
| [hard-lower](evidence/hard-lower-replay.json) | `Paper01.FareyHardEndToEnd.uniform`。给定 $C>0$，充分大的维度同时覆盖所有 $D\ge3, D^2\le x/(8y)$。在二元方阵类和单位区间有理方阵类上，任何逐承诺输入以至少 $2/3$ 的概率达到估值误差 $1/(2x)$、逐承诺输入期望查询数至多 $Cnx^3$ 的私有随机带协议，其最坏批数 $R\ge2(D-1)^2$。本入口按读取次数付费。 |
| [hard-cached](evidence/hard-cached-replay.json) | `Paper01.FareyHardCached.uniform`。在上项相同的条件和两类输入上，若沿每条带对每个物理地址仅首次付费，仍有 $R\ge2(D-1)^2$。正规化逐带保持输出，使新协议的查询次数等于原协议用过的不同地址数。 |
| [per-input-upper](evidence/per-input-upper-replay.json) | `Paper01.FareyPerInputUpper.uniform` 与 `strict`。对充分大的维度和所有 $D\ge1$，二元方阵有一个事先知道 $D$ 的协议，每条带至多用 $16400D^2$ 批、$196800nxD^4$ 次查询。在承诺输入上精确输出的概率至少 $5/6$。若真值可写成 $a/q, 1\le q\le D$，该输入的期望停止批数至多 $20500qD$。给定 $C>0$，充分大时 $D^2\le x/y$ 的全范围内，每条带查询数至多 $Cnx^3$。 |
| [class-lower](evidence/class-lower-replay.json) | `Paper01.FareyClassLower.uniform`。给定 $C>0$，充分大的维度统一覆盖 $D\ge1, D^2\le x/y$。在上述两类矩阵上，逐承诺输入成功概率、估值误差和按读取次数计的期望预算同 hard-lower，最坏批数满足 $D^2\le64R$。 |

首项 2 的上界适用范围大于这里首项匹配的上下界共同范围。全范围的 $D^2/64$ 下界衡量最坏批数，逐输入的 $20500qD$ 衡量在给定矩阵上的期望停止批数。

## 源码与回执

五份原始回执记录 32 次严格编译及逐模块内核重放，重叠部分合并后有 22 个不同模块。在不同回执中出现的同一模块，源码和对象 SHA-256 均逐项相同。五个入口的编译输出列出的公理均限于 `propext`、`Classical.choice`、`Quot.sound`。各出处列在 [index.json](index.json)。其中 8 份源码也可在主包中找到逐字节相同的副本。五份回执中的模块均已放在 [sources](sources/)，连同生成原回执所用的 [replay.py](sources/replay.py)。

[closure.json](closure.json) 记录全部 293 个本地模块的导入闭包，含本补充包 22 个模块、主包扩展中的 63 个模块和主包冻结历史中的 208 个模块。零错误分支依赖 `SingleLog.ZeroBranchPublic`。第三方库版本沿用主包 Lake 锁，Lean 4.33.1 的提交为 `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`。

## 离线复核

使用 Python 3.11 或以上版本，并将补充包与主包保留为 `proofs-supplement/Farey` 和 `proofs-delivery`。在本目录运行下列命令可核对回执、所有本地源码与闭包清单；它只读取文件。

```text
python verify.py
```

要从源码重建，在 `LEAN_BIN` 和 `PACKAGES` 处填入准确的 Lean 可执行文件目录及已有编译库的九个固定 Git 检出所在目录，在 `NEW_RUN` 处填入尚未存在的输出目录。

```text
python verify.py --bin LEAN_BIN --packages PACKAGES --out NEW_RUN
```

此命令在 `NEW_RUN/input` 暂存已核对的源码和锁文件，调用主包冻结的 `verify_extensions.py`，并在 `NEW_RUN/build` 留下编译、重放、公理日志及 `audit.json`。若已有主包严格历史构建，可追加 `--frozen-objects HISTORICAL_OBJECTS`；其父目录须含相匹配的 `inventory.json` 和 `strict-receipts`。此选项对照原源码和对象哈希复用历史对象，仍从源码严格编译所有本次及上游扩展模块。主包位置可用 `--base` 指定。
