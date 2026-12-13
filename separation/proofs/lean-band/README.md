# 第十四版补充证明　·　最大分离比的精度区间

[RatioBand.lean](RatioBand.lean) 中的 `Review.Manuscript.Printed.ratio_band` 对两类矩阵、策略及联合输出同时成立。存在绝对常数 $c,C>0$，对每个 $0<\beta\le1/4$ 和充分大的 $n$，在整个非空闭区间 $n^{-(1/2-\beta)}\le s\le n^{-\beta}$ 上有

$$c\beta\log n\le Q_t(n,s)/Q_{\mathrm{val}}(n,s)\le C\log n.$$

充分大的维数门槛可以依赖 $\beta$。当 $\beta=1/4$ 时区间退化为先前的单点见证。下界由 `band_min`、定理 1 在精度上限 $1/4$ 处的统一策略下界与估值上界得到。上界直接调用第十三版 Lean 增补的 `Printed.maximum_separation`。这是已有界的推论。

## 重现

先按第十三版 Lean 增补的说明构建其全部依赖和 29 个模块。以下命令使用同一组路径变量，`$old` 为第十三版 52 模块的构建目录，`$new` 为随后 29 模块的构建目录，最后一个工作路径须尚不存在。在本目录运行下列命令。

```powershell
python -X utf8 -B .\recheck_band.py --bin $bin --packages $packages --objects $objects --base-build $built --prior-build $old --add-build $new --work 'E:\review\band14'
```

脚本比较 Lean 版本及 52+1 和 29 个依赖对象与上一轮本地构建记录，调用 Lean 严格编译，再独立调用 LeanChecker 回放新增模块。依赖版本和更早基线的校验由先前的构建脚本承担。结果见 [声明和公理](RatioBand.log)、[回放记录](ReplayBand.log) 和 [文件摘要](band.json)。摘要中的对象指编译生成的 .olean 文件。
