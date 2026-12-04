# 附录 I.14 三项类估值下界

独立入口为 `Endpoint14.PaperEndpoint.three_entry_lower_uniform`。给定任意常数 \(C>0\)，同一阈值 \(N\) 适用于每个 \(n\ge N\) 和每个 \(1/\ln\ln n\le\eta\le1\)。令 \(x=\ln n\)、\(y=\ln\ln n\)。存在整数 \(T\ge x\sqrt{\eta/y}/4096\) 以及事先公开的相位、奇数阶复制位置和共同密度区间。区间宽度至多为 \((1+\eta)/x\)。

任一至多使用 \(T\) 批的估值器，若在每个满足承诺的二元方阵上以至少 \(2/3\) 的概率达到绝对误差 \(1/(2x)\)，则存在一张这样的方阵使实际访问的不同物理条目数的期望严格超过 \(Cnx^3\)。其逻辑矩阵每列至多三项非零，每个物理列相对于公开背景至多三处翻转。定理允许一般概率空间上的私有随机带，要求逐输入成功事件可测、付费数可测且可积。

## 阅读顺序

源码项目是 `extensions/EndpointLean/`。从该目录的 `Endpoint14/PaperEndpoint.lean` 可查看全部阈值的顺序。`SquareAdmissible.lean` 给出输入承诺、查询模型和最坏输入期望费用的逻辑定义。`PhysicalLower.lean` 把物理查询和实际费用逐带接到树核。`Delayed.lean` 与 `PrefixCount.lean` 证明每个批次只依赖选址前的前缀，并对该前缀下所有实际地址计费。`SquareDensity.lean` 与 `SquareLayout.lean` 将公开复制的方阵与行列密度证明接合。

## 重建与复核

使用随项目锁定的 Lean 4.33.1 和九个依赖版本。在 `extensions/EndpointLean/` 中运行 `lake build` 可重建顶层声明。离线逐模块复核还需 Python 3.11 或以上、Git 以及已编译并保留 Git 锁定提交的九个依赖目录。在解压根目录中执行以下命令，替换本机的工具链和依赖目录，并给出一个新的输出目录。

```text
python verify_extensions.py --project EndpointLean --bin <Lean工具链的bin目录> --packages <Lake的packages目录> --out <新的复核目录>
```

该命令逐份验证源文件和依赖版本，从源码严格编译全部本地模块，调用 Lean 内核重放，并逐条收集本地定理的传递公理。`evidence/` 收录此次独立复核的记录，`package/SHA256SUMS.json` 列出源码与相关锁文件的校验值。
