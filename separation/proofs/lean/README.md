# Lean 4.33.1 · 第十三版核验增补

## 直接核对结论

- [具体模型与定理 20](Concrete.lean) 导出 `Review.Manuscript.theorem20`。打开 [Concrete.log](evidence/Concrete.log) 可直接查看其完整类型、Q 的定义、可行程序、输入类和定理 8 的路径要求。此入口没有待调用者补给的先验、尺度不等式或不可区分性假设。
- [Sharp20.lean](src/Sharp20.lean) 导出 `Matched.Center.sharp_halting` 与 `Complexity.sharp_centered_value`，前者处理估值程序，后者将结论提升到所有满足基线接口的查询复杂度。Concrete 将后者实例化为论文的停机模型。
- [RatioTheorem8.lean](src/RatioTheorem8.lean) 导出 `Review.Manuscript.Direct.precise` 和 `theorem8`。前一声明保留每条路径的精确上限，后一声明给出次数和批数的一致常数。
- [RatioMaximum.lean](src/RatioMaximum.lean) 定义两个输出任务的最大分离命题，含逐点上界、实上确界与下界见证。[RatioFinal.lean](src/RatioFinal.lean) 在已证的定理 20 上直接给出 `Review.Manuscript.Ratio.maximum_separation`。
- [Claims.log](evidence/Claims.log) 列出十项公理检查。[result.json](evidence/result.json) 记录 52 个重建和回放的模块以及依赖图。[Concrete.json](evidence/Concrete.json) 和 [ReplayConcrete.log](evidence/ReplayConcrete.log) 对应额外的具体化文件。十一项检查均仅列出 `propext`、`Classical.choice` 和 `Quot.sound`。Claims.lean 是打印指令，不另算证明模块。

## 复现环境和步骤

使用 Windows x64、Python 3.12、Git、Lean 4.33.1。外部包放在 Lake 的 packages 目录，需要已完成编译的包和相应 Git 仓库，提交哈希见 result.json。软件和外部库不随论文再分发。下例在本目录执行，路径变量按本机环境赋值。请选择尚不存在的短工作路径。

1. 将第六版完整核验包解压至 E:\review\v6，确认其中有 Lean验证-全篇核验 目录。桌面目录已经解压，可将 $v6 直接设为 04 内的相应目录。
2. 将基线的 windows-4.33.1-objects.zip 解压至 E:\review\objects。另将本目录 baseline526-lean4.33.1-win.zip 解压至 E:\review\built。两个目录分别应有 826 和 526 个 .olean。也可在相同工具链和依赖下按第六版说明重建基线，脚本要求对象与冻结记录逐字节相同。
3. 以下命令校验基线和依赖版本，在新目录重建、打印公理并回放，再核对具体模型。若曾中断，第一条 Python 命令可追加 `--resume`，只复用输入、对象和日志哈希匹配的重建记录。回放仍会执行。

```powershell
$v6 = 'E:\review\v6\Lean验证-全篇核验'
$bin = 'E:\toolchain\lean-4.33.1-windows\bin'
$packages = 'E:\project\.lake\packages'
$args13 = @('--bin', $bin, '--packages', $packages, '--baseline', $v6,
            '--base-build', 'E:\review\built', '--objects', 'E:\review\objects',
            '--work', 'E:\review\new13', '--jobs', '2')
python -X utf8 -B .\rebuild.py @args13
if ($LASTEXITCODE -ne 0) { throw 'addendum failed' }
python -X utf8 -B .\concrete.py @args13
if ($LASTEXITCODE -ne 0) { throw 'concrete model failed' }
```

## 核验边界

本轮从源码重建 52 个模块与 1 个模型具体化文件，以警告为错误。使用 LeanChecker 的 replayFromImports 独立于原来的编译步骤重新检查声明。回放使用同一版本的 Lean 内核。对 1,352 个基线对象检查的是哈希、来源记录和依赖版本，本轮没有从零重建这 1,352 个对象。第六版保留先前的联合回放说明和对编译器辅助定义的处理。哈希用于核对文件一致性，不提供第三方签名。

定理 8 允许有限私带带有任意实数概率。纸面给出的有理 LP 实现和运行时间不在这一声明中。定理 20 只形式化证明所需的先验性质。更高次矩匹配、首个非零差异、两种特定分布的最优检验以及更广泛的应用均不由这个入口推出。完整模型与论文的语义对应、其他未覆盖命题、原创性仍需同行复核。
