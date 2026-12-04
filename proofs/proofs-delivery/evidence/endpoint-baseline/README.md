# 附录 I.14 基线证明快照

本快照以 `extensions/EndpointLean/Endpoint14.lean` 为入口。该文件直接导入 Phase、Calibration、Copies、Density、Examples、Midpoint、Amortized、Separation、Fibers 和 FreshGuess。这些模块需用 Weights 及原工程的 AdaptiveTranscript、HiddenPathValues。连同入口共 14 个本地模块。每份源码的 SHA-256 均列于 `source-sha256.json`。

Phase 和 Calibration 在给定鞍点证书下推导二元编码及校准矩阵的值。Fibers.paired_values 对两组满射标签给出精确值差 1/(4t)。Midpoint.public_density_algorithm 将公开均值区间下的零查询估值接入原自适应查询模型。FreshGuess.varying_coordinates 在所声明的有限空间和命中条件下计数。Amortized 和 Separation 分别证明轮数计费引理及两个显式函数的渐近比较。完整的严格预算端点仍是论文中的开放问题。各命题的假设和量词请以对应 Lean 声明为准。

## 重建

需要 Python 3.11 或更新版、Git、`lean-toolchain` 指定的 Lean 4.33.1，以及 `lake-manifest.json` 中九个固定版依赖及其已有编译库。在整个证明包顶层运行以下命令，将两处占位路径换成本机目录，并选择尚不存在的输出目录。

```console
python -B verify_extensions.py --project EndpointLean --bin LEAN_BIN --packages LAKE_PACKAGES --out ../recheck-endpoint
```

该命令在空的本地对象目录逐模块以 `-j1 -DwarningAsError=true` 编译，从对应导入环境以 `Lean.replayFromImports` 重放各模块，再检查每个定理的传递公理。复核运行的明细在 `evidence/endpoint-baseline/audit.json`，原始日志在 `evidence/endpoint-baseline/logs`。在输出中可用 `modules` 查源码、导入和对象的哈希，用 `kernel_replay` 查重放模块列表，用 `theorems` 查各定理所用的公理。

该基线核验时使用的入口源码保存在本目录的 Endpoint14.lean。当前专项工程的入口另导入七项增补。基线其余十三个模块与该扩展快照字节相同。
