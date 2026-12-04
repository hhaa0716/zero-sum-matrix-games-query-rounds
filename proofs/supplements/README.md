# 01 稿的补充形式证明

本目录有独立的 SHA-256 清单，可与主包 `proofs-delivery/` 并排解压。复核脚本使用 Python 3.11 或以上版本。

| 章节 | 量词和主要声明 | 核验记录 |
| --- | --- | --- |
| H.1 | 一般有理矩阵的估值最优半径。每个固定预算常数 (C>0) 下，对充分大维数上的全部 (1≤b≤\ln n/(128\ln\ln n))，`Paper01.CurveRationalFewBatch.radius_order` 给出下界 (1/(8b)) 和上界 (2050/b)。 | [两项新增模块逐个重放](HRadius/rational-few-batch-radius-replay.json) |
| I.14 | 每条线至多两个异常项时，`Endpoint14.TwoEndpoint.two_item_upper` 给出逐输入成功概率至少 2/3 的估值规则。`every_strict_budget` 与 `all_dimensions` 分别处理任意固定预算系数、大维数门槛及小维数。 | [独立完整工程、47 个冷编与重放模块和运行说明](EndpointUpper/Endpoint14-two-item-upper.zip) |
| E.1、E.2 | `FareyPerInputUpper.strict` 和 `FareyClassLower.uniform` 给出有界分母的逐输入上界和整类下界。`FareyLasVegas.leading` 与 `FareyHardEndToEnd.uniform` 对接固定预算的上界和下界，`FareyHardCached.uniform` 给出首读计费版本。各自的分母范围见源码和专项说明。 | [Farey 核验说明](Farey/README.md) |
| J.6 | `RankCheck.OriginalGrid.high_precision` 与 `log_precision` 将网格和近似秩假设接入原查询记录，给出相应高精度范围内的确定性上界。 | [六个模块及逐声明公理核验](GridRank/receipt.json) |

## 核对与复跑

在本目录执行下列命令。第一条按清单检查整个补充包。第二条检查指定工程从本包和主包取用的传递源码。第三条在新的对象目录严格编译源码、重放内核并检查新增定理使用的公理。

```text
python -B verify.py integrity
python -B verify.py plan --project HRadius --main ../proofs-delivery
python -B verify.py replay --project HRadius --main ../proofs-delivery --bin <Lean-4.33.1-bin> --packages <locked-lake-packages> --out <new-build-dir>
```

`--project` 可取 `HRadius`、`GridRank`、`Farey`。重建需要主包锁定的九份第三方检出及其已编译库，具体版本见主包 README。脚本先核验两套清单，在临时目录组合冻结源码，运行结束后只需保留指定输出目录的 `audit.json` 和日志。按 Windows 路径长度需要，可选择短路径的临时目录与输出目录。

I.14 上界的独立压缩包自带完整依赖清单、源码、构建器和审计记录。解压后按其根目录 README 运行 `python package/verify_extensions.py --project EndpointLean --bin <Lean-4.33.1-bin> --packages <locked-lake-packages> --out <new-build-dir>`。主包内另外两套 I.14 工程覆盖相应下界，各套工程的模块和声明有重叠。
