# §10 原模型桥接定理复核

`ScannerOriginalModel.lean` 把单对数查询上界写成 §10 的随机查询规则与输出类型。`bridge` 保留同一次运行的估值和策略成功事件，`window` 和 `classical_budget` 分别给出五批窗口和经典查询量下的批数上界。`ZeroOriginalModel.lean` 要求每条随机带都达到给定精度，付费条目按期望计。该桥及其所需源码随包提供时可用同一脚本核验。

在本目录运行以下命令可检查源码依赖和重名文件。脚本从自身位置定位源码，既支持工作区的 `OriginalScanner/`，也支持分发包的 `extensions/SingleLog/bridges/`。两种布局均须有含 `CrossOriginalModel.lean` 的冻结历史源码目录。

```console
python -B rebuild.py --plan
python -B rebuild.py --module ZeroOriginalModel --plan
```

完整重建需要 Python 3、Git、Lean 4.33.1 的 `lean` 与 `leanchecker`，以及按 `lake-manifest.json` 锁定并已编译的 Lake 依赖缓存。将以下路径换成本机路径。`--out` 指定一个尚不存在的目录。

```console
python -B rebuild.py --bin "/path/to/lean-4.33.1/bin" --packages "/path/to/project/.lake/packages" --out "/path/to/new-scanner-audit"
```

复核零误差桥时，在命令中添加 `--module ZeroOriginalModel` 并另选新的输出目录。若移动了源码，可用 `--historical` 指向含 `CrossOriginalModel.lean` 的目录，`--singlelog` 指向含 `lake-manifest.json` 和子目录 `SingleLog/` 的项目根，`--bridge` 指向所选桥的源文件。

脚本检查固定编译器和九个依赖提交，从桥的实际导入生成拓扑顺序，将本地源码逐件复制到输出目录，再从空的本地对象目录用 `-j1 -DwarningAsError=true` 编译。随后用 `leanchecker -v` 重放所选桥，并对 `bridge`、`window`、`classical_budget` 分别运行 `#print axioms`。零错误桥还核对一般参数下的联合定理 `joint`。每项输出均只允许 `propext`、`Classical.choice`、`Quot.sound` 中的公理。

成功后，`plan.json` 记录源码出处、逐模块 SHA-256 与编译顺序，`logs/` 保存各次调用的原始输出，`evidence.json` 记录编译器版本、对象与核验日志的 SHA-256 及各定理实际使用的公理。分发包根目录的 `verify_extensions.py` 可用于核验整个扩展项目。
