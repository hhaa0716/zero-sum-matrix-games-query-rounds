201 批上界工程的独立复跑

replay_upper.py 需要 Python 3、Git、Lean 4.33.1 以及锁定的九个外部包。--packages 指向已有的、已编译的 .lake/packages 目录。程序在新的 --out 中重建，原交付与外部包保持原位置。--lean-bin 指向包含 lean 与 lake 的工具链 bin 目录。

使用保留完整目录结构的交接包：

  python replay_upper.py --archive "<01-201批下界与上界探索.zip>" --lean-bin "<Lean 4.33.1 bin>" --packages "<外部依赖 packages>" --out "<新目录>"

若已将交接源解压，可用 --sources "<含 01-201批、01-批数差距、Lean01-NearLinear-Complete 的目录>" 代替 --archive。若本机已有两个基础项目的已编译缓存，可再给 --base-cache "<基础构建根目录>"。该目录以相同相对路径保存 01-批数差距/Lean 和 Lean01-NearLinear-Complete/lean，包括相同的源码数据与 .lake/build。程序在复用这些编译对象前对照冻结清单对源码、构建配置和依赖锁逐文件作 SHA-256 核验，并记录被复用的 .olean 哈希。省略 --base-cache 会由 Lake 同时构建所需的基础项目。

在上述任一模式下，Upper 自身的 .lake/build 在重建前均为空，11 个数学模块及汇总驱动均重新编译。程序随后与分发的 Upper/axioms.txt 逐行核对本次公理输出，并用 LeanChecker.replayFromImports 逐个重放这 11 个数学模块。输出目录的 evidence/ 包含日志、清单及结论。
