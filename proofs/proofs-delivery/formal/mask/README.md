保留完整论文源码包的相对目录，在本目录运行 `python reproduce/verify.py`。可用 `--lean-bin` 指定锁定的 Lean 4.33.1 工具目录。

核验脚本校对前序工程的源码和依赖锁，用 Lake 编译本次模块，检查每条公共定理的公理，并对编译产物逐模块重新运行内核检查。源码与完整定理类型分别位于 project 和 evidence/endpoint-types.log。
