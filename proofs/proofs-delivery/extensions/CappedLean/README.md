# F.8 的容量与阶段估计

CappedSupport 给出非负容量约束下的最优阈值和策略，CappedBadSteps 从每个历史的条件坏步概率推出单阶段尾界。CappedLocal 给出局部表示及切割的条件结论，CappedAsymptotic 验证允许任意发散 g 的参数与费用表达式。原模型的一般协议仍依赖书面论证。四份冻结源码的内核报告为 final-four.json。

在证明包顶层用 verify_extensions.py --project CappedLean 复核，参数见总说明。
