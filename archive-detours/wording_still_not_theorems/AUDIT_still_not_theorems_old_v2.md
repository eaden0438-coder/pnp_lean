# AUDIT_settling_set_minimum.md 改写前的“仍然不是定理的内容”一节

## 仍然不是定理的内容（见最终报告）

1. hCon（PA 一致）：预定的前提，也是 chainM 唯一的前提。
2. 建模本身是否正确，仍是定义上的选择，不是定理，因为它没有可以证明的形式命题：
   - "判定（settles）"采用基于闭包的概念；
   - 每个候选计 m+1 格；
   - ClayDerivesRuleM 以 PA 无切证明的 exs 步为对象。
   上面各条都有充分性定理。
3. `candKey` 序本身是一个选择，但没有任何计数依赖它（`keptCands_canonical`、`settleCard_eq`）。
4. cslib TM 上的精确上界（fitStepsCslib ≤ C 或 C+1）没有形式化，只有下界。
5. 刻意不证：任何判定 SAT 的机器都必须完成这一拟合（这是机器下界）；也不证无切框架与 PA 可证性等价。
