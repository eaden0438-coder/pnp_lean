# archive-detours

不参与任何 lake target，也不被任何保留文件 import。只为保留历史（git 历史完整）。
2026-12-02 14:2x（Asia/Shanghai）按 指示整理：这里是我（形式化一侧）自己绕出去的构造。

- `step2/`（原 attic/step2）：Compression*、NoLastAttempt、RoundsOwn、RoundsSeg、RoundsDelivery、
  RoundsConnect、RoundsProof——自加的 Rounds/RoundSteps/PropF_own/PropF_run/NextRoundReads/encNat 等。
- `README_attic.md`：原 attic 说明。
- `PCNPStep2/SegmentsAssembly.lean`（af96236）：run 上的段 + run 不停机形式（bounce_segments 等）。
- `PCNPStep2/DeliveryClash.lean`（ae7ff1b）：以实例长度无界代替命题 F(指出写错）。
- `PCNPStep2/PropFMiddle.lean`（e5eca96）：机器 C 的形式。
- `PCNPStep2/PropFSegments.lean`（41861df）：段终点不停机形式。
- `PCNPStep2/PropFGDelivery.lean`（8ce6b32）：tM 用在其他输入上（整次计算重复）。
- `PCNPStep2/DeliveryFinal.lean`（288af71）：塌成 ¬propA_run 的链接。
- `PCNPStep2/ProofSide.lean`（6490b24）：证明一侧草稿。
- `checks/`：上述各次的停点记录与相应 axioms/leanchecker 日志。

保留下来仍在用的两条引理（证明原文未改）移到了 `PCNPStep2/ClayBound.lean`：
`propA_run`（原 SegmentsAssembly）、`encCNF_length_unbounded`（原 DeliveryClash）。
