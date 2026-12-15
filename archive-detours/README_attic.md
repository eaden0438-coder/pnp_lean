# attic

Not built (outside every lake target and import). Kept for history only.

- `step2/` (moved 2026-12-02, Asia/Shanghai, Xu):
  Compression*, NoLastAttempt, RoundsOwn, RoundsSeg, RoundsDelivery, RoundsConnect, RoundsProof.
  They introduce self-added abbrevs (Run/amount/W0/W/Req/Works/PropF/LastAt/NoLast/Link_8_2,
  Rounds/RoundSteps/PropF_own/BounceRounds_8_2/RoundsOfDelivery/SATDeciderOfClay/PropF_run/
  ConnectOfDelivery/NextRoundReads/PropF_own_of_reads, encNat use) that are not objects of the
  Clay problem itself. Theorems whose statements use only Env/Cslib/Clay objects were moved,
  proof text unchanged, into `PCNPStep2/ClayBound.lean`.
