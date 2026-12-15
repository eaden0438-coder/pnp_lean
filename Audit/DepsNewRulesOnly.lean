import Audit.Solution
import Audit.Adequacy
open Lean Meta
partial def fullClosure (env : Environment) (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.head!; todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => pure ()
    | some ci =>
      let mut cs := ci.type.getUsedConstants.toList
      match ci.value? (allowOpaque := true) with
      | some v => cs := cs ++ v.getUsedConstants.toList
      | none => pure ()
      match ci with
      | .inductInfo i => cs := cs ++ i.ctors
      | _ => pure ()
      todo := cs ++ todo
  return seen
#eval show MetaM Unit from do
  let env ← getEnv
  -- old rule set (and the all-or-nothing CandFolded): must be absent
  let old := [`PCNPStep2.FitRule, `PCNPStep2.ClayStepsRule, `PCNPStep2.ClayDerivesRule, `PCNPStep2.readCount,
    `PCNPStep2.lossCells, `PCNPStep2.roundLen, `PCNPStep2.FitOpen, `PCNPStep2.RoundOpen, `PCNPStep2.fitCount,
    `PCNPStep2.roundSteps, `PCNPStep2.countAt, `PCNPStep2.spaceKept, `PCNPStep2.lossRound, `PCNPStep2.ClayDerives,
    `PCNPStep2.ClaySteps, `PCNPStep2.ClayDerivesT, `PCNPStep2.ClayDerivesOutput, `PCNPStep2.ClayDerivesS,
    `PCNPStep2.DeliveredOut, `PCNPStep2.TaskHanded, `PCNPStep2.SecondCompressionTaskR,
    `PCNPStep2.CandFolded, `PCNPStep2.candFolded_of_merges, `PCNPStep2.fitRuleM_merge, `PCNPStep2.lossD_merge,
    `PCNPStep2.keptCands_merge, `PCNPStep2.merged_space_fits, `PCNPStep2.allKept_iff,
    `PCNPStep2.lossSeq, `PCNPStep2.Entered, `PCNPStep2.remainderCells, `PCNPStep2.foldedCells, `PCNPStep2.targetDataW,
    `PCNPStep2.witness_small_fits, `PCNPStep2.witness_past_blocked, `PCNPStep2.keptCands_of_allKept,
    `PCNPStep2.firstSteps_of_allKept, `PCNPStep2.completion_requires_merge]
  IO.println s!"old rule names still present: {old.filter env.contains}"
  let watch := [`PCNPStep2.SecondCompressionTask, ``PCNPStep2.FoldsLoss, ``PCNPStep2.AbsorbsLoss,
    ``PCNPStep2.NoSchaefer, ``PCNPStep2.clone_lemma, ``Millennium.ClayPVersusNP, ``PCNPStep2.propA_compression,
    ``PCNPStep2.FoldsBack, ``PCNPStep2.AbsorbsRound,
    ``PCNPStep2.pol_threeSAT_proj, ``PCNPStep2.nae_pol_direct, ``PCNPStep2.roundTask_same_cnf,
    ``PCNPStep2.threeSAT_image_among, ``PCNPStep2.envOfSat_image_among, ``PCNPStep2.image_among_of_only, ``PCNPStep2.verdictCells_eq_one, ``PCNPStep2.empty_merges] ++ old
  for r in [``PCNPStep2.varCount, ``PCNPStep2.Reach, ``PCNPStep2.minCover, ``PCNPStep2.keptCands, ``PCNPStep2.roundCands,
      ``PCNPStep2.verdictCells, ``PCNPStep2.firstSteps, ``PCNPStep2.lossAt, ``PCNPStep2.lossD,
      ``PCNPStep2.fitCountM, ``PCNPStep2.FitRuleM, ``PCNPStep2.ClayStepsRuleM, ``PCNPStep2.ClayDerivesRuleM,
      ``PCNPStep2.ClayStepsOf, ``PCNPStep2.firstSteps_envOfSat, ``PCNPStep2.rounds_same_of_among,
      ``PCNPStep2.fitRuleM_none, ``PCNPStep2.chainM, ``PCNPStep2.n_one_done, ``PCNPStep2.small_datum_done,
      ``PCNPStep2.loss_under_clay, ``PCNPStep2.chain_composite, ``PCNPStep2.six_kept, ``PCNPStep2.kept_nonempty,
      ``PCNPStep2.target_k_zero_blocked, ``PCNPStep2.transfer_free, ``PCNPStep2.OwnKFit, ``PCNPStep2.ownK_contrast,
      ``PCNPStep2.diag_transfer_free, ``PCNPStep2.Clo, ``PCNPStep2.kept_settles, ``PCNPStep2.kept_classes,
      ``PCNPStep2.cells_le_tM, ``PCNPStep2.loss_zero_iff_fitSteps, ``PCNPStep2.fitSteps_eq, ``PCNPStep2.fitSteps_gt_envOfSat,
      ``PCNPStep2.sat_kept_settles, ``PCNPStep2.clauses_official, ``PCNPStep2.candTotalCells_official] do
    let s := fullClosure env [r]
    IO.println s!"{r}: closure {s.size}; watched in closure: {watch.filter s.contains}"
