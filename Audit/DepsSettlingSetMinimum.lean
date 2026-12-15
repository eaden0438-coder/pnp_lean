import Audit.Solution
import Audit.SettlingSetMinimum
open Lean Meta
/-! dependency check: (i) the definitions directly used by keptCands / minCover / firstSteps /
  taskCells / settleCard; (ii) the definition-only closure of ClayDerivesRuleM (types and values of non-theorem
  declarations, following definitions only): does it contain `Classical.choose`, `minCover`, `keptCands`? (iii) the
  full closure of chainM and reach_target_done; (iv) axioms. -/
partial def defClosure (env : Environment) (roots : List Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.head!; todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | some (.defnInfo d) => todo := d.type.getUsedConstants.toList ++ d.value.getUsedConstants.toList ++ todo
    | some (.inductInfo i) => todo := i.type.getUsedConstants.toList ++ i.ctors ++ todo
    | some (.ctorInfo c) => todo := c.type.getUsedConstants.toList ++ todo
    | _ => pure ()
  return seen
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
  for d in [``PCNPStep2.minCover, ``PCNPStep2.keptCands, ``PCNPStep2.leastSets, ``PCNPStep2.firstSteps,
      ``PCNPStep2.taskCells, ``PCNPStep2.settleCard] do
    match env.find? d with
    | some ci => IO.println s!"{d}: uses Classical.choose directly: {(ci.value?.getD default).getUsedConstants.contains ``Classical.choose}"
    | none => IO.println s!"{d}: missing"
  let w := [``Classical.choose, ``Classical.epsilon, ``PCNPStep2.minCover, ``PCNPStep2.keptCands,
    ``PCNPStep2.roundCands, ``PCNPStep2.settleCard, ``PCNPStep2.taskCells, ``PCNPStep2.SettlesAt]
  for r in [``PCNPStep2.ClayDerivesRuleM, ``PCNPStep2.ShapeTaskDone, ``PCNPStep2.ExpKept] do
    let s := defClosure env [r]
    IO.println s!"{r}: definition-only closure {s.size}; watched: {w.filter s.contains}"
  for r in [``PCNPStep2.chainM, ``PCNPStep2.reach_target_done, ``PCNPStep2.clay_reach_done,
      ``PCNPStep2.shape_unique, ``PCNPStep2.targetData_from_shape, ``PCNPStep2.firstSteps_min] do
    let s := fullClosure env [r]
    IO.println s!"{r}: full closure {s.size}; watched: {w.filter s.contains}"
#check @PCNPStep2.chainM
#print axioms PCNPStep2.chainM
#check @PCNPStep2.reach_target_done
#print axioms PCNPStep2.reach_target_done
#check @PCNPStep2.clay_reach_done
#print axioms PCNPStep2.clay_reach_done
#print axioms PCNPStep2.shape_unique
#eval show MetaM Unit from do
  let env ← getEnv
  let s := defClosure env [``PCNPStep2.ClayDerivesRuleM]
  let mut out : List Name := []
  for n in s.toList do
    match env.find? n with
    | some (.defnInfo d) =>
      if d.value.getUsedConstants.contains ``Exists.choose then out := n :: out
    | _ => pure ()
  IO.println s!"definitions in ClayDerivesRuleM's definition-only closure whose value uses Exists.choose (the only user of Classical.choose there): {out}"
