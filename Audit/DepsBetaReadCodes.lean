import Audit.PAPair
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
  for r in [``PCNPStep2.CU.PA_beta_decode, ``PCNPStep2.CU.PA_beta_decode_rem, ``PCNPStep2.CU.PA_beta_decode_unique, ``PCNPStep2.CU.PA_beta_decode_iff, ``PCNPStep2.CU.PA_rem_unique, ``PCNPStep2.CU.ev_rfind, ``PCNPStep2.CU.ev_cSub, ``PCNPStep2.CU.ev_cSqrt, ``PCNPStep2.CU.ev_congr, ``PCNPStep2.CU.PA_pair_lt, ``PCNPStep2.CU.PA_pair_ge, ``PCNPStep2.CU.PA_pair_graph, ``PCNPStep2.CU.PA_pair_total, ``PCNPStep2.CU.PA_unpair_lt, ``PCNPStep2.CU.PA_unpair_ge, ``PCNPStep2.CU.PA_unpair_pair] do
    let s := fullClosure env [r]
    let ffl := s.toList.filter fun n => n.toString.startsWith "FFL"
    let hit := fun (n : Name) => let t := n.toString.toLower
      (t.splitOn "sound").length > 1 || (t.splitOn "complete").length > 1 || (t.splitOn "models_of").length > 1 ||
      (t.splitOn "satisfiable").length > 1 || (t.splitOn "compact").length > 1
    let bad := ffl.filter hit
    let badAll := s.toList.filter fun n => let t := n.toString
      t == "FFL.FirstOrder.Arithmetic.complete" || t == "FFL.FirstOrder.Theory.Proof.sound" ||
      t == "FFL.FirstOrder.models_of_provable" || t == "FFL.FirstOrder.Completeness.complete" ||
      t == "PCNPStep2.models_ind" || t == "PCNPStep2.models_PA_of_Tm"
    IO.println s!"{r}: closure {s.size} consts, {ffl.length} FFL consts"
    IO.println s!"  FFL consts with sound/complete/models_of/satisfiable/compact in name: {bad}"
    IO.println s!"  named semantic bridges present: {badAll}"
#print axioms PCNPStep2.CU.PA_beta_decode
#print axioms PCNPStep2.CU.PA_beta_decode_rem
#print axioms PCNPStep2.CU.PA_beta_decode_unique
#print axioms PCNPStep2.CU.PA_beta_decode_iff
#print axioms PCNPStep2.CU.PA_rem_unique
#print axioms PCNPStep2.CU.ev_rfind
#print axioms PCNPStep2.CU.ev_cSub
#print axioms PCNPStep2.CU.ev_cSqrt
#print axioms PCNPStep2.CU.ev_congr
#print axioms PCNPStep2.CU.PA_pair_lt
#print axioms PCNPStep2.CU.PA_pair_ge
#print axioms PCNPStep2.CU.PA_pair_graph
#print axioms PCNPStep2.CU.PA_pair_total
#print axioms PCNPStep2.CU.PA_unpair_lt
#print axioms PCNPStep2.CU.PA_unpair_ge
#print axioms PCNPStep2.CU.PA_unpair_pair
