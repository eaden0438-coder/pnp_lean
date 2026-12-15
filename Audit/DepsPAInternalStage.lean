import Audit.PATH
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
  for r in [``PCNPStep2.Pin.thm_not_σOfPinned_of_diag, ``PCNPStep2.Pin.provable_not_σOfPinned_of_diag, ``PCNPStep2.Pin.PA_not_σOfTH_of_diag, ``PCNPStep2.Pin.provable_not_σOf_of_diag, ``PCNPStep2.Pin.diagTH_transfer_free, ``PCNPStep2.Pin.diagTH_transfer_of_diag] do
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
#print axioms PCNPStep2.Pin.thm_not_σOfPinned_of_diag
#print axioms PCNPStep2.Pin.provable_not_σOfPinned_of_diag
#print axioms PCNPStep2.Pin.PA_not_σOfTH_of_diag
#print axioms PCNPStep2.Pin.provable_not_σOf_of_diag
#print axioms PCNPStep2.Pin.diagTH_transfer_free
#print axioms PCNPStep2.Pin.diagTH_transfer_of_diag
#print axioms PCNPStep2.Pin.ρDiagTH_unpresented
#print axioms PCNPStep2.Pin.nat_models_diagSent_TH
#print axioms PCNPStep2.Pin.nat_models_not_σOf_ρDiagTH
#print axioms PCNPStep2.Pin.not_acceptsWithin_one
