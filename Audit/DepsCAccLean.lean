import Audit.PinnedGraph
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
  for r in [``PCNPStep2.Pin.c_acc, ``PCNPStep2.Pin.acceptsWithinGraphPinned, ``PCNPStep2.Pin.acceptsWithinFormulaPinned, ``PCNPStep2.Pin.matOfPinned, ``PCNPStep2.Pin.σOfPinned, ``PCNPStep2.Pin.ρDiagPinned] do
    let s := fullClosure env [r]
    let hit := fun (n : Name) => let t := n.toString
      (t.splitOn "epsilon").length > 1 || (t.splitOn "codeOfPartrec").length > 1 ||
      (t.splitOn "Classical").length > 1 || (t.splitOn "exists_code").length > 1
    IO.println s!"{r}: closure {s.size} consts; epsilon/codeOfPartrec/Classical/exists_code: {s.toList.filter hit}"
  for r in [``PCNPStep2.Pin.c_acc_eval, ``PCNPStep2.Pin.acceptsWithinGraphPinned_agree, ``PCNPStep2.Pin.ρDiagPinned_agree, ``PCNPStep2.Pin.σOfPinned_diag_agree] do
    let s := fullClosure env [r]
    let hit := fun (n : Name) => let t := n.toString
      (t.splitOn "epsilon").length > 1 || (t.splitOn "codeOfPartrec").length > 1
    IO.println s!"{r}: closure {s.size} consts; epsilon/codeOfPartrec: {s.toList.filter hit}"
#print axioms PCNPStep2.Pin.c_acc_eval
#print axioms PCNPStep2.Pin.tot_c_acc
#print axioms PCNPStep2.Pin.acceptsWithinGraphPinned_spec
#print axioms PCNPStep2.Pin.acceptsWithinGraphPinned_agree
#print axioms PCNPStep2.Pin.acceptsWithinFormulaPinned_spec
#print axioms PCNPStep2.Pin.ρDiagPinned_spec
#print axioms PCNPStep2.Pin.ρDiagPinned_agree
#print axioms PCNPStep2.Pin.models_σOfPinned
#print axioms PCNPStep2.Pin.σOfPinned_agree
#print axioms PCNPStep2.Pin.σOfPinned_diag_agree
#print axioms PCNPStep2.Pin.diagPinned_models
