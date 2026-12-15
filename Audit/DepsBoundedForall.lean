import Audit.Sigma1Syn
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
  for r in [``PCNPStep2.PA_sigma1_complete_ctx, ``PCNPStep2.PA_lt_num_cases_syn, ``PCNPStep2.PA_sigma1_complete_syn, ``PCNPStep2.PA_sigma1_complete_sentence, ``PCNPStep2.PA_term_eval_syn] do
    let s := fullClosure env [r]
    let hit := fun (n : Name) => let t := n.toString.toLower
      (t.splitOn "sound").length > 1 || (t.splitOn "complete").length > 1 || (t.splitOn "models_of").length > 1 ||
      (t.splitOn "satisfiable").length > 1 || (t.splitOn "compact").length > 1 || (t.splitOn "hauptsatz").length > 1 ||
      (t.splitOn "canonical").length > 1
    let bad := (s.toList.filter fun n => n.toString.startsWith "FFL").filter hit
    let own := (s.toList.filter fun n => n.toString.startsWith "PCNPStep2").filter hit
    IO.println s!"{r}: closure {s.size} consts"
    IO.println s!"  FFL consts matching sound/complete/models_of/satisfiable/compact/hauptsatz/canonical: {bad}"
    IO.println s!"  own consts matching: {own}"
#print axioms PCNPStep2.PA_sigma1_complete_ctx
#print axioms PCNPStep2.PA_sigma1_complete_syn
#print axioms PCNPStep2.PA_sigma1_complete_sentence
