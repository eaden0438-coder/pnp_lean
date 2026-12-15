import PCNPStep2
open Lean Elab Command
partial def collectDeps (env : Environment) (n : Name) (seen : IO.Ref NameSet) : IO Unit := do
  if (← seen.get).contains n then return
  seen.modify (·.insert n)
  match env.find? n with
  | some ci =>
    let mut ns := ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then ns := ns ++ v.getUsedConstants
    for m in ns do collectDeps env m seen
  | none => pure ()
def has (s : String) (p : String) : Bool := (s.splitOn p).length > 1
elab "#taintall" : command => do
  let env ← getEnv
  let mut out : Array String := #[]
  for (n, ci) in env.constants.toList do
    unless n.getPrefix == `PCNPStep2 do continue
    unless ci matches .thmInfo _ do continue
    if n.isInternal then continue
    let seen ← IO.mkRef ({} : NameSet)
    collectDeps env n seen
    let s := (← seen.get).toList.map toString
    let snd := s.any (fun t => has t "models_of_provable" || has t "models_zfc" || has t "zfc_consistent" || has t "consistent_of_model")
    let viaFor := s.any (fun t => t == "PCNPStep2.delivery_is_shortcut" || t == "PCNPStep2.delivery_ne_is_judgement")
    let uni := s.any (fun t => has t "SetTheory.Universe")
    let mod := toString ((← liftCoreM (findModuleOf? n)).getD `none)
    out := out.push s!"{mod} {n} soundness={snd} viaForcing={viaFor} universe={uni}"
  logInfo (String.intercalate "\n" (out.qsort (· < ·)).toList)
#taintall
