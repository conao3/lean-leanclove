import Lean
import LeancloveTest

open Lean Elab Command

-- Inspect project declarations (including private ones), not every imported library declaration.
run_cmd do
  let env ← getEnv
  let declarations := env.constants.fold (init := #[]) fun names name _ =>
    match env.getModuleIdxFor? name with
    | some i =>
      match env.header.moduleNames[i]? with
      | some mod =>
        if (`Leanclove).isPrefixOf mod || (`LeancloveTest).isPrefixOf mod then
          names.push name
        else
          names
      | none => names
    | none => names
  if declarations.isEmpty then
    throwError "No Leanclove declarations found to audit"
  let permitted := [`propext, `Classical.choice, `Quot.sound]
  let mut failures : Nat := 0
  for name in declarations do
    let unexpected := (← collectAxioms name).filter fun axiomName => !permitted.contains axiomName
    unless unexpected.isEmpty do
      logError m!"{name} depends on unexpected axioms: {unexpected}"
      failures := failures + 1
  if failures > 0 then
    throwError m!"Axiom audit failed for {failures} declaration(s)"
  logInfo m!"Audited {declarations.size} Leanclove declarations: 0 proof holes or unexpected axioms."
