import Audit

open Lean in
run_cmd do
  let env ← getEnv
  let some info := env.find? `stw_problem_XLIX | throwError "headline missing"
  let names := info.type.getUsedConstants
  IO.println s!"Direct constants in the public theorem type: {names.size}"
  let mut errors := 0
  for c in names do
    let some idx := env.getModuleIdxFor? c | throwError "missing origin for {c}"
    let m := env.header.moduleNames[idx.toNat]!
    IO.println s!"{m} {c}"
    if !((`Init).isPrefixOf m || (`Mathlib).isPrefixOf m) then
      errors := errors + 1
  IO.println s!"Outside Init and Mathlib: {errors}"
  unless errors == 0 do throwError "unexpected public dependency"
