import Batteries.Linter

open Lean Core Batteries.Linter

def skipped : List Name := [`docBlame]

def ceilings : List (Name × Nat) := [(`Core.Raw, 16), (`Core.Red, 18)]

def overCeiling (env : Environment) (type : Name) (most : Nat) : Option String :=
  match env.find? type with
  | some (.inductInfo info) =>
    if info.ctors.length ≤ most then none
    else some s!"{type} has {info.ctors.length} forms, over its ceiling of {most}"
  | _ => some s!"{type} is not an inductive type"

def lintModule (module : Name) : IO Bool := do
  initSearchPath (← findSysroot)
  unsafe Lean.enableInitializersExecution
  let env ← importModules #[{ module }, { module := `Batteries.Linter }] {} (loadExts := true)
  let over := ceilings.filterMap fun (type, most) ↦ overCeiling env type most
  for line in over do IO.println line
  if !over.isEmpty then return false
  let ctx : Core.Context := { fileName := "", fileMap := default }
  let (ok, _) ← (CoreM.toIO · ctx { env }) do
    let decls ← getDeclsInPackage module.getRoot
    let linters := (← getChecks (slow := true) (runOnly := none) (runAlways := none)).filter
      fun linter ↦ !skipped.contains linter.name
    let results ← lintCore decls linters
    if results.all (·.2.isEmpty) then
      IO.println s!"{module}: {linters.size} linters passed on {decls.size} declarations"
      return true
    let report ← formatLinterResults results decls (groupByFilename := true)
      s!"in {module}" (runSlowLinters := true) .medium linters.size (useErrorFormat := true)
    IO.print (← report.toString)
    return false
  return ok

def main (modules : List String) : IO UInt32 := do
  let results ← modules.mapM (lintModule ·.toName)
  return if results.all id then 0 else 1
