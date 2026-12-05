import Batteries.Linter

open Lean Core Batteries.Linter

def skipped : List Name := [`docBlame]

def lintModule (module : Name) : IO Bool := do
  initSearchPath (← findSysroot)
  unsafe Lean.enableInitializersExecution
  let env ← importModules #[{ module }, { module := `Batteries.Linter }] {} (loadExts := true)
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
