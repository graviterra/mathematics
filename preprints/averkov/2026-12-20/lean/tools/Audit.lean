import LeanChecker.Replay
import Lean.Util.CollectAxioms

/-!
Post-build audit for a fixed list of compiled modules. No project imports at
elaboration time. Use the same replay function as Lean 4.28's leanchecker
--fresh, once for the union of the listed modules and their imports.
-/
open Lean

def required : List Name :=
  [`Hollow.averkov_conjecture_eight, `AverkovLiteral.conjecture_eight,
   `Hollow.sharp_projection, `Hollow.maximal_not_projects]

def checkAxioms (env : Environment) (names : Array Name) : IO Unit := do
  let action : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_, s) := (action.run env).run {}
  IO.println s!"{names.size} theorem roots, transitive axioms {s.axioms}"
  for ax in s.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throw <| IO.userError s!"unexpected axiom {ax}"

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := args.map String.toName
  unless mods.length == 140 && mods.eraseDups.length == 140 do
    throw <| IO.userError "expected 140 different project modules"
  withImportModules (mods.toArray.map fun module => { module }) {} fun env => do
    let mut thms : Array Name := #[]
    for mod in mods do
      let some idx := env.getModuleIdx? mod | throw <| IO.userError s!"missing module {mod}"
      let data := env.header.moduleData[idx]!
      let before := thms.size
      unless data.constNames.size == data.constants.size do
        throw <| IO.userError s!"inconsistent module {mod}"
      for n in data.constNames, decl in data.constants do
        unless n == decl.name do throw <| IO.userError s!"inconsistent name {n}"
        match decl with
        | .thmInfo stored =>
          let some (.thmInfo resolved) := env.checked.get.find? n
            | throw <| IO.userError s!"missing theorem {n}"
          unless stored.type == resolved.type && stored.value == resolved.value do
            throw <| IO.userError s!"different theorem under same name {n}"
          thms := thms.push n
        | .axiomInfo _ => throw <| IO.userError s!"local axiom {n}"
        | _ => pure ()
      IO.println s!"{mod}  {thms.size - before} theorem entries"
    IO.println s!"{thms.size} local theorem entries, {thms.toList.eraseDups.length} distinct"
    for n in required do
      unless thms.contains n do throw <| IO.userError s!"missing theorem {n}"
      IO.println s!"checking {n}"
      checkAxioms env #[n]
    checkAxioms env thms
    IO.println s!"replaying {env.header.modules.size} modules including imports into a fresh environment"
    (← IO.getStdout).flush
    let replayed ← (← mkEmptyEnvironment).replay' env.constants.map₁
    for n in thms do
      unless replayed.checked.get.find? n matches some (.thmInfo _) do
        throw <| IO.userError s!"theorem missing after replay {n}"
    checkAxioms replayed thms
    IO.println "fresh replay and theorem audit passed"
