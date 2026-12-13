import Lean.CoreM
import Lean.Replay

open Lean

/- Recheck the union of all local declarations over their external imports.
When several source modules generated the same theorem name, require the
same signature and replay all extra proof values under fresh names. This
checks those proof terms as well as the shared import-visible declaration. -/
unsafe def verifyUnion (modules : Array Name) : IO Unit := do
  let targets : Std.HashSet Name := Std.HashSet.ofArray modules
  let mut externals : Array Import := #[]
  let mut seen : Std.HashSet Name := {}
  let mut declarations : Std.HashMap Name ConstantInfo := {}
  let mut duplicates : Nat := 0
  let mut thms : Nat := 0
  let mut outside : Nat := 0
  for m in modules do
    let obj ← findOLean m
    let parts ← readModuleDataParts #[obj]
    if parts.size != 1 then throw <| IO.userError s!"bad file {obj}"
    let some (data, _) := parts[0]? | throw <| IO.userError s!"empty object {obj}"
    for imp in data.imports do
      if !targets.contains imp.module && !seen.contains imp.module then
        externals := externals.push { module := imp.module, importAll := true }
        seen := seen.insert imp.module
    if data.constNames.size != data.constants.size then
      throw <| IO.userError s!"malformed object {m}"
    for n in data.constNames, ci in data.constants do
      if n != ci.name || ci.isAxiom then
        throw <| IO.userError s!"non-replayable local declaration {m} {n}"
      -- Lean.Environment.replay checks only safe non-partial declarations.
      if ci.isUnsafe || ci.isPartial then
        if ci.isTheorem then throw <| IO.userError s!"unsafe theorem {n}"
        outside := outside + 1
        IO.println s!"OUTSIDE\t{m}\t{n}"
        continue
      if ci.isTheorem then thms := thms + 1
      if let some old := declarations[n]? then
        match old,ci with
        | .thmInfo x, .thmInfo y =>
          if x.name != y.name || x.type != y.type || x.levelParams != y.levelParams || x.all != y.all then
            throw <| IO.userError s!"repeated name incompatible signature {n} {m}"
          let unique := Name.str (Name.str .anonymous "_ClosureDuplicate") ("copy" ++ toString duplicates)
          if declarations.contains unique then throw <| IO.userError "duplicate collision"
          let extra : TheoremVal := { y with name := unique, all := [unique] }
          declarations := declarations.insert unique (.thmInfo extra)
          IO.println s!"REPEATED\t{m}\t{n}\t{unique}"
          duplicates := duplicates+1
        | _,_ => throw <| IO.userError s!"duplicate non-theorem {m} {n}"
      else
        declarations := declarations.insert n ci
    IO.println s!"MODULE\t{m}\t{data.constants.size}"
  IO.println s!"READY {declarations.size} declaration occurrences, {thms} theorems, {duplicates} duplicate theorems"
  (← IO.getStdout).flush
  let (_, state) ← importModulesCore externals |>.run
  let base ← finalizeImport state externals {} 0 false false (isModule := true)
  for m in modules do
    if (base.getModuleIdx? m).isSome then
      throw <| IO.userError s!"local module in base environment {m}"
  for (n,_) in declarations do
    if (base.toKernelEnv.find? n).isSome then
      throw <| IO.userError s!"external declaration collision {n}"
  IO.println s!"BASE {externals.size} direct external imports, no local modules"
  (← IO.getStdout).flush
  let result ← base.replay declarations
  for (n,_) in declarations do
    if (result.toKernelEnv.find? n).isNone then
      throw <| IO.userError s!"missing declaration {n}"
  IO.println s!"PASS replay {modules.size} modules, {declarations.size} safe declaration occurrences, {thms} theorem occurrences, {duplicates} renamed duplicate theorems, {outside} unsafe or partial entries excluded"
  result.freeRegions

unsafe def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "expected module list"
  initSearchPath (← findSysroot)
  let names := ((← IO.FS.readFile file).splitOn "\n").map (·.trimAscii.toString) |>.filter (· != "")
  verifyUnion (names.map String.toName).toArray

