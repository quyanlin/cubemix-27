import Lean.Replay
import Lean.Util.Path

/-!
Second check of the local declarations, after elaboration has completed.
Only non-project dependencies are imported as trusted starting modules.
The compiled project modules are read as data. Their safe declarations
are reintroduced by Lean.Environment.replay, which calls the kernel.
-/
open Lean

def localName (n : Name) := n == `Audit || (`Cube).isPrefixOf n
def main (args : List String) : IO Unit := do
  let root :: files := args | throw (IO.userError "Expected sysroot and project modules")
  initSearchPath (System.FilePath.mk root)
  let mut deps : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut checked := 0
  let mut skipped := 0
  let mut duplicates := 0
  let mut theorems := 0
  for file in files do
    let (info, _) ← readModuleData file
    for i in info.imports do
      unless localName i.module || deps.any (·.module == i.module) do
        deps := deps.push i
    for ci in info.constants do
      if ci.isUnsafe || ci.isPartial then
        if ci.isTheorem then
          throw (IO.userError s!"Unreplayed theorem {ci.name}")
        skipped := skipped+1
        continue
      if let .axiomInfo _ := ci then
        throw (IO.userError s!"Local axiom {ci.name}")
      if let some prev := decls[ci.name]? then
        unless ci.isTheorem && prev.isTheorem && prev.levelParams == ci.levelParams &&
            prev.type == ci.type && prev.value? == ci.value? do
          throw (IO.userError s!"Different duplicate declaration {ci.name}")
        duplicates := duplicates+1
        continue
      if let .thmInfo _ := ci then
        theorems := theorems+1
      decls := decls.insert ci.name ci
      checked := checked+1
  IO.println s!"Identical equation theorems coalesced: {duplicates}."
  let env ← importModules deps {} (trustLevel := 0)
  for name in env.header.moduleNames do
    if localName name then
      throw (IO.userError s!"Unexpected trusted module {name}")
  for (name, _) in decls do
    if env.contains name then
      throw (IO.userError s!"Already imported {name}")
  IO.println s!"Kernel replay input: {files.length} local modules, {checked} declarations, {theorems} theorems, {skipped} non-theorem unsafe or partial entries skipped."
  (← IO.getStdout).flush
  let out ← Environment.replay decls env
  for (name, _) in decls do
    unless out.contains name do
      throw (IO.userError s!"Missing checked declaration {name}")
  for name in [`Rubik.theNine,`Rubik.spectral_radius,`Rubik.lower26,`Rubik.upper27,
               `Rubik.crossing,`Rubik.lower_observation,`Rubik.upper_observation] do
    unless decls.contains name && out.contains name do
      throw (IO.userError s!"Expected result {name}")
  IO.println "Kernel replay passed. No local module was pre-imported."
