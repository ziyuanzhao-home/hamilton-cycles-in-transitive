import Lean
import Lean.Replay

/-!
Follow the constants mentioned in the kernel terms of the main
theorem. This is an additional check, separate from the declarations
it inspects. The program neither modifies files nor uses the cached
list of axioms attached to imported theorems.

Run with lake env lean --run DependencyAudit.lean. For a tab-separated
list of references between project modules for all seven results, append --edges.
With --replay, take all seven public conclusions together and recheck
the resulting declarations in an initially empty kernel environment.
-/

open Lean

private def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i]!
  | none => .anonymous

private def inProof (m : Name) : Bool :=
  let s := m.toString
  s.startsWith "VTHam" || s.startsWith "Chvatal" ||
    s.startsWith "VTCommon" || s.startsWith "V49"

private def conclusions := #[
  "VTHam.prescribed_cycles".toName, "VTHam.prescribed_ends".toName,
  "VTHam.hamilton_cycle".toName, "VTHam.isHamiltonian".toName,
  "VTHam.theoremB".toName, "VTHam.hamilton_cycles_and_paths".toName,
  "VTHam.prescribed_matching".toName]

private def recheck (kernel : Kernel.Environment) (names : NameSet) : IO Unit := do
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for n in names do
    let some ci := kernel.find? n | throw <| IO.userError s!"Unknown declaration {n}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"Cannot replay {n}"
    decls := decls.insert n ci
  let clean ← (← mkEmptyEnvironment).toKernelEnv.replay decls
  for (n,ci) in decls do
    let some checked := clean.find? n | throw <| IO.userError s!"Missing after replay: {n}"
    unless checked.type == ci.type && checked.levelParams == ci.levelParams do
      throw <| IO.userError s!"Type changed during replay: {n}"
  for n in conclusions do
    unless clean.find? n |>.any (fun c => c.isTheorem) do
      throw <| IO.userError s!"Expected a theorem: {n}"
    IO.println s!"Checked {n}"

private def visit (env : Environment) (edges replay : Bool) : IO Unit := do
  let mut visited : NameSet := {}
  let mut axioms : NameSet := {}
  let mut missing : NameSet := {}
  let mut localCount := 0
  let mut toolCount := 0
  let mut cfsCount := 0
  let mut used : NameSet := {}
  let mut toolModules : NameSet := {}
  let mut cfsModules : NameSet := {}
  let mut stack := if replay || edges then conclusions else #[conclusions[0]!]
  let kernel := env.toKernelEnv
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some ci := kernel.find? n | do
      missing := missing.insert n
      continue
    if replay then
      if let .inductInfo info := ci then
        for m in info.all do
          if !visited.contains m then stack := stack.push m
    let src := moduleOf env n
    let localTerm := inProof src
    if localTerm then
      let text := src.toString
      if text.startsWith "VTHam" then
        localCount := localCount + 1
        used := used.insert src
      else if text.startsWith "VTCommon" then
        toolCount := toolCount + 1
        toolModules := toolModules.insert src
      else
        cfsCount := cfsCount + 1
        cfsModules := cfsModules.insert src
    if let .axiomInfo _ := ci then axioms := axioms.insert n
    for b in ci.getUsedConstantsAsSet do
      if !visited.contains b then stack := stack.push b
      if edges && localTerm then
        let dest := moduleOf env b
        if inProof dest && src != dest then
          IO.println s!"{src}\t{n}\t{dest}\t{b}"
  let target := if replay || edges then "All seven conclusions" else toString conclusions[0]!
  IO.println s!"{target}: {visited.toArray.size} reachable declarations"
  IO.println s!"VTHam: {localCount} declarations in {used.toArray.size} modules"
  IO.println s!"CFS: {cfsCount} declarations in {cfsModules.toArray.size} modules"
  IO.println s!"VTCommon: {toolCount} declarations in {toolModules.toArray.qsort Name.lt}"
  IO.println s!"Axioms: {axioms.toArray.qsort Name.lt}"
  IO.println s!"Missing: {missing.toArray.qsort Name.lt}"
  let expect := [Name.mkSimple "propext","Classical.choice".toName,"Quot.sound".toName]
  unless missing.isEmpty && axioms.toArray.size == 3 && expect.all (axioms.contains ·) do
    throw <| IO.userError "Unexpected dependencies"
  if replay then recheck kernel visited

def main (args : List String) : IO Unit := do
  unless args == [] || args == ["--edges"] || args == ["--replay"] do
    throw <| IO.userError "Usage: lean --run DependencyAudit.lean [--edges | --replay]"
  initSearchPath (← findSysroot)
  let env ← Lean.importModules #[{module := "VTHam".toName}] {}
  visit env (args == ["--edges"]) (args == ["--replay"])
