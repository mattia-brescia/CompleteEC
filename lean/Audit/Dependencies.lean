/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups
import Lean

/-!
# Dependencies between the results

Used by `scripts/dependencies.py`, which replaces the list of names `targets`. For every target the program follows
the constants which occur in its statement and in its proof, through all the other declarations of the library, and
stops at the first ones which are targets: these are its direct dependencies.
-/

open Lean Elab Command

namespace Audit.Dependencies

/-- The nodes of the graph. -/
def targets : List Name := [/- TARGETS -/]

run_cmd do
  let env ← getEnv
  let nodes : NameSet := .ofList targets
  let own (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some i => (`ECGroups).isPrefixOf env.header.moduleNames[i]!
    | none => false
  for t in targets do
    let some info := env.find? t | throwError "{t} does not exist"
    let some r ← liftCoreM (findDeclarationRanges? t) | throwError "{t} has no position"
    let some i := env.getModuleIdxFor? t | throwError "{t} is not imported"
    IO.println s!"@node {t} {env.header.moduleNames[i]!} {r.selectionRange.pos.line}"
    let direct (info : ConstantInfo) : Array Name :=
      info.type.getUsedConstants ++ ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
    let mut seen : NameSet := NameSet.empty.insert t
    let mut todo := direct info
    while h : todo.size > 0 do
      let n := todo.back
      todo := todo.pop
      if seen.contains n || !own n then continue
      seen := seen.insert n
      if nodes.contains n then
        IO.println s!"@edge {t} {n}"
      else if let some info := env.find? n then
        todo := todo ++ direct info

end Audit.Dependencies
