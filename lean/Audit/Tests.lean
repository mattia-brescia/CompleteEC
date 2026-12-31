/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import Tests.Amalgam
import Tests.CentralizerExtension
import Tests.Chains
import Tests.CompleteGroups
import Tests.ECExtension
import Tests.ExistentiallyClosed
import Tests.FreeExtension
import Tests.Infinitary
import Tests.MainTheorems
import Tests.Relations
import Tests.Rigidity
import Lean

/-!
# Axioms of the tests

    lake env lean Audit/Tests.lean

fails if a theorem of the modules `Tests.*` depends on an axiom other than `propext`, `Classical.choice`,
`Quot.sound`. Written by `scripts/generate.py`.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut theorems := 0
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if m.getRoot == `Tests then
      for n in data.constNames do
        if env.find? n matches some (.thmInfo _) then
          theorems := theorems + 1
          for a in ← collectAxioms n do
            unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do throwError "{n} depends on the axiom {a}"
  logInfo m!"{theorems} theorems in the tests: no axiom besides the three standard ones."
