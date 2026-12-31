/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups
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
# The theorems which are given to the proof checkers

    lake env lean Audit/Theorems.lean

prints the names of the public theorems of the modules `ECGroups.*` and `Tests.*`, one on each line.
`scripts/check_proofs.sh` gives them, with everything on which they depend, to the proof checkers. Written by
`scripts/generate.py`.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    if m.getRoot ∈ [`ECGroups, `Tests] then
      for n in data.constNames do
        if (env.find? n matches some (.thmInfo _)) && !n.isInternalDetail && !isPrivateName n then
          IO.println n
