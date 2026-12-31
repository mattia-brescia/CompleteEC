/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.Admissible
import ECGroups.Amalgam.Abelian
import ECGroups.Amalgam.Exists
import ECGroups.Amalgam.FirstEdge
import ECGroups.Amalgam.Presentation
import ECGroups.Amalgam.Red
import ECGroups.Ambient
import ECGroups.Cardinality
import ECGroups.Construction.Chain
import ECGroups.Construction.ECExtension
import ECGroups.Construction.Existence
import ECGroups.Construction.Master
import ECGroups.Construction.Steps
import ECGroups.Criterion
import ECGroups.Defs
import ECGroups.EC.Automorphisms
import ECGroups.EC.Basic
import ECGroups.EC.Necessity
import ECGroups.EC.Tasks
import ECGroups.Free.FreeOver
import ECGroups.Free.PairNormalForm
import ECGroups.Free.Tower
import ECGroups.Infinitary
import ECGroups.Internal
import ECGroups.Paper.Introduction
import ECGroups.Paper.Main
import ECGroups.Paper.Section2
import ECGroups.Paper.Section3
import ECGroups.Paper.Section4
import ECGroups.Paper.Section5
import ECGroups.Paper.Universes
import ECGroups.Prelude
import ECGroups.Rigidity.GenericEscape
import ECGroups.Rigidity.RigidFamily
import ECGroups.Rigidity.Separation
import ECGroups.SetTheory.CardinalArith
import ECGroups.SetTheory.Transfinite

/-!
# Complete existentially closed groups at successor cardinals

A formalization of M. Brescia, *Complete existentially closed groups at successor cardinals*
(arXiv:2612.00501). The main theorems are in `ECGroups.Paper.Main`. This file imports all the modules of the
library.
-/
