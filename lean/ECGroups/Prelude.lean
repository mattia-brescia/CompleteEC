/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
module

public import Mathlib.Tactic
public import Mathlib.GroupTheory.PushoutI
public import Mathlib.GroupTheory.HNNExtension
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.FreeGroup.Center
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Group.End
public import Mathlib.ModelTheory.Semantics
public import Mathlib.Order.IsNormal
public import Mathlib.Order.Zorn
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Cofinality.Enum
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.Cardinal.CountableCover
public import Mathlib.SetTheory.Cardinal.Embedding
public import Mathlib.SetTheory.Cardinal.Finsupp
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.SetTheory.Cardinal.Pigeonhole
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.SetTheory.Ordinal.Enum
public import Mathlib.SetTheory.Ordinal.Family
public import Mathlib.SetTheory.Ordinal.FixedPoint
public import Mathlib.SetTheory.Ordinal.FundamentalSequence
public import Mathlib.SetTheory.Ordinal.Principal

/-!
# Mathlib imports shared by the whole development

Importing this list instead of the whole of Mathlib keeps the compilation of a single file fast. This file
is a `module` only because Lake warns about modules of Mathlib imported by files which are not; the other
files of the library are ordinary ones, so that all the proofs are visible to the tools which check them.
-/
