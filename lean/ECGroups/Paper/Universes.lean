/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.EC.Basic
import ECGroups.Infinitary

/-!
# The universes in the definitions

The definitions of existentially closed and of `κ`-existentially closed group consider the overgroups in the
universe of the group; "every finitely generated group" means every finitely generated group in `Type`; the
conjunctions and the disjunctions of `L_{∞ω}` are indexed by the types of one universe. The following theorems
show that nothing is lost in this way.
-/

open Cardinal Function

universe u v w w'

namespace ECGroups

/-- If `G` is existentially closed, the finite systems which are solvable in an overgroup of `G` belonging to
any universe are solvable in `G`. -/
theorem def_ec_universe {G : Type u} [Group G] (hG : IsExistentiallyClosed G) {n : ℕ}
    (S : EqSystem G (Fin n)) (he : S.eqs.Finite) (hn : S.ineqs.Finite) {H : Type v} [Group H] (i : G →* H)
    (hi : Injective i) (hS : S.SolvableIn i) : S.SolvableIn (MonoidHom.id G) :=
  hG.solvable_of_overgroup S he hn i hi hS

/-- If `G` is `κ`-existentially closed, the systems of fewer than `κ` equations and inequations, in fewer than
`κ` variables, which are solvable in an overgroup of `G` belonging to any universe are solvable in `G`. -/
theorem def_kappa_ec_universe {G : Type u} [Group G] {κ : Cardinal.{u}}
    (hG : IsKappaExistentiallyClosed κ G) {X : Type u} (S : EqSystem G X) (hX : #X < κ) (he : #S.eqs < κ)
    (hn : #S.ineqs < κ) {H : Type v} [Group H] (i : G →* H) (hi : Injective i) (hS : S.SolvableIn i) :
    S.SolvableIn (MonoidHom.id G) :=
  hG.solvable_of_overgroup S hX he hn i hi hS

/-- If `M` contains a copy of every finitely generated group in `Type`, it contains a copy of every finitely
generated group belonging to any universe, and conversely. -/
theorem def_containsAllFG_universe (M : Type u) [Group M] :
    ContainsAllFG M ↔ ∀ (F : Type v) [Group F] [Group.FG F], ∃ j : F →* M, Injective j := by
  refine ⟨fun hM F _ _ => ?_, fun hM F _ _ => ?_⟩
  · have : Countable F := by
      obtain ⟨_, _, φ, hφ⟩ :=
        Group.fg_iff_exists_freeGroup_hom_surjective_finite.1 (inferInstance : Group.FG F)
      exact hφ.countable
    let e : Shrink.{0} F ≃* F := Shrink.mulEquiv
    have : Group.FG (Shrink.{0} F) := Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
    obtain ⟨j, hj⟩ := hM (Shrink.{0} F)
    exact ⟨j.comp e.symm.toMonoidHom, hj.comp e.symm.injective⟩
  · let e : ULift.{v} F ≃* F := MulEquiv.ulift
    have : Group.FG (ULift.{v} F) := Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
    obtain ⟨j, hj⟩ := hM (ULift.{v} F)
    exact ⟨j.comp e.symm.toMonoidHom, hj.comp e.symm.injective⟩

/-- If `G` and `H` satisfy the same sentences of `L_{∞ω}`, where the conjunctions and the disjunctions may be
indexed by the elements of `G` and of `H`, then they satisfy the same sentences whose conjunctions and
disjunctions are indexed by the types of any universe. -/
theorem def_infEquiv_universe {G : Type u} [Group G] {H : Type v} [Group H]
    (h : InfEquiv.{u, v, max u v w} G H) : InfEquiv.{u, v, w'} G H :=
  h.of_max

end ECGroups
