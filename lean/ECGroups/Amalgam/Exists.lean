/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.Amalgam.Red
import ECGroups.Cardinality

/-!
# Existence of amalgamated products

The amalgamated product of two groups is constructed in Mathlib as `Monoid.PushoutI`.  Here we show that it
is an amalgamated product in the sense of `IsAmalgam`, which concerns the subgroups of a given group.
-/

open Cardinal Function

universe u

namespace ECGroups

section Pushout

/-- The inclusions of `K` in `G` and in `L`, as a family of homomorphisms. -/
private abbrev inclusions {U : Type u} [Group U] {G L K : Subgroup U} (hG : K ≤ G) (hL : K ≤ L)
    (c : Bool) : K →* side G L c :=
  Subgroup.inclusion (le_side hG hL c)

/-- If the canonical homomorphism to `U` from the amalgamated product of `G` and `L` over `K` has a left
inverse, then `⟨G, L⟩ = G *_K L`. -/
private theorem isAmalgam_of_leftInverse {U : Type u} [Group U] {G L K : Subgroup U} (hG : K ≤ G)
    (hL : K ≤ L) (Ψ : U →* Monoid.PushoutI (inclusions hG hL))
    (hΨ : ∀ (c : Bool) (x : side G L c), Ψ x = Monoid.PushoutI.of (φ := inclusions hG hL) c x) :
    IsAmalgam G L K := by
  have h : Ψ.comp (amalgamHom hG hL) = MonoidHom.id _ := by
    refine Monoid.PushoutI.hom_ext_nonempty fun c => MonoidHom.ext fun x => ?_
    have hx : amalgamHom hG hL (Monoid.PushoutI.of (φ := inclusions hG hL) c x) = x :=
      Monoid.PushoutI.lift_of (φ := inclusions hG hL) (fun c => (side G L c).subtype) K.subtype _ x
    exact (congrArg Ψ hx).trans (hΨ c x)
  refine ⟨hG, hL, Injective.of_comp (f := Ψ) ?_⟩
  rw [← MonoidHom.coe_comp, h]
  exact injective_id

variable {G L K : Type u} [Group G] [Group L] [Group K]

/-- The family consisting of the two groups `G` (for `true`) and `L` (for `false`). -/
private def Factor (G L : Type u) : Bool → Type u
  | true => G
  | false => L

private instance factorGroup : ∀ c, Group (Factor G L c)
  | true => inferInstanceAs (Group G)
  | false => inferInstanceAs (Group L)

/-- The family consisting of the two homomorphisms `i : K → G` and `j : K → L`. -/
private def factorHom (i : K →* G) (j : K →* L) : ∀ c, K →* Factor G L c
  | true => i
  | false => j

private theorem factorHom_injective {i : K →* G} {j : K →* L} (hi : Injective i) (hj : Injective j) :
    ∀ c, Injective (factorHom i j c)
  | true => hi
  | false => hj

end Pushout

/-- Two groups `G` and `L` with a common subgroup `K` embed in a group `P` in such a way that
`P = G *_K L`. -/
theorem exists_isAmalgam {G L K : Type u} [Group G] [Group L] [Group K] {i : K →* G} {j : K →* L}
    (hi : Injective i) (hj : Injective j) :
    ∃ (P : Type u) (_ : Group P) (a : G →* P) (b : L →* P), Injective a ∧ Injective b ∧
      (∀ k, a (i k) = b (j k)) ∧ IsAmalgam a.range b.range (a.comp i).range ∧
      a.range ⊔ b.range = ⊤ := by
  let φ := factorHom i j
  let a : G →* Monoid.PushoutI φ := Monoid.PushoutI.of (φ := φ) true
  let b : L →* Monoid.PushoutI φ := Monoid.PushoutI.of (φ := φ) false
  have ha : Injective a := Monoid.PushoutI.of_injective (factorHom_injective hi hj) true
  have hb : Injective b := Monoid.PushoutI.of_injective (factorHom_injective hi hj) false
  have hai (k : K) : a (i k) = Monoid.PushoutI.base φ k := Monoid.PushoutI.of_apply_eq_base φ true k
  have hbj (k : K) : b (j k) = Monoid.PushoutI.base φ k := Monoid.PushoutI.of_apply_eq_base φ false k
  have hab (k : K) : a (i k) = b (j k) := (hai k).trans (hbj k).symm
  have hG : (a.comp i).range ≤ a.range := by
    rintro _ ⟨k, rfl⟩
    exact ⟨i k, rfl⟩
  have hL : (a.comp i).range ≤ b.range := by
    rintro _ ⟨k, rfl⟩
    exact ⟨j k, (hab k).symm⟩
  -- the homomorphism to the pushout of the ranges which is the left inverse of the canonical one
  let φ' := inclusions hG hL
  let ψ : ∀ c, Factor G L c →* Monoid.PushoutI φ'
    | true => (Monoid.PushoutI.of (φ := φ') true).comp a.rangeRestrict
    | false => (Monoid.PushoutI.of (φ := φ') false).comp b.rangeRestrict
  have hψ (c : Bool) : (ψ c).comp (φ c) = (Monoid.PushoutI.base φ').comp (a.comp i).rangeRestrict := by
    refine MonoidHom.ext fun k => ?_
    have h := fun c => Monoid.PushoutI.of_apply_eq_base φ' c ((a.comp i).rangeRestrict k)
    cases c with
    | true => exact h true
    | false => exact (congrArg _ (Subtype.ext (hab k).symm)).trans (h false)
  refine ⟨Monoid.PushoutI φ, inferInstance, a, b, ha, hb, hab,
    isAmalgam_of_leftInverse hG hL (Monoid.PushoutI.lift ψ _ hψ) ?_, ?_⟩
  · rintro (_ | _) ⟨_, g, rfl⟩
    · exact Monoid.PushoutI.lift_of ψ _ hψ (i := false) g
    · exact Monoid.PushoutI.lift_of ψ _ hψ (i := true) g
  · refine eq_top_iff.2 fun x _ => ?_
    induction x using Monoid.PushoutI.induction_on with
    | of c g =>
      cases c with
      | true => exact Subgroup.mem_sup_left ⟨g, rfl⟩
      | false => exact Subgroup.mem_sup_right ⟨g, rfl⟩
    | base k => exact Subgroup.mem_sup_left ⟨i k, hai k⟩
    | mul x y hx hy => exact mul_mem (hx trivial) (hy trivial)

/-- The amalgamated product of two groups of cardinality at most `θ` has cardinality at most `θ`. -/
theorem card_le_of_range_sup_range {G L P : Type u} [Group G] [Group L] [Group P] {θ : Cardinal.{u}}
    (hθ : ℵ₀ ≤ θ) {a : G →* P} {b : L →* P} (h : a.range ⊔ b.range = ⊤) (hG : #G ≤ θ) (hL : #L ≤ θ) :
    #P ≤ θ := by
  have hP : #P = #(a.range ⊔ b.range : Subgroup P) := by
    rw [h]
    exact (Cardinal.mk_congr Subgroup.topEquiv.toEquiv).symm
  rw [hP]
  exact (mk_sup_le _ _).trans <|
    max_le hθ (max_le (mk_range_le.trans hG) (mk_range_le.trans hL))

end ECGroups
