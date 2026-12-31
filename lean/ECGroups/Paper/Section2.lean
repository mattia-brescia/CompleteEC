/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.EC.Necessity
import ECGroups.Admissible

/-!
# Section 2 of the paper

Proposition 2.2, two remarks on existentially closed groups, and the elementary properties of the relations
`≤ₛₘ` and `≤ₜᵣ`.
-/

open Cardinal Function Order

universe u

namespace ECGroups

/-- Every `κ`-existentially closed group is existentially closed. -/
theorem sec2_isExistentiallyClosed (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (G : Type u) [Group G]
    (hG : IsKappaExistentiallyClosed κ G) : IsExistentiallyClosed G :=
  hG.isExistentiallyClosed hκ

/-- Every existentially closed group has trivial center. -/
theorem sec2_center_eq_bot (G : Type u) [Group G] (hG : IsExistentiallyClosed G) : Subgroup.center G = ⊥ :=
  hG.center_eq_bot

/-- **Proposition 2.2** (`prop:necessity`). Let `κ` be an infinite cardinal and let `G` be a `κ`-existentially
closed group of infinite cardinality `λ`. Then `λ ^< κ = λ`. -/
theorem prop_necessity (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (G : Type u) [Group G] [Infinite G]
    (hG : IsKappaExistentiallyClosed κ G) : #G ^< κ = #G :=
  hG.powerlt_eq hκ

variable {U : Type u} [Group U] {G H P B : Subgroup U}

/-- The relation `≤ₛₘ` is transitive. -/
theorem SmLE.trans (h₁ : G ≤ₛₘ H) (h₂ : H ≤ₛₘ P) : G ≤ₛₘ P :=
  ⟨h₁.1.trans h₂.1, fun X hX hXP => h₁.2 X hX (h₂.2 X (hX.trans h₁.1) hXP)⟩

/-- If `G ≤ₛₘ F i` for every member of a nonempty directed family of subgroups (for instance, of a chain),
then `G ≤ₛₘ ⋃ F i`: every finitely generated subgroup of the union is contained in some `F i`. -/
theorem SmLE.iSup {ι : Type*} [Nonempty ι] {F : ι → Subgroup U} (hF : Directed (· ≤ ·) F)
    (h : ∀ i, G ≤ₛₘ F i) : G ≤ₛₘ ⨆ i, F i := by
  refine ⟨(h (Classical.arbitrary ι)).1.trans (le_iSup F _), fun X hX ⟨Q, hQ, hQfg, hXQ⟩ => ?_⟩
  obtain ⟨Y, rfl⟩ := Subgroup.isMulFG_iff.1 hQfg
  have hY : (Y : Set U) ⊆ ⋃ i, (F i : Set U) := by
    rw [← Subgroup.coe_iSup_of_directed hF]
    exact Subgroup.subset_closure.trans hQ
  obtain ⟨i, hi⟩ :=
    Directed.exists_mem_subset_of_finset_subset_biUnion (f := fun i => (F i : Set U)) hF hY
  exact (h i).2 X hX ⟨_, (Subgroup.closure_le _).2 hi, hQfg, hXQ⟩

/-- If `G ≤ₛₘ F α` for every member of an increasing chain `(F α)_{α < δ}`, with `δ ≠ 0`, then
`G ≤ₛₘ ⋃ F α`. -/
theorem SmLE.chainUnion {δ : Ordinal.{u}} (hδ : δ ≠ 0) {F : Ordinal.{u} → Subgroup U}
    (hF : ∀ α β, α ≤ β → β < δ → F α ≤ F β) (h : ∀ α < δ, G ≤ₛₘ F α) :
    G ≤ₛₘ chainUnion δ F := by
  have : Nonempty (Set.Iio δ) := ⟨⟨0, pos_iff_ne_zero.2 hδ⟩⟩
  exact SmLE.iSup (fun α β => ⟨max α β, hF _ _ (le_max_left α β) (max α β).2,
    hF _ _ (le_max_right α β) (max α β).2⟩) fun α => h α α.2

/-- If `G` is a retract of `H`, then `G ≤ₛₘ H`. -/
theorem SmLE.of_retract (hGH : G ≤ H) (r : H →* H) (hr : ∀ x, (r x : U) ∈ G)
    (hr' : ∀ x : H, (x : U) ∈ G → r x = x) : G ≤ₛₘ H := by
  refine ⟨hGH, fun X hX ⟨Q, hQ, hQfg, hXQ⟩ => ?_⟩
  -- the image of `Q` under the retraction
  refine ⟨(H.subtype.comp (r.comp (Subgroup.inclusion hQ))).range, ?_, ?_, fun x hx => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hr _
  · infer_instance
  · exact ⟨⟨x, hXQ hx⟩, congrArg Subtype.val (hr' ⟨x, hQ (hXQ hx)⟩ (hX hx))⟩

/-- If `B ≤ₜᵣ H`, then `N_H(B) = B`. -/
theorem TrLE.normalizer_eq (h : B ≤ₜᵣ H) : H ⊓ Subgroup.normalizer (B : Set U) = B :=
  le_antisymm
    (fun x hx => h.2 x hx.1 fun b hb => (Subgroup.mem_normalizer_iff''.1 hx.2 b).1 hb)
    (le_inf h.1 Subgroup.le_normalizer)

/-- If `B ≤ₜᵣ H`, then `C_H(B) = Z(B)`. -/
theorem TrLE.centralizer_eq (h : B ≤ₜᵣ H) :
    H ⊓ Subgroup.centralizer (B : Set U) = B ⊓ Subgroup.centralizer (B : Set U) := by
  refine le_antisymm (le_inf (fun x hx => h.2 x hx.1 fun b hb => ?_) inf_le_right)
    (inf_le_inf_right _ h.1)
  have : b * x = x * b := Subgroup.mem_centralizer_iff.1 hx.2 b hb
  rwa [mul_assoc, this, inv_mul_cancel_left]

end ECGroups
