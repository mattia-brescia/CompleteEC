/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.Internal

/-!
# Transfinite recursion and bookkeeping

* `exists_transfinite_seq`: a sequence can be constructed by transfinite recursion as soon as every partial
  sequence satisfying the requirements can be continued by one more term. All the recursive constructions of
  this development are applications of this lemma.
* `exists_injective_gt`: Lemma 5.2 of the paper.
* `exists_bookkeeping`: the enumeration of the requirements which arise during a construction.
-/

open Cardinal Function Order

universe u v w

namespace ECGroups

/-- Transfinite recursion with choices.  The requirement `I i s` on the sequence `s` at the stage `i` depends
only on the terms `s j` with `j ≤ i`; if the requirements are satisfied at all stages `j < i`, then the term
at the stage `i` can be chosen in such a way that the requirement at `i` is satisfied. Then there is a
sequence satisfying all the requirements. -/
theorem exists_transfinite_seq {ι : Type v} [LinearOrder ι] [WellFoundedLT ι] {A : Type w} [Nonempty A]
    (I : ι → (ι → A) → Prop) (hloc : ∀ i s t, (∀ j ≤ i, s j = t j) → I i s → I i t)
    (hstep : ∀ i s, (∀ j < i, I j s) → ∃ a, I i (update s i a)) : ∃ s, ∀ i, I i s := by
  classical
  let d : A := Classical.arbitrary A
  -- the term at the stage `i`, chosen as a function of the partial sequence `s`
  let next : ι → (ι → A) → A := fun i s => if h : ∃ a, I i (update s i a) then h.choose else d
  have hnext : ∀ i s, (∃ a, I i (update s i a)) → I i (update s i (next i s)) := by
    intro i s h
    simp only [next, dite_eq_left h]
    exact h.choose_spec
  let s : ι → A := WellFoundedLT.fix fun i prev => next i fun j => if h : j < i then prev j h else d
  have hs : ∀ i, s i = next i fun j => if j < i then s j else d := by
    intro i
    simpa only [dite_eq_ite] using WellFoundedLT.fix_eq
      (fun i (prev : ∀ j, j < i → A) => next i fun j => if h : j < i then prev j h else d) i
  refine ⟨s, fun i => ?_⟩
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have h₁ : ∀ j < i, I j fun j => if j < i then s j else d := fun j hj =>
      hloc j s _ (fun k hk => (ite_eq_left (hk.trans_lt hj)).symm) (ih j hj)
    have h₂ := hnext i _ (hstep i _ h₁)
    rw [← hs i] at h₂
    refine hloc i _ s (fun j hj => ?_) h₂
    rcases hj.eq_or_lt with rfl | hj
    · simp
    · rw [update_of_ne hj.ne, ite_eq_left hj]

/-- Lemma 5.2 for an arbitrary infinite cardinal `θ`, not necessarily a successor or regular. -/
private theorem exists_injective_gt_ord {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) {R : Type u} (hR : #R ≤ θ)
    (γ : R → Ordinal.{u}) (hγ : ∀ r, γ r < θ.ord) :
    ∃ s : R → Ordinal.{u}, Injective s ∧ ∀ r, γ r < s r ∧ s r < θ.ord := by
  classical
  obtain ⟨_, _, hord⟩ := exists_ord_eq_type_lt R
  obtain ⟨s, hs⟩ := exists_transfinite_seq (ι := R) (A := Ordinal.{u})
    (fun r s => (γ r < s r ∧ s r < θ.ord) ∧ ∀ q < r, s q ≠ s r)
    (fun r s t hst h => by
      rw [← hst r le_rfl]
      exact ⟨h.1, fun q hq => hst q hq.le ▸ h.2 q hq⟩)
    (fun r s _ => by
      -- fewer than `θ` ordinals have been used, while there are `θ` ordinals between `γ r` and `θ.ord`
      obtain ⟨a, ha, has⟩ : ∃ a < θ.ord, γ r + 1 + a ∉ s '' Set.Iio r := by
        by_contra! hcon
        have h₁ : #(Set.Iio θ.ord) ≤ #(s '' Set.Iio r) :=
          mk_le_of_injective (f := fun a => (⟨γ r + 1 + a, hcon a a.2⟩ : s '' Set.Iio r))
            fun a b hab => Subtype.ext (add_left_cancel (congrArg Subtype.val hab))
        have h₂ : #(s '' Set.Iio r) ≤ Cardinal.lift.{u + 1} #(Set.Iio r) :=
          (lift_id'.{u, u + 1} _).ge.trans mk_image_le_lift
        rw [Ordinal.cardinalMk_Iio, card_ord] at h₁
        have h₃ := lift_le.1 (h₁.trans h₂)
        exact absurd (h₃.trans_lt (mk_Iio_lt r hord)) hR.not_gt
      have hlt : γ r + 1 + a < θ.ord :=
        Ordinal.isPrincipal_add_ord hθ ((Cardinal.isSuccLimit_ord hθ).add_one_lt (hγ r)) ha
      refine ⟨γ r + 1 + a, ⟨?_, ?_⟩, fun q hq => ?_⟩
      · rw [update_self]
        exact (lt_add_one _).trans_le le_self_add
      · rwa [update_self]
      · rw [update_self, update_of_ne hq.ne]
        exact fun h => has ⟨q, hq, h⟩)
  refine ⟨s, fun p q hpq => ?_, fun r => (hs r).1⟩
  rcases lt_trichotomy p q with h | h | h
  · exact absurd hpq ((hs q).2 p h)
  · exact h
  · exact absurd hpq.symm ((hs p).2 q h)

/-- Lemma 5.2: if `|R| ≤ χ⁺` and `γ : R → χ⁺`, there is an injective map `s : R → χ⁺` with
`γ r < s r` for every `r`. -/
theorem exists_injective_gt {χ : Cardinal.{u}} (hχ : ℵ₀ ≤ χ) {R : Type u} (hR : #R ≤ succ χ)
    (γ : R → Ordinal.{u}) (hγ : ∀ r, γ r < (succ χ).ord) :
    ∃ s : R → Ordinal.{u}, Injective s ∧ ∀ r, γ r < s r ∧ s r < (succ χ).ord :=
  exists_injective_gt_ord (hχ.trans (le_succ χ)) hR γ hγ

/-- Bookkeeping for chains of length `θ`, where `θ` is any infinite cardinal: every requirement `(α, r)` is
dealt with at arbitrarily large stages `σ < θ`. -/
private theorem exists_bookkeeping_cofinal {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) {R : Type u} [Nonempty R]
    (hR : #R ≤ θ) :
    ∃ a : Ordinal.{u} → Ordinal.{u} × R, (∀ σ, (a σ).1 ≤ σ) ∧
      ∀ α < θ.ord, ∀ r : R, ∀ β < θ.ord, ∃ σ, β ≤ σ ∧ σ < θ.ord ∧ a σ = (α, r) := by
  classical
  -- the triples `(α, r, β)`; the ordinals below `θ` are represented by the elements of a type in `Type u`
  let T : Type u := θ.ord.ToType × R × θ.ord.ToType
  let o : θ.ord.ToType → Ordinal.{u} := fun x => (Ordinal.ToType.mk.symm x : Set.Iio θ.ord)
  have ho : ∀ x, o x < θ.ord := fun x => (Ordinal.ToType.mk.symm x).2
  have hT : #T ≤ θ := by
    have h : #θ.ord.ToType = θ := mk_ord_toType θ
    simp only [T, mk_prod, lift_id, h]
    calc θ * (#R * θ) ≤ θ * (θ * θ) := by gcongr
      _ = θ := by rw [mul_eq_self hθ, mul_eq_self hθ]
  obtain ⟨s, hs, hsγ⟩ := exists_injective_gt_ord hθ hT (fun t => max (o t.1) (o t.2.2))
    fun t => max_lt (ho _) (ho _)
  refine ⟨fun σ => if h : ∃ t, s t = σ then (o h.choose.1, h.choose.2.1) else (0, Classical.arbitrary R),
    fun σ => ?_, fun α hα r β hβ => ?_⟩
  · by_cases h : ∃ t, s t = σ
    · simp only [dite_eq_left h]
      calc o h.choose.1 ≤ max (o h.choose.1) (o h.choose.2.2) := le_max_left _ _
        _ ≤ s h.choose := (hsγ _).1.le
        _ = σ := h.choose_spec
    · simp only [dite_eq_right h, zero_le]
  · let t : T := (Ordinal.ToType.mk ⟨α, hα⟩, r, Ordinal.ToType.mk ⟨β, hβ⟩)
    have h : ∃ t', s t' = s t := ⟨t, rfl⟩
    have ht : h.choose = t := hs h.choose_spec
    refine ⟨s t, ?_, (hsγ t).2, ?_⟩
    · have hβt : o t.2.2 = β := by simp [o, t]
      calc β = o t.2.2 := hβt.symm
        _ ≤ max (o t.1) (o t.2.2) := le_max_right _ _
        _ ≤ s t := (hsγ t).1.le
    · simp only [dite_eq_left h, ht]
      simp [o, t]

/-- Bookkeeping, for chains of length `θ⁺`.  Suppose that at each stage `α < θ⁺` there arise at most `θ⁺`
requirements, indexed by the elements of `R`. Then the stages can be used to deal with all the requirements,
in such a way that at the stage `σ` we deal with a requirement which arose at a stage `α ≤ σ`. -/
theorem exists_bookkeeping {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) {R : Type u} [Nonempty R]
    (hR : #R ≤ succ θ) :
    ∃ a : Ordinal.{u} → Ordinal.{u} × R, (∀ σ, (a σ).1 ≤ σ) ∧
      ∀ α < (succ θ).ord, ∀ r : R, ∀ β < (succ θ).ord, ∃ σ, β ≤ σ ∧ σ < (succ θ).ord ∧ a σ = (α, r) :=
  exists_bookkeeping_cofinal (hθ.trans (le_succ θ)) hR

/-- Bookkeeping, for chains of length `θ`, where `θ` is an infinite cardinal, not necessarily regular. -/
theorem exists_bookkeeping_ord {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) {R : Type u} [Nonempty R]
    (hR : #R ≤ θ) :
    ∃ a : Ordinal.{u} → Ordinal.{u} × R, (∀ σ, (a σ).1 ≤ σ) ∧
      ∀ α < θ.ord, ∀ r : R, ∃ σ, α ≤ σ ∧ σ < θ.ord ∧ a σ = (α, r) := by
  obtain ⟨a, ha, h⟩ := exists_bookkeeping_cofinal hθ hR
  exact ⟨a, ha, fun α hα r => h α hα r α hα⟩

/-! ### Ordinals below a successor cardinal -/

theorem card_le_of_lt_ord_succ {θ : Cardinal.{u}} {α : Ordinal.{u}} (hα : α < (succ θ).ord) :
    α.card ≤ θ :=
  Ordinal.card_le_iff.2 hα

theorem isSuccLimit_ord {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) : IsSuccLimit θ.ord :=
  Cardinal.isSuccLimit_ord hθ

theorem cof_ord_succ {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) : (succ θ).ord.cof = succ θ :=
  (isRegular_succ hθ).cof_ord

theorem ord_le_of_card_le {θ : Cardinal.{u}} {α : Ordinal.{u}} (hα : α.card < θ) : α < θ.ord :=
  lt_ord.2 hα

/-- An ordinal of infinite cofinality is a limit ordinal. -/
theorem isSuccLimit_of_aleph0_le_cof {α : Ordinal.{u}} (h : ℵ₀ ≤ α.cof) : IsSuccLimit α :=
  Ordinal.one_lt_cof_iff.1 (Ordinal.aleph0_le_cof_iff.1 h)

/-- The set of the subgroups `F β`, for `β ≤ α < θ⁺`, has at most `θ` elements. -/
theorem mk_image_Iic_le {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) {α : Ordinal.{u}} (hα : α < (succ θ).ord)
    {S : Type u} (F : Ordinal.{u} → S) : #(F '' Set.Iic α) ≤ θ := by
  have h₁ : (succ α).card ≤ θ :=
    card_le_of_lt_ord_succ ((isSuccLimit_ord (hθ.trans (le_succ θ))).succ_lt hα)
  rw [← Set.Iio_succ_eq_Iic, ← lift_le.{u + 1}]
  refine mk_image_le_lift.trans ?_
  rw [Ordinal.cardinalMk_Iio, lift_id'.{u, u + 1}]
  exact lift_le.2 h₁

end ECGroups
