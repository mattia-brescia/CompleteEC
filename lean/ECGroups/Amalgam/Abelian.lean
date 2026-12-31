/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.Cardinality
import ECGroups.Amalgam.Red

/-!
# Abelian subgroups of amalgamated products

This file contains Lemma 3.2 of the paper: if the abelian subgroups of `G` and `L` have cardinality at most
`τ`, where `τ` is infinite, then the same is true for the abelian subgroups of `G *_K L`.

The proof in the paper distinguishes the possible actions of an abelian group on the Bass--Serre tree. Here
we count the elements of an abelian subgroup according to the length of their reduced expressions. Let `S` be
a set of pairwise commuting elements having reduced expressions of the same length `n`, which begin on the
same side and end on the same side. We prove by induction on `n` that `S` has at most `τ` elements.

* If the two sides are different, then `S` is contained in a coset of `K`.
* If the two sides are equal to `b` and `n ≥ 3`, then either `S` is contained in the union of two cosets of
  `side G L b`, or an element of `side G L b` conjugates `S` to a set of elements of length `n - 2`.
-/

open Cardinal Function

universe u

namespace ECGroups

variable {U : Type u} [Group U] {G L K : Subgroup U} {τ : Cardinal.{u}}

theorem AbBound.mono (h : AbBound τ G) (hLG : L ≤ G) : AbBound τ L :=
  fun D hD hcomm => h D (hD.trans hLG) hcomm

theorem AbBound.mono_card {τ' : Cardinal.{u}} (h : AbBound τ G) (hτ : τ ≤ τ') : AbBound τ' G :=
  fun D hD hcomm => (h D hD hcomm).trans hτ

theorem abBound_of_card_le (h : #G ≤ τ) : AbBound τ G :=
  fun _ hD _ => (mk_le_mk_of_subset hD).trans h

theorem abBound_iff :
    AbBound τ G ↔ ∀ A : Subgroup G, IsMulCommutative A → #A ≤ τ := by
  constructor
  · intro h A hA
    have hcard : #(A.map G.subtype) = #A :=
      (mk_congr (A.equivMapOfInjective G.subtype G.subtype_injective).toEquiv).symm
    rw [← hcard]
    refine h _ (Subgroup.map_subtype_le A) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact congrArg G.subtype (setLike_mul_comm (s := A) hx hy)
  · intro h D hD hcomm
    have hA : IsMulCommutative (D.subgroupOf G) :=
      .of_setLike_mul_comm fun x hx y hy => Subtype.ext (hcomm x hx y hy)
    rw [← mk_congr (Subgroup.subgroupOfEquivOfLe hD).toEquiv]
    exact h _ hA

/-- `AbBound ℵ₀ G` means that the abelian subgroups of `G` are countable. -/
theorem abBound_aleph0_iff :
    AbBound ℵ₀ G ↔ ∀ A : Subgroup G, IsMulCommutative A → Countable A := by
  simp only [abBound_iff, mk_le_aleph0_iff]

/-- A set of pairwise commuting elements of a conjugate `g G g⁻¹` of `G` has at most `τ` elements: the bound
on abelian subgroups is invariant under conjugation. -/
theorem AbBound.card_le_of_conj (h : AbBound τ G) (g : U) {S : Set U}
    (hcomm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) (hS : ∀ x ∈ S, g⁻¹ * x * g ∈ G) : #S ≤ τ := by
  have hinj : Injective fun x : U => g⁻¹ * x * g := fun x y hxy => by simpa using hxy
  have hclosure : IsMulCommutative (Subgroup.closure ((fun x : U => g⁻¹ * x * g) '' S)) := by
    refine Subgroup.isMulCommutative_closure ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ -
    have := congrArg (fun z => g⁻¹ * z * g) (hcomm x hx y hy)
    simpa [Commute, SemiconjBy, mul_assoc] using this
  rw [← mk_image_eq hinj]
  refine (mk_le_mk_of_subset Subgroup.subset_closure).trans (h _ ?_ ?_)
  · rw [Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    exact hS x hx
  · exact fun x hx y hy => setLike_mul_comm hx hy

/-- Among pairwise commuting elements, at most `τ` lie in the coset `t G` of one of them. -/
private theorem AbBound.card_coset_le (h : AbBound τ G) {S : Set U}
    (hcomm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) {t : U} (ht : t ∈ S) :
    #{s ∈ S | t⁻¹ * s ∈ G} ≤ τ := by
  rw [← mk_image_eq (mul_right_injective t⁻¹)]
  refine h.card_le_of_conj 1 ?_ ?_
  · rintro _ ⟨x, ⟨hx, -⟩, rfl⟩ _ ⟨y, ⟨hy, -⟩, rfl⟩
    have hxy : Commute x y := hcomm x hx y hy
    have hxt : Commute x t := hcomm x hx t ht
    have hyt : Commute y t := hcomm y hy t ht
    exact ((Commute.refl t).inv_inv.mul_right hyt.symm.inv_left).mul_left
      (hxt.inv_right.mul_right hxy)
  · rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
    simpa using hx

/-! ### Commuting elements with reduced expressions of the same length -/

/-- The element `x = a m e` has a reduced expression of length `n + 2` which begins with `a` and ends with
`e`, where `a` and `e` are in `side G L b`. -/
private structure Factors (G L K : Subgroup U) (b : Bool) (n : ℕ) (a m e x : U) : Prop where
  first_mem : a ∈ side G L b
  first_notMem : a ∉ K
  middle : Red G L K (!b) (!b) n m
  last_mem : e ∈ side G L b
  last_notMem : e ∉ K
  eq : x = a * m * e

/-- A reduced expression of length at least `3` which begins and ends on the side `b` can be split into its
first factor, its middle part and its last factor. -/
private theorem exists_factors {b : Bool} {n : ℕ} {x : U} (hx : Red G L K b b (n + 3) x) :
    ∃ a m e, Factors G L K b (n + 1) a m e x := by
  obtain ⟨a, ha, haK, y, hy, rfl⟩ := hx.exists_cons
  obtain ⟨e, he, heK, m, hm, rfl⟩ := hy.exists_snoc
  exact ⟨a, m, e, ha, haK, hm, he, heK, (mul_assoc a m e).symm⟩

/-- A variant of `Red.mul`, where the last side of the first expression is written as `!c`. -/
private theorem Red.mul_of_not {b c d : Bool} {m n : ℕ} {x y : U} (hx : Red G L K b (!c) m x)
    (hy : Red G L K c d n y) : Red G L K b d (m + n) (x * y) :=
  hx.mul (by rwa [Bool.not_not])

/-- Let `s = a m e` and `t = a' m' e'` be commuting elements with reduced expressions of the same length,
which begin and end on the same side `b`. If `s` and `t` are in different cosets of `side G L b`, then
`e a' ∈ K`. -/
private theorem Factors.last_mul_first_mem (h : IsAmalgam G L K) {b : Bool} {n : ℕ}
    {a m e s a' m' e' t : U} (hs : Factors G L K b n a m e s) (ht : Factors G L K b n a' m' e' t)
    (hcomm : s * t = t * s) (hst : t⁻¹ * s ∉ side G L b) : e * a' ∈ K := by
  by_contra hK
  have hG := h.le_left
  have hL := h.le_right
  have hp : Red G L K b (!b) (n + 1) (a * m) := .cons hs.first_mem hs.first_notMem hs.middle
  have hp' : Red G L K b (!b) (n + 1) (a' * m') := .cons ht.first_mem ht.first_notMem ht.middle
  have hq : Red G L K (!b) b (n + 1) (m * e) := hs.middle.mul_of_not (.single hs.last_mem hs.last_notMem)
  have hq' : Red G L K (!b) b (n + 1) (m' * e') := ht.middle.mul_of_not (.single ht.last_mem ht.last_notMem)
  -- the product `s * t` has length `2 * n + 3`
  have hr : Red G L K b b (n + 1 + 1) (e * a' * (m' * e')) :=
    .cons (mul_mem hs.last_mem ht.first_mem) hK hq'
  have hprod : Red G L K b b (n + 1 + (n + 1 + 1)) (a * m * (e * a' * (m' * e'))) := hp.mul_of_not hr
  have heq : a * m * (e * a' * (m' * e')) = a' * m' * (e' * a * (m * e)) := by
    rw [hs.eq, ht.eq] at hcomm
    simpa [mul_assoc] using hcomm
  by_cases hK' : e' * a ∈ K
  · -- the length of the product `t * s` is at most `2 * n + 2`
    have hp'' : Red G L K b (!b) (n + 1) (a' * m' * (e' * a)) := hp'.mul_right hG hL hK'
    rw [heq, ← mul_assoc] at hprod
    rcases hp''.mul_le hG hL hq with hmem | ⟨d, d', l, hl, hred⟩
    · exact h.notMem_of_red hprod hmem
    · have := (h.red_unique hprod hred).2.2
      omega
  · -- the initial segments `a * m` and `a' * m'` differ by an element of `K`
    have hr' : Red G L K b b (n + 1 + 1) (e' * a * (m * e)) :=
      .cons (mul_mem ht.last_mem hs.first_mem) hK' hq
    have hmem : (a' * m')⁻¹ * (a * m) ∈ K :=
      h.prefix_mem hp (by rwa [Bool.not_not]) hp' (by rwa [Bool.not_not]) heq
    have hts : t⁻¹ * s = e'⁻¹ * ((a' * m')⁻¹ * (a * m)) * e := by
      rw [hs.eq, ht.eq]; group
    rw [hts] at hst
    exact hst (mul_mem (mul_mem (inv_mem ht.last_mem) (le_side hG hL b hmem)) hs.last_mem)

/-- The inductive step from length `n + 1` to length `n + 3`, for expressions which begin and end on the same
side `b`. If the set `S` of commuting elements is not contained in the union of two cosets of `side G L b`,
then all the elements of `S` become shorter when we conjugate them by the first factor of one of them. -/
private theorem card_le_of_red_step (hτ : ℵ₀ ≤ τ) (h : IsAmalgam G L K) {b : Bool} {n : ℕ}
    (hb : AbBound τ (side G L b))
    (ih : ∀ S : Set U, (∀ x ∈ S, ∀ y ∈ S, x * y = y * x) →
      (∀ x ∈ S, Red G L K (!b) (!b) (n + 1) x) → #S ≤ τ)
    {S : Set U} (hcomm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x)
    (hS : ∀ x ∈ S, Red G L K b b (n + 3) x) : #S ≤ τ := by
  by_cases hcov : ∃ t₁ ∈ S, ∃ t₂ ∈ S, ∀ s ∈ S, t₁⁻¹ * s ∈ side G L b ∨ t₂⁻¹ * s ∈ side G L b
  · obtain ⟨t₁, ht₁, t₂, ht₂, hcov⟩ := hcov
    have hsub : S ⊆ {s ∈ S | t₁⁻¹ * s ∈ side G L b} ∪ {s ∈ S | t₂⁻¹ * s ∈ side G L b} :=
      fun s hs => (hcov s hs).imp (⟨hs, ·⟩) (⟨hs, ·⟩)
    exact ((mk_le_mk_of_subset hsub).trans (mk_union_le _ _)).trans
      (add_le_of_le hτ (hb.card_coset_le hcomm ht₁) (hb.card_coset_le hcomm ht₂))
  · push Not at hcov
    obtain rfl | ⟨s₀, hs₀⟩ := S.eq_empty_or_nonempty
    · simp
    choose! a m e hf using fun s (hs : s ∈ S) => exists_factors (hS s hs)
    have hlast : ∀ s ∈ S, ∀ t ∈ S, t⁻¹ * s ∉ side G L b → e s * a t ∈ K := fun s hs t ht =>
      (hf s hs).last_mul_first_mem h (hf t ht) (hcomm s hs t ht)
    -- the first factors of the elements of `S` are in the same coset of `K`
    have hfirst : ∀ s ∈ S, ∀ t ∈ S, (a s)⁻¹ * a t ∈ K := by
      intro s hs t ht
      obtain ⟨r, hr, hrs, hrt⟩ := hcov s hs t ht
      have := mul_mem (inv_mem (hlast r hr s hs hrs)) (hlast r hr t ht hrt)
      simpa [mul_assoc] using this
    have hcross : ∀ s ∈ S, e s * a s ∈ K := by
      intro s hs
      obtain ⟨r, hr, hrs, -⟩ := hcov s hs s hs
      have hsr : r⁻¹ * s ∉ side G L b := fun hmem => hrs (by simpa using inv_mem hmem)
      have := mul_mem (hlast s hs r hr hsr) (hfirst r hr s hs)
      simpa [mul_assoc] using this
    have hinj : Injective fun x : U => (a s₀)⁻¹ * x * a s₀ := fun x y hxy => by simpa using hxy
    rw [← mk_image_eq hinj]
    refine ih _ ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have := congrArg (fun z => (a s₀)⁻¹ * z * a s₀) (hcomm x hx y hy)
      simpa [mul_assoc] using this
    · rintro _ ⟨s, hs, rfl⟩
      have hk := hfirst s₀ hs₀ s hs
      have hred := (((hf s hs).middle.mul_left h.le_left h.le_right hk).mul_right h.le_left h.le_right
        (hcross s hs)).mul_right h.le_left h.le_right (inv_mem hk)
      convert hred using 1
      conv_lhs => rw [(hf s hs).eq]
      group

/-- A set of pairwise commuting elements, having reduced expressions of the same length which begin on the
same side and end on the same side, has at most `τ` elements. -/
private theorem IsAmalgam.card_le_of_red (hτ : ℵ₀ ≤ τ) (h : IsAmalgam G L K) (hG : AbBound τ G)
    (hL : AbBound τ L) (n : ℕ) : ∀ (b c : Bool) (S : Set U), (∀ x ∈ S, ∀ y ∈ S, x * y = y * x) →
      (∀ x ∈ S, Red G L K b c n x) → #S ≤ τ := by
  have hside : ∀ b, AbBound τ (side G L b) := Bool.rec hL hG
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro b c S hcomm hS
  obtain rfl | ⟨t, ht⟩ := S.eq_empty_or_nonempty
  · simp
  by_cases hbc : b = c
  · subst hbc
    obtain ⟨k, rfl⟩ := (hS t ht).eq_iff_odd.1 rfl
    obtain _ | k := k
    · refine (hside b).card_le_of_conj 1 hcomm fun x hx => ?_
      simpa using (Red.one_iff.1 (hS x hx)).2.1
    · exact card_le_of_red_step (n := 2 * k) hτ h (hside b)
        (fun S => ih (2 * k + 1) (by omega) (!b) (!b) S) hcomm hS
  · -- the products `s * t` and `t * s` are reduced, so `s` and `t` are in the same coset of `K`
    obtain rfl : c = !b := by cases b <;> cases c <;> simp_all
    have hsub : S ⊆ {s ∈ S | t⁻¹ * s ∈ side G L b} := fun s hs =>
      ⟨hs, le_side h.le_left h.le_right b <| h.prefix_mem (hS s hs) (by simpa using hS t ht) (hS t ht)
        (by simpa using hS s hs) (hcomm s hs t ht)⟩
    exact (mk_le_mk_of_subset hsub).trans ((hside b).card_coset_le hcomm ht)

/-! ### The bound for amalgamated products -/

/-- A countable union of sets of cardinality at most `τ`, where `τ` is infinite, has cardinality at most
`τ`. -/
private theorem mk_iUnion_le_of_countable {α : Type u} {ι : Type} [Countable ι] (hτ : ℵ₀ ≤ τ)
    {f : ι → Set α} (hf : ∀ i, #(f i) ≤ τ) : #(⋃ i, f i) ≤ τ := by
  have := mk_iUnion_le_lift f
  simp only [lift_uzero] at this
  refine this.trans (mul_le_of_le hτ ?_ (ciSup_le' hf))
  exact (lift_le_aleph0.2 mk_le_aleph0).trans hτ

/-- Lemma 3.2: the bound on the cardinality of abelian subgroups is preserved by amalgamated products. -/
theorem IsAmalgam.abBound (hτ : ℵ₀ ≤ τ) (h : IsAmalgam G L K) (hG : AbBound τ G) (hL : AbBound τ L) :
    AbBound τ (G ⊔ L) := by
  intro D hD hcomm
  let A : Set U := {x ∈ D | x ∈ K}
  let B : Bool × Bool × ℕ → Set U := fun i => {x ∈ D | Red G L K i.1 i.2.1 i.2.2 x}
  have hsub : (D : Set U) ⊆ A ∪ ⋃ i, B i := fun x hx =>
    (exists_red h.le_left h.le_right (hD hx)).imp (⟨hx, ·⟩) fun ⟨b, c, n, hred⟩ =>
      Set.mem_iUnion.2 ⟨(b, c, n), hx, hred⟩
  have hA : #A ≤ τ := hG.card_le_of_conj 1 (fun x hx y hy => hcomm x hx.1 y hy.1) fun x hx => by
    simpa using h.le_left hx.2
  have hB : ∀ i, #(B i) ≤ τ := fun i =>
    h.card_le_of_red hτ hG hL i.2.2 i.1 i.2.1 (B i) (fun x hx y hy => hcomm x hx.1 y hy.1)
      fun x hx => hx.2
  exact ((mk_le_mk_of_subset hsub).trans (mk_union_le _ _)).trans
    (add_le_of_le hτ hA (mk_iUnion_le_of_countable hτ hB))

end ECGroups
