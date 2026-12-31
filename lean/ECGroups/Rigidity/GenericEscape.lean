/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.Free.PairNormalForm

/-!
# Lemma 4.3 of the paper

Let `H ≤ₜᵣ G`, where `H` has the `χ`-free extension property, let `f` be an automorphism of `H`, and let
`A ≤ K ≤ H` with `|K| < χ`. Suppose that `g ∈ G` and that `g⁻¹ f(c) g ∈ ⟨A, c⟩` for every `c ∈ H` which is
free over `K`. Since these elements generate `H`, we have `g ∈ H`; moreover, by Lemma 4.2, the automorphism
`h ↦ g⁻¹ f(h) g` of `H` is the conjugation by an element of `A`. Hence `f` is inner.
-/

open Cardinal Function

universe u

namespace ECGroups

variable {U : Type u} [Group U] {H G A K : Subgroup U} {χ : Cardinal.{u}}

/-- The number of elements of `H` which are free over a subgroup `K` with fewer than `χ` elements. -/
theorem FreeExtensionProperty.mk_freeOver (hH : FreeExtensionProperty χ H) (hK : K ≤ H)
    (hKc : #K < χ) : #{c : U | c ∈ H ∧ FreeOver K c} = χ := by
  have h := hH.card_freeOver K hK hKc
  rwa [Subgroup.closure_eq] at h

/-- If `B` is a subset of `H` with fewer than `χ` elements, then there is an element of `H \ B` which is free
over `K`. -/
private theorem exists_freeOver_notMem (hH : FreeExtensionProperty χ H) (hK : K ≤ H) (hKc : #K < χ)
    {B : Set H} (hB : #B < χ) : ∃ c : H, FreeOver K (c : U) ∧ c ∉ B := by
  by_contra! h
  have hsub : {c : U | c ∈ H ∧ FreeOver K c} ⊆ Subtype.val '' B :=
    fun c hc => ⟨⟨c, hc.1⟩, h _ hc.2, rfl⟩
  have hle := (mk_le_mk_of_subset hsub).trans mk_image_le
  rw [hH.mk_freeOver hK hKc] at hle
  exact hle.not_gt hB

/-- A group with the `χ`-free extension property is infinite. -/
theorem FreeExtensionProperty.aleph0_le (hH : FreeExtensionProperty χ H) : ℵ₀ ≤ χ := by
  have h0 : 0 < χ := by
    rw [← hH.card_eq]
    exact pos_iff_ne_zero.2 (mk_ne_zero H)
  have h1 : #{c : U | c ∈ H ∧ FreeOver (Subgroup.closure ∅) c} ≠ 0 := by
    rw [hH.card_freeOver ∅ (Set.empty_subset _) (by simpa using h0)]
    exact h0.ne'
  obtain ⟨c, hcH, hc⟩ := mk_ne_zero_iff.1 h1
  rw [← hH.card_eq, aleph0_le_mk_iff]
  refine Infinite.of_injective (fun n : ℤ => (⟨c ^ n, H.zpow_mem hcH n⟩ : H)) fun m n h => ?_
  have h2 : c ^ (m - n) = 1 := by
    rw [zpow_sub, mul_inv_eq_one]
    exact congrArg Subtype.val h
  exact sub_eq_zero.1 (hc.zpow_eq_one h2)

/-- Observe that, if `H` has the `χ`-free extension property and `K ≤ H` has fewer than `χ` elements, then the
elements of `H` which are free over `K` generate `H`. -/
theorem FreeExtensionProperty.closure_eq (hH : FreeExtensionProperty χ H) (hK : K ≤ H) (hKc : #K < χ) :
    Subgroup.closure {c : U | c ∈ H ∧ FreeOver K c} = H := by
  refine le_antisymm ((Subgroup.closure_le H).2 fun c hc => hc.1) fun h hh => ?_
  have hχ := hH.aleph0_le
  -- if `c` is free over `⟨K, h⟩`, then `h * c` and `c` are free over `K`
  have hX : #(insert h (K : Set U) : Set U) < χ :=
    mk_insert_le.trans_lt (add_lt_of_lt hχ hKc (one_lt_aleph0.trans_le hχ))
  have h1 : #{c : U | c ∈ H ∧ FreeOver (Subgroup.closure (insert h (K : Set U))) c} ≠ 0 := by
    rw [hH.card_freeOver _ (Set.insert_subset hh hK) hX]
    exact (aleph0_pos.trans_le hχ).ne'
  obtain ⟨c, hcH, hc⟩ := mk_ne_zero_iff.1 h1
  have hKX : K ≤ Subgroup.closure (insert h (K : Set U)) := fun k hk =>
    Subgroup.subset_closure (Set.mem_insert_of_mem h hk)
  have hhX : h ∈ Subgroup.closure (insert h (K : Set U)) :=
    Subgroup.subset_closure (Set.mem_insert h _)
  rw [← mul_inv_cancel_right h c]
  exact mul_mem (Subgroup.subset_closure ⟨H.mul_mem hh hcH, (hc.mul_left hhX).mono hKX⟩)
    (inv_mem (Subgroup.subset_closure ⟨hcH, hc.mono hKX⟩))

/-- If `φ c ∈ ⟨A, c⟩` for every element `c` of `H` which is free over `K`, then `φ` is inner. -/
private theorem isInner_of_mem_sup_zpowers (hχ : ℵ₀ < χ) (hH : FreeExtensionProperty χ H) (hAK : A ≤ K)
    (hKH : K ≤ H) (hK : #K < χ) (φ : MulAut H)
    (hφ : ∀ c : H, FreeOver K (c : U) → (φ c : U) ∈ A ⊔ Subgroup.zpowers (c : U)) : IsInner φ := by
  have hB : ∀ h : H, #{x : H | (φ (h * x) : U) ∈ A} < χ := fun h =>
    ((mk_preimage_of_injective (fun x : H => (φ (h * x) : U)) (A : Set U)
      (Subtype.val_injective.comp (φ.injective.comp (mul_right_injective h)))).trans
        (mk_le_of_le hAK)).trans_lt hK
  obtain ⟨c, hcK, hcA⟩ := exists_freeOver_notMem hH hKH hK (hB 1)
  replace hcA : (φ c : U) ∉ A := by simpa using hcA
  have hcA' : FreeOver A (c : U) := hcK.mono hAK
  -- the elements `p` and `q` do not depend on `h`, since they are determined by `φ c`
  have key : ∀ h : H, ∃ p ∈ A, ∃ q ∈ A, (φ c : U) = p * c * q ∧ (φ h : U) = q⁻¹ * h * q := by
    intro h
    have hD : K ⊔ Subgroup.zpowers (c : U) ⊔ Subgroup.zpowers (h : U) ≤ H :=
      sup_le (sup_le hKH (Subgroup.zpowers_le.2 c.2)) (Subgroup.zpowers_le.2 h.2)
    have hDχ : #(K ⊔ Subgroup.zpowers (c : U) ⊔ Subgroup.zpowers (h : U) : Subgroup U) < χ :=
      (mk_sup_zpowers_le _ _).trans_lt (max_lt hχ ((mk_sup_zpowers_le _ _).trans_lt (max_lt hχ hK)))
    -- Lemma 4.2 for the pair `(c, x)`
    have pair : ∀ x : H, FreeOver (K ⊔ Subgroup.zpowers (c : U) ⊔ Subgroup.zpowers (h : U)) (x : U) →
        (φ x : U) ∉ A → ∃ p ∈ A, ∃ q ∈ A, (φ c : U) = p * c * q ∧ (φ x : U) = q⁻¹ * x * p⁻¹ := by
      intro x hx hxA
      have hxK : FreeOver (K ⊔ Subgroup.zpowers (c : U)) (x : U) := hx.mono le_sup_left
      refine pair_normal_form hcA' (hxK.mono (sup_le_sup_right hAK _)) (hφ c hcK) hcA
        (hφ x (hxK.mono le_sup_left)) hxA ?_ ?_
      · simpa using hφ (c * x) hxK.mul_freeOver
      · simpa using hφ (x * c) hxK.mul_freeOver'
    obtain ⟨d, hdD, hdB⟩ := exists_freeOver_notMem hH hD hDχ
      ((mk_union_le _ _).trans_lt (add_lt_of_lt hχ.le (hB 1) (hB h)))
    obtain ⟨p, hp, q, hq, h₁, h₂⟩ := pair d hdD fun h => hdB (.inl (by simpa using h))
    obtain ⟨p', hp', q', hq', h₃, h₄⟩ := pair (h * d)
      (hdD.mul_left (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))) fun h => hdB (.inr h)
    obtain ⟨rfl, rfl⟩ := hcA'.mul_mul_inj hp hq hp' hq' (h₁.symm.trans h₃)
    refine ⟨p, hp, q, hq, h₁, ?_⟩
    have h₅ : (φ h : U) = φ (h * d) * (φ d : U)⁻¹ := by simp
    rw [h₅, h₄, h₂, Subgroup.coe_mul]
    group
  obtain ⟨p, hp, q, hq, h₁, -⟩ := key 1
  refine ⟨⟨q⁻¹, inv_mem (hKH (hAK hq))⟩, ?_⟩
  ext h
  obtain ⟨p', hp', q', hq', h₂, h₃⟩ := key h
  obtain ⟨-, rfl⟩ := hcA'.mul_mul_inj hp hq hp' hq' (h₁.symm.trans h₂)
  simp [h₃]

/-- Lemma 4.3: let `H ≤ₜᵣ G`, where `H` has the `χ`-free extension property, let `f` be a non-inner
automorphism of `H`, let `A ≤ K ≤ H` with `|K| < χ`, and let `g ∈ G`. Then there is an element `c ∈ H` which
is free over `K` and such that `g⁻¹ f(c) g ∉ ⟨A, c⟩`. -/
theorem generic_escape (hχ : ℵ₀ < χ) (htr : H ≤ₜᵣ G) (hH : FreeExtensionProperty χ H) (f : MulAut H)
    (hf : ¬ IsInner f) (hAK : A ≤ K) (hKH : K ≤ H) (hK : #K < χ) {g : U} (hg : g ∈ G) :
    ∃ c : H, FreeOver K (c : U) ∧ g⁻¹ * (f c : U) * g ∉ A ⊔ Subgroup.zpowers (c : U) := by
  by_contra! hcon
  -- since the elements which are free over `K` generate `H`, we have `g⁻¹ f(H) g ≤ H`
  let ψ : H →* U := ((MulAut.conj g⁻¹).toMonoidHom.comp H.subtype).comp f.toMonoidHom
  have hψ : ∀ h, ψ h = g⁻¹ * (f h : U) * g := fun h => by simp [ψ]
  have hle : H ≤ (H.comap ψ).map H.subtype := by
    conv_lhs => rw [← hH.closure_eq hKH hK]
    rw [Subgroup.closure_le]
    rintro c ⟨hc, hcK⟩
    refine ⟨⟨c, hc⟩, ?_, rfl⟩
    change ψ ⟨c, hc⟩ ∈ H
    rw [hψ]
    exact sup_le (hAK.trans hKH) (Subgroup.zpowers_le.2 hc) (hcon ⟨c, hc⟩ hcK)
  have hconj : ∀ h : H, g⁻¹ * (f h : U) * g ∈ H := by
    intro h
    obtain ⟨y, hy, hyh⟩ := hle h.2
    rw [← hψ, ← Subtype.ext hyh]
    exact hy
  have hgH : g ∈ H := htr.2 g hg fun b hb => by simpa using hconj (f.symm ⟨b, hb⟩)
  obtain ⟨k, hk⟩ := isInner_of_mem_sup_zpowers hχ hH hAK hKH hK ((MulAut.conj ⟨g, hgH⟩)⁻¹ * f)
    fun c hc => by simpa [mul_assoc] using hcon c hc
  exact hf ⟨⟨g, hgH⟩ * k, by rw [map_mul, hk, mul_inv_cancel_left]⟩

end ECGroups
