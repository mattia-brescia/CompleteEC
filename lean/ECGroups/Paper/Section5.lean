/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.Criterion

/-!
# Section 5 of the paper: a criterion for completeness

Lemmas 5.1 and 5.2, Proposition 5.3, and the assertions on the assignment of the 5-tuples to the stages of the
construction which precede Proposition 5.3.
-/

open Cardinal Function Order

universe u

namespace ECGroups

variable {U : Type u} [Group U]

/-- **Lemma 5.1** (`lem:free-extension-chain`). Let `χ ≥ ℵ₀` be regular, put `λ = χ⁺` and let
`(G α)_{α < λ}` be a continuous increasing chain of groups of cardinality `χ`. Suppose that for every `α < λ`
there is an element `t α ∈ G (α + 1)` of infinite order such that `⟨G α, t α⟩ = G α ∗ ⟨t α⟩`. If `γ < λ` has
cofinality `χ`, then `G γ` has the `χ`-free extension property. -/
theorem lem_free_extension_chain (χ : Cardinal.{u}) (hχ : χ.IsRegular) (G : Ordinal.{u} → Subgroup U)
    (hG : IsContinuousChain (succ χ).ord G) (hcard : ∀ α < (succ χ).ord, #(G α) = χ)
    (ht : ∀ α < (succ χ).ord, ∃ t ∈ G (α + 1), FreeOver (G α) t)
    (γ : Ordinal.{u}) (hγ : γ < (succ χ).ord) (hcof : γ.cof = χ) :
    FreeExtensionProperty χ (G γ) :=
  freeExtensionProperty_of_chain hχ.aleph0_le hcof (fun α β hαβ hβ => hG.mono α β hαβ (hβ.trans_lt hγ))
    (hG.continuous γ hγ (isSuccLimit_of_aleph0_le_cof (hχ.aleph0_le.trans_eq hcof.symm)))
    (hcard γ hγ) fun α hα => ht α (hα.trans hγ)

/-- **Lemma 5.2** (`lem:bk`). Let `χ ≥ ℵ₀`, put `λ = χ⁺`, let `R` be a set of cardinality at most `λ`, and
let `γ : R → λ` be a map. Then there exists an injective map `s : R → λ` such that `s r > γ r` for every `r`.
(For a finite `χ` this is false.) -/
theorem lem_bk (χ : Cardinal.{u}) (hχ : ℵ₀ ≤ χ) (R : Type u) (hR : #R ≤ succ χ)
    (γ : R → Set.Iio (succ χ).ord) :
    ∃ s : R → Set.Iio (succ χ).ord, Injective s ∧ ∀ r, γ r < s r := by
  obtain ⟨s, hs, hγs⟩ := exists_injective_gt hχ hR (fun r => (γ r : Ordinal.{u})) fun r => (γ r).2
  exact ⟨fun r => ⟨s r, (hγs r).2⟩, fun r r' h => hs (congrArg Subtype.val h), fun r => (hγs r).1⟩

/-! ### The assertions which precede Proposition 5.3 -/

/-- The assignment of the pairs `(γ, w)` to the stages. Let `χ` be infinite, put `λ = χ⁺`, and let
`(X α)_{α < λ}` be an increasing family of sets of cardinality at most `λ`. The pairs `(γ, w)`, where `γ < λ`
and `w` is a 5-tuple of elements of `⋃ X α`, can be assigned to distinct stages, in such a way that the stage
`α` assigned to `(γ, w)` satisfies `α > γ`, and all the entries of `w` belong to `X α`. -/
theorem sec5_exists_stage (χ : Cardinal.{u}) (hχ : ℵ₀ ≤ χ) {T : Type u} (X : Ordinal.{u} → Set T)
    (hX : ∀ β α, β ≤ α → α < (succ χ).ord → X β ⊆ X α) (hcard : ∀ α < (succ χ).ord, #(X α) ≤ succ χ) :
    ∃ s : Set.Iio (succ χ).ord × (Fin 5 → (⋃ α < (succ χ).ord, X α : Set T)) → Set.Iio (succ χ).ord,
      Injective s ∧ ∀ γ w, γ < s (γ, w) ∧ ∀ i, (w i : T) ∈ X (s (γ, w)) := by
  have h0 : ℵ₀ ≤ succ χ := hχ.trans (le_succ χ)
  -- there are at most `λ` pairs
  have hU : #(⋃ α < (succ χ).ord, X α : Set T) ≤ succ χ := by
    have h : (⋃ α < (succ χ).ord, X α : Set T) =
        ⋃ a : (succ χ).ord.ToType, X (Ordinal.ToType.mk.symm a : Set.Iio (succ χ).ord) := by
      ext x
      simp only [Set.mem_iUnion]
      exact ⟨fun ⟨α, hα, hx⟩ => ⟨Ordinal.ToType.mk ⟨α, hα⟩, by simpa using hx⟩,
        fun ⟨a, hx⟩ => ⟨_, (Ordinal.ToType.mk.symm a).2, hx⟩⟩
    rw [h]
    refine (mk_iUnion_le _).trans ?_
    rw [Cardinal.mk_toType, card_ord]
    exact (mul_le_mul_right (ciSup_le' fun a => hcard _ (Ordinal.ToType.mk.symm a).2) _).trans
      (mul_eq_self h0).le
  have hR : #((succ χ).ord.ToType × (Fin 5 → (⋃ α < (succ χ).ord, X α : Set T))) ≤ succ χ := by
    rw [mk_prod, lift_id, lift_id, Cardinal.mk_toType, card_ord]
    have h2 : #(Fin 5 → (⋃ α < (succ χ).ord, X α : Set T)) ≤ succ χ := by
      rw [mk_arrow, mk_fin, lift_natCast, lift_uzero, power_natCast]
      exact (pow_le_pow_left hU 5).trans (power_nat_le h0)
    exact (mul_le_mul' le_rfl h2).trans (mul_eq_self h0).le
  -- the entries of a tuple belong to one set of the family
  have hstage (w : Fin 5 → (⋃ α < (succ χ).ord, X α : Set T)) :
      ∃ β : Set.Iio (succ χ).ord, ∀ i, (w i : T) ∈ X β := by
    have h (i) : ∃ β : Set.Iio (succ χ).ord, (w i : T) ∈ X β := by
      obtain ⟨β, hβ, hw⟩ := Set.mem_iUnion₂.1 (w i).2
      exact ⟨⟨β, hβ⟩, hw⟩
    choose β hβ using h
    obtain ⟨i₀, hi₀⟩ := Finite.exists_max β
    exact ⟨β i₀, fun i => hX _ _ (hi₀ i) (β i₀).2 (hβ i)⟩
  choose β hβ using hstage
  obtain ⟨s, hs, hγs⟩ := lem_bk χ hχ _ hR fun p => max (Ordinal.ToType.mk.symm p.1) (β p.2)
  refine ⟨fun p => s (Ordinal.ToType.mk p.1, p.2), fun p q h => ?_, fun γ w => ?_⟩
  · have := hs h
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
    exact Prod.ext this.1 this.2
  · have h := hγs (Ordinal.ToType.mk γ, w)
    simp only [OrderIso.symm_apply_apply, max_lt_iff] at h
    exact ⟨h.1, fun i => hX _ _ h.2.le (s _).2 (hβ w i)⟩

/-- Let the elements `z₁, …, z₅` be as in Proposition 4.7: the identity is the only automorphism of `H` which
leaves the subgroups `C_H(z i)` invariant. Then for all `w₁, …, w₅` there is at most one automorphism `f` of
`H` such that `f(C_H(z i)) = C_H(w i)` for `i = 1, …, 5`. -/
theorem sec5_automorphism_unique {H : Subgroup U} {z w : Fin 5 → U}
    (hz : ∀ f : MulAut H, (∀ i, ((Subgroup.centralizer {z i}).subgroupOf H).map f.toMonoidHom =
      (Subgroup.centralizer {z i}).subgroupOf H) → f = 1) {f₁ f₂ : MulAut H}
    (h₁ : ∀ i, ((Subgroup.centralizer {z i}).subgroupOf H).map f₁.toMonoidHom =
      (Subgroup.centralizer {w i}).subgroupOf H)
    (h₂ : ∀ i, ((Subgroup.centralizer {z i}).subgroupOf H).map f₂.toMonoidHom =
      (Subgroup.centralizer {w i}).subgroupOf H) : f₁ = f₂ := by
  have h := hz (f₂⁻¹ * f₁) fun i => by
    have e : (f₂⁻¹ * f₁).toMonoidHom = (f₂⁻¹).toMonoidHom.comp f₁.toMonoidHom := rfl
    have e' : (f₂⁻¹).toMonoidHom.comp f₂.toMonoidHom = MonoidHom.id H := by
      ext x
      simp
    rw [e, ← Subgroup.map_map, h₁, ← h₂, Subgroup.map_map, e', Subgroup.map_id]
  exact (inv_mul_eq_one.1 h).symm

/-- Let `F` be an automorphism of a group which leaves a subgroup `H` invariant, and let `f` be its
restriction to `H`. Then `f(C_H(z)) = C_H(F(z))` for every element `z` of the group. In particular `f`
satisfies the conditions of the preceding theorem for `w i = F(z i)`. -/
theorem sec5_restriction {H : Subgroup U} (F : MulAut U) (f : MulAut H) (hf : ∀ x : H, (f x : U) = F x)
    (z : U) : ((Subgroup.centralizer {z}).subgroupOf H).map f.toMonoidHom =
      (Subgroup.centralizer {F z}).subgroupOf H := by
  have key : ∀ x : H, f x ∈ (Subgroup.centralizer {F z}).subgroupOf H ↔
      x ∈ (Subgroup.centralizer {z}).subgroupOf H := fun x => by
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff, hf]
    exact commute_map_iff F.injective
  ext y
  obtain ⟨x, rfl⟩ := f.surjective y
  rw [key]
  exact ⟨fun ⟨x', hx', h⟩ => by rwa [← f.injective h], fun h => ⟨x, h, rfl⟩⟩

/-! ### The criterion -/

/-- **Proposition 5.3** (`prop:completeness-criterion`). Let `χ ≥ ℵ₀` be regular, put `λ = χ⁺` and
`S = {γ < λ : cf(γ) = χ}`, and let `(G α)_{α < λ}` be a continuous increasing chain such that
(i) `|G α| = χ` and `Z(G α) = 1` for every `α < λ`; (ii) `G β ≤ₜᵣ G α` whenever `β < α < λ`; (iii) for every
`γ ∈ S` and every non-inner `f ∈ Aut(G γ)` which extends to an automorphism of `G = ⋃ G α`, there are
`A ≤ G γ` and `z ∈ G \ G γ` such that `[z, A] = 1` and `C_G(f(A)) ⊆ G γ`. Then `G` is complete. -/
theorem prop_completeness_criterion (χ : Cardinal.{u}) (hχ : χ.IsRegular)
    (G : Ordinal.{u} → Subgroup U) (hG : IsContinuousChain (succ χ).ord G)
    (hcard : ∀ α < (succ χ).ord, #(G α) = χ)
    (hcenter : ∀ α < (succ χ).ord, Subgroup.center (G α) = ⊥)
    (htr : ∀ β α, β < α → α < (succ χ).ord → G β ≤ₜᵣ G α)
    (hkill : ∀ γ < (succ χ).ord, γ.cof = χ → ∀ f : MulAut (G γ), ¬ IsInner f →
      (∃ F : MulAut (chainUnion (succ χ).ord G), ∀ (x : G γ) (y : chainUnion (succ χ).ord G),
        (y : U) = x → (F y : U) = f x) →
      ∃ A : Subgroup (G γ), ∃ z ∈ chainUnion (succ χ).ord G, z ∉ G γ ∧
        (∀ a ∈ A, z * a = a * z) ∧
        chainUnion (succ χ).ord G ⊓ Subgroup.centralizer (autImage f A) ≤ G γ) :
    IsCompleteGroup (chainUnion (succ χ).ord G) := by
  refine completeness_criterion hχ hG hcard hcenter htr fun γ hγ hcof f hf hF => ?_
  obtain ⟨A, z, hz, hzγ, hzA, hA⟩ := hkill γ hγ hcof f hf hF
  exact ⟨A, z, hz, hzγ, hzA, fun x hx hxA =>
    hA ⟨hx, Subgroup.mem_centralizer_iff.2 fun a ha => (hxA a ha).symm⟩⟩

end ECGroups
