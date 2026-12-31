/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.EC.Basic
import ECGroups.SetTheory.CardinalArith

/-!
# Proposition 2.2 of the paper: the cardinality of `κ`-existentially closed groups

Let `G` be a `κ`-existentially closed group, let `M` be an infinite set of cardinality less than `κ` and let
`x : M → G` be a family of free generators of a free subgroup. For every function `h : M → G` there is a
family `y : M → G` such that both `y` and `y * h` are families of free generators. Both of them are conjugate
to `x`, say by `z` and `w`; hence `h i = (z⁻¹ (x i) z)⁻¹ (w⁻¹ (x i) w)` is determined by the pair `(z, w)`.
-/

open Cardinal Function

universe u

namespace ECGroups

variable {G : Type u} [Group G] {κ : Cardinal.{u}}

/-- A family in `G × F(M)` whose second components are the free generators of `F(M)` is itself a family of
free generators, since the projection to `F(M)` is a left inverse of the induced homomorphism. -/
private theorem snd_lift {M : Type u} {f : M → G × FreeGroup M} (hf : ∀ i, (f i).2 = FreeGroup.of i)
    (w : FreeGroup M) : (FreeGroup.lift f w).2 = w := by
  have h : (MonoidHom.snd G (FreeGroup M)).comp (FreeGroup.lift f) = MonoidHom.id _ := by
    ext i
    simp [hf]
  exact DFunLike.congr_fun h w

/-- For every family `h : M → G`, where `M` is infinite and has fewer than `κ` elements, there is a family
`y : M → G` such that both `y` and `y * h` are families of free generators. Indeed, the corresponding
inequations have the solution `y i = (1, i)` in `G × F(M)`. -/
private theorem exists_free_mul_free (hG : IsKappaExistentiallyClosed κ G) {M : Type u} [Infinite M]
    (hM : #M < κ) (h : M → G) : ∃ y : M → G, Injective (FreeGroup.lift y) ∧
      Injective (FreeGroup.lift fun i => y i * h i) := by
  -- the word `t i` stands for `y i * h i`
  let t : M → Monoid.Coprod G (FreeGroup M) := fun i =>
    Monoid.Coprod.inr (FreeGroup.of i) * Monoid.Coprod.inl (h i)
  have ht : ∀ {H : Type u} [Group H] (i : G →* H) (b : M → H) (w : FreeGroup M),
      evalWord i b (FreeGroup.lift t w) = FreeGroup.lift (fun k => b k * i (h k)) w := by
    intro H _ i b w
    have h1 : (evalWord i b).comp (FreeGroup.lift t) = FreeGroup.lift fun k => b k * i (h k) := by
      ext k
      simp [t]
    exact DFunLike.congr_fun h1 w
  let n : {w : FreeGroup M // w ≠ 1} ⊕ {w : FreeGroup M // w ≠ 1} → Monoid.Coprod G (FreeGroup M) :=
    Sum.elim (fun w => Monoid.Coprod.inr w.1) fun w => FreeGroup.lift t w.1
  have hn : ∀ k, evalWord (MonoidHom.inl G (FreeGroup M)) (fun i => (1, FreeGroup.of i)) (n k) ≠ 1 := by
    rintro (⟨w, hw⟩ | ⟨w, hw⟩) h1
    · have h2 := congrArg Prod.snd ((evalWord_inr _ _ w).symm.trans h1)
      exact hw ((snd_lift (fun _ => rfl) w).symm.trans h2)
    · have h2 := congrArg Prod.snd ((ht _ _ w).symm.trans h1)
      exact hw ((snd_lift (fun _ => by simp) w).symm.trans h2)
  have hF : #{w : FreeGroup M // w ≠ 1} ≤ #M := by
    refine (mk_subtype_le _).trans ?_
    rw [mk_freeGroup, max_eq_left (aleph0_le_mk M)]
  have hJ : #({w : FreeGroup M // w ≠ 1} ⊕ {w : FreeGroup M // w ≠ 1}) < κ := by
    rw [mk_sum, lift_id]
    exact (add_le_add hF hF).trans_lt (by rwa [add_eq_self (aleph0_le_mk M)])
  have hI : #PEmpty.{u + 1} < κ := by
    simpa using (aleph0_pos.trans_le (aleph0_le_mk M)).trans hM
  obtain ⟨y, -, hy⟩ := hG.exists_solution hM hI hJ PEmpty.elim n (MonoidHom.inl G (FreeGroup M))
    (fun a b hab => congrArg Prod.fst hab) _ (fun k => k.elim) hn
  refine ⟨y, (injective_iff_map_eq_one _).2 fun w h1 => ?_,
    (injective_iff_map_eq_one _).2 fun w h1 => ?_⟩ <;> by_contra hw
  · exact hy (Sum.inl ⟨w, hw⟩) (by simpa [n] using h1)
  · exact hy (Sum.inr ⟨w, hw⟩) ((ht _ y w).trans h1)

/-- Two families of free generators, indexed by the same set of cardinality less than `κ`, are conjugate in
a `κ`-existentially closed group. -/
private theorem exists_conj_of_free (hκ : ℵ₀ ≤ κ) (hG : IsKappaExistentiallyClosed κ G) {M : Type u}
    (hM : #M < κ) {x y : M → G} (hx : Injective (FreeGroup.lift x)) (hy : Injective (FreeGroup.lift y)) :
    ∃ z : G, ∀ i, z⁻¹ * x i * z = y i := by
  have hA : KGen κ (FreeGroup.lift x).range :=
    ⟨Set.range x, mk_range_le.trans_lt hM, FreeGroup.range_lift_eq_closure.symm⟩
  obtain ⟨z, hz⟩ := hG.exists_conj hκ hA
    ((MonoidHom.ofInjective hx).symm.trans (MonoidHom.ofInjective hy))
  refine ⟨z, fun i => ?_⟩
  simpa [MonoidHom.ofInjective_apply] using hz (MonoidHom.ofInjective hx (FreeGroup.of i))

/-- Let `μ < κ` be infinite. Every function from a set of cardinality `μ` to `G` is coded by two elements
of `G`; hence `|G| ^ μ ≤ |G|`. -/
theorem IsKappaExistentiallyClosed.power_le (hG : IsKappaExistentiallyClosed κ G) [Infinite G]
    {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (hμκ : μ < κ) : #G ^ μ ≤ #G := by
  have hκ : ℵ₀ ≤ κ := hμ.trans hμκ.le
  have : Infinite μ.out := infinite_iff.2 (by simpa using hμ)
  have hM : #μ.out < κ := by simpa using hμκ
  obtain ⟨x, hx, -⟩ := exists_free_mul_free hG hM 1
  have key : ∀ h : μ.out → G, ∃ p : G × G,
      ∀ i, h i = (p.1⁻¹ * x i * p.1)⁻¹ * (p.2⁻¹ * x i * p.2) := by
    intro h
    obtain ⟨y, hy, hyh⟩ := exists_free_mul_free hG hM h
    obtain ⟨z, hz⟩ := exists_conj_of_free hκ hG hM hx hy
    obtain ⟨w, hw⟩ := exists_conj_of_free hκ hG hM hx hyh
    exact ⟨(z, w), fun i => by simp only [hz, hw, inv_mul_cancel_left]⟩
  choose p hp using key
  have hinj : Injective p := fun h h' e => funext fun i => by rw [hp h, hp h', e]
  calc #G ^ μ = #(μ.out → G) := by simp
    _ ≤ #(G × G) := mk_le_of_injective hinj
    _ = #G := by rw [mk_prod, lift_id, mul_eq_self (aleph0_le_mk G)]

/-- Proposition 2.2: if `G` is a `κ`-existentially closed group of infinite cardinality `λ`, then
`λ ^< κ = λ`. -/
theorem IsKappaExistentiallyClosed.powerlt_eq (hκ : ℵ₀ ≤ κ) (hG : IsKappaExistentiallyClosed κ G)
    [Infinite G] : #G ^< κ = #G := by
  refine (powerlt_eq_self_iff (one_lt_aleph0.trans_le hκ)).2 fun μ hμ => ?_
  obtain h | h := lt_or_ge μ ℵ₀
  · exact pow_le (aleph0_le_mk G) h
  · exact hG.power_le h hμ

end ECGroups
