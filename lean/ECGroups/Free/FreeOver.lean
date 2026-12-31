/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.Cardinality
import ECGroups.Amalgam.Red

/-!
# Free elements over a subgroup

`FreeOver K c` means that `c` has infinite order and `⟨K, c⟩ = K ∗ ⟨c⟩`.  We collect the consequences of
the normal form theorem which are used in Section 4 of the paper.

The definition is compared with amalgamated products in `freeOver_iff`, through the universal properties
`FreeOver.exists_hom` and `IsAmalgam.exists_hom`.  The statements on a change of the subgroup `K`, or of the
element `c`, are proved by means of automorphisms and isomorphisms of free products; the other ones follow
from the results on reduced expressions.
-/

open Cardinal Function

universe u v

namespace ECGroups

variable {U : Type u} [Group U] {A K K' G : Subgroup U} {c d k p q p' q' : U}

/-! ### The canonical homomorphism and the universal property -/

/-- The image of the canonical homomorphism `K ∗ ⟨t⟩ → U`, `t ↦ c`, is `⟨K, c⟩`. -/
private theorem range_lift_zpowersHom (K : Subgroup U) (c : U) :
    (Monoid.Coprod.lift K.subtype (zpowersHom U c)).range = K ⊔ Subgroup.zpowers c := by
  rw [Monoid.Coprod.range_lift, Subgroup.range_subtype, Subgroup.range_zpowersHom]

/-- If `f : B → U` is an injective homomorphism, then `c` is free over `f(B)` if and only if the
homomorphism `B ∗ ⟨t⟩ → U` which extends `f` and sends `t` to `c` is injective. -/
theorem FreeOver.range_iff {B : Type v} [Group B] {f : B →* U} (hf : Injective f) :
    FreeOver f.range c ↔ Injective (Monoid.Coprod.lift f (zpowersHom U c)) := by
  let e := MulEquiv.coprodCongr (MonoidHom.ofInjective hf) (MulEquiv.refl (Multiplicative ℤ))
  have he : (Monoid.Coprod.lift f.range.subtype (zpowersHom U c)).comp e.toMonoidHom =
      Monoid.Coprod.lift f (zpowersHom U c) := Monoid.Coprod.hom_ext rfl rfl
  rw [← he, MonoidHom.coe_comp]
  exact (Injective.of_comp_iff' _ e.bijective).symm

/-- The universal property: every homomorphism `φ : K → V` extends to `⟨K, c⟩`, with an arbitrary value
at `c`. -/
theorem FreeOver.exists_hom (h : FreeOver K c) {V : Type v} [Group V] (φ : K →* V) (v : V) :
    ∃ Φ : (K ⊔ Subgroup.zpowers c : Subgroup U) →* V,
      (∀ x : (K ⊔ Subgroup.zpowers c : Subgroup U), ∀ hx : (x : U) ∈ K, Φ x = φ ⟨x, hx⟩) ∧
      ∀ x : (K ⊔ Subgroup.zpowers c : Subgroup U), (x : U) = c → Φ x = v := by
  let e := (MonoidHom.ofInjective h).trans (MulEquiv.subgroupCongr (range_lift_zpowersHom K c))
  have he : ∀ y, (e y : U) = Monoid.Coprod.lift K.subtype (zpowersHom U c) y := fun _ => rfl
  refine ⟨(Monoid.Coprod.lift φ (zpowersHom V v)).comp e.symm.toMonoidHom, fun x hx => ?_, fun x hx => ?_⟩
  · have : e.symm x = Monoid.Coprod.inl ⟨x, hx⟩ := e.symm_apply_eq.2 (Subtype.ext (by simp [he]))
    simp [this]
  · have : e.symm x = Monoid.Coprod.inr (Multiplicative.ofAdd 1) :=
      e.symm_apply_eq.2 (Subtype.ext (by simp [he, hx]))
    simp [this]

/-- The converse of the universal property: it is enough to extend the canonical homomorphism
`K → K ∗ ⟨t⟩` to a homomorphism `⟨K, c⟩ → K ∗ ⟨t⟩` which sends `c` to `t`. -/
private theorem freeOver_of_hom
    (Φ : (K ⊔ Subgroup.zpowers c : Subgroup U) →* Monoid.Coprod K (Multiplicative ℤ))
    (h₁ : ∀ x : (K ⊔ Subgroup.zpowers c : Subgroup U), ∀ hx : (x : U) ∈ K,
      Φ x = Monoid.Coprod.inl ⟨x, hx⟩)
    (h₂ : ∀ x : (K ⊔ Subgroup.zpowers c : Subgroup U), (x : U) = c →
      Φ x = Monoid.Coprod.inr (Multiplicative.ofAdd 1)) : FreeOver K c := by
  have hr : ∀ x, Monoid.Coprod.lift K.subtype (zpowersHom U c) x ∈ K ⊔ Subgroup.zpowers c := fun x => by
    rw [← range_lift_zpowersHom]
    exact ⟨x, rfl⟩
  have hΦ : Φ.comp ((Monoid.Coprod.lift K.subtype (zpowersHom U c)).codRestrict _ hr) =
      MonoidHom.id _ :=
    Monoid.Coprod.hom_ext (MonoidHom.ext fun x => h₁ _ x.2) (MonoidHom.ext_mint (h₂ _ (by simp)))
  intro x y hxy
  exact (DFunLike.congr_fun hΦ x).symm.trans
    ((congrArg Φ (Subtype.ext hxy)).trans (DFunLike.congr_fun hΦ y))

theorem FreeOver.zpow_notMem (h : FreeOver K c) {n : ℤ} (hn : n ≠ 0) : c ^ n ∉ K := by
  intro hc
  have h₁ : (Monoid.Coprod.inl ⟨c ^ n, hc⟩ : Monoid.Coprod K (Multiplicative ℤ)) =
      Monoid.Coprod.inr (Multiplicative.ofAdd n) := h (by simp)
  have h₂ := congrArg Monoid.Coprod.snd h₁
  rw [Monoid.Coprod.snd_apply_inl, Monoid.Coprod.snd_apply_inr] at h₂
  exact hn (Multiplicative.ofAdd.injective h₂.symm)

theorem FreeOver.notMem (h : FreeOver K c) : c ∉ K := by
  simpa using h.zpow_notMem one_ne_zero

theorem FreeOver.zpow_eq_one (h : FreeOver K c) {n : ℤ} (hn : c ^ n = 1) : n = 0 := by
  by_contra h0
  exact h.zpow_notMem h0 (hn ▸ K.one_mem)

/-! ### Comparison with amalgamated products -/

/-- The canonical homomorphism from an amalgamated product is the identity on the factors. -/
private theorem amalgamHom_of {G L K : Subgroup U} (hG : K ≤ G) (hL : K ≤ L) (b : Bool)
    (g : side G L b) : amalgamHom hG hL (Monoid.PushoutI.of (G := fun b => side G L b) b g) = g :=
  Monoid.PushoutI.lift_of (G := fun b => side G L b) _ _ _ g

/-- If `c` is free over `K`, then `⟨K, c⟩ = K *_1 ⟨c⟩`. -/
private theorem FreeOver.isAmalgam (h : FreeOver K c) : IsAmalgam K (Subgroup.zpowers c) ⊥ := by
  refine ⟨bot_le, bot_le, ?_⟩
  -- the universal property gives a left inverse `Φ` of the canonical homomorphism
  obtain ⟨Φ, h₁, h₂⟩ := h.exists_hom
    (V := Monoid.PushoutI fun b : Bool => Subgroup.inclusion
      (le_side (G := K) (L := Subgroup.zpowers c) bot_le bot_le b))
    (Monoid.PushoutI.of (G := fun b => side K (Subgroup.zpowers c) b) true)
    (Monoid.PushoutI.of (G := fun b => side K (Subgroup.zpowers c) b) false ⟨c, Subgroup.mem_zpowers c⟩)
  have hc : c ∈ K ⊔ Subgroup.zpowers c := Subgroup.mem_sup_right (Subgroup.mem_zpowers c)
  have hof : ∀ (b : Bool) (g : side K (Subgroup.zpowers c) b),
      ∃ hx : amalgamHom (G := K) (L := Subgroup.zpowers c) bot_le bot_le
        (Monoid.PushoutI.of (G := fun b => side K (Subgroup.zpowers c) b) b g) ∈
          K ⊔ Subgroup.zpowers c,
        Φ ⟨_, hx⟩ = Monoid.PushoutI.of (G := fun b => side K (Subgroup.zpowers c) b) b g := by
    intro b g
    simp only [amalgamHom_of]
    cases b with
    | true => exact ⟨Subgroup.mem_sup_left (show (g : U) ∈ K from g.2), h₁ ⟨g, _⟩ g.2⟩
    | false =>
      obtain ⟨g, n, rfl⟩ := g
      refine ⟨Subgroup.zpow_mem _ hc n, (map_zpow Φ ⟨c, hc⟩ n).trans ?_⟩
      rw [h₂ ⟨c, hc⟩ rfl]
      exact (map_zpow _ _ n).symm
  have key : ∀ x, ∃ hx : amalgamHom (G := K) (L := Subgroup.zpowers c) bot_le bot_le x ∈
      K ⊔ Subgroup.zpowers c, Φ ⟨_, hx⟩ = x := by
    intro x
    induction x using Monoid.PushoutI.induction_on with
    | of b g => exact hof b g
    | base g =>
      rw [← Monoid.PushoutI.of_apply_eq_base _ true g]
      exact hof true _
    | mul x y hx hy =>
      obtain ⟨hx, hx'⟩ := hx
      obtain ⟨hy, hy'⟩ := hy
      have hxy := map_mul Φ ⟨_, hx⟩ ⟨_, hy⟩
      rw [hx', hy'] at hxy
      simp only [map_mul]
      exact ⟨mul_mem hx hy, hxy⟩
  intro x y hxy
  obtain ⟨hx, hx'⟩ := key x
  obtain ⟨hy, hy'⟩ := key y
  exact hx'.symm.trans ((congrArg Φ (Subtype.ext hxy)).trans hy')

/-- `c` is free over `K` if and only if `c` has infinite order and `⟨K, c⟩ = K *_1 ⟨c⟩`. -/
theorem freeOver_iff :
    FreeOver K c ↔ (∀ n : ℤ, c ^ n = 1 → n = 0) ∧ IsAmalgam K (Subgroup.zpowers c) ⊥ := by
  refine ⟨fun h => ⟨fun n hn => h.zpow_eq_one hn, h.isAmalgam⟩, fun ⟨h₀, h⟩ => ?_⟩
  have hinj : Injective (zpowersHom U c) := (injective_iff_map_eq_one _).2 fun n hn =>
    Multiplicative.toAdd.injective (h₀ n.toAdd hn)
  let e : Multiplicative ℤ ≃* Subgroup.zpowers c := MonoidHom.ofInjective hinj
  obtain ⟨Φ, h₁, h₂⟩ := h.exists_hom (V := Monoid.Coprod K (Multiplicative ℤ)) Monoid.Coprod.inl
    (Monoid.Coprod.inr.comp e.symm.toMonoidHom) (by
      intro k hG hL
      have hk : k ∈ K ⊓ Subgroup.zpowers c := ⟨hG, hL⟩
      rw [h.inf_eq, Subgroup.mem_bot] at hk
      subst hk
      exact (map_one Monoid.Coprod.inl).trans (map_one (Monoid.Coprod.inr.comp e.symm.toMonoidHom)).symm)
  refine freeOver_of_hom Φ h₁ fun x hx => ?_
  have hxc : (x : U) ∈ Subgroup.zpowers c := by
    rw [hx]
    exact Subgroup.mem_zpowers c
  have hex : e.symm ⟨x, hxc⟩ = Multiplicative.ofAdd 1 :=
    e.symm_apply_eq.2 (Subtype.ext (hx.trans (zpow_one c).symm))
  exact (h₂ x hxc).trans (congrArg Monoid.Coprod.inr hex)

/-! ### Changing the subgroup and the element -/

theorem FreeOver.mono (h : FreeOver K c) (hK : K' ≤ K) : FreeOver K' c := by
  have := h.isAmalgam.of_le hK le_rfl (by simp)
  exact freeOver_iff.2 ⟨fun n hn => h.zpow_eq_one hn, by simpa using this⟩

theorem FreeOver.inv (h : FreeOver K c) : FreeOver K c⁻¹ := by
  refine freeOver_iff.2 ⟨fun n hn => ?_, ?_⟩
  · rw [inv_zpow'] at hn
    exact neg_eq_zero.1 (h.zpow_eq_one hn)
  · rw [Subgroup.zpowers_inv]
    exact h.isAmalgam

/-- If `c` is free over `K` and `k ∈ K`, then `k * c` is free over `K`. -/
theorem FreeOver.mul_left (h : FreeOver K c) (hk : k ∈ K) : FreeOver K (k * c) := by
  -- `α x` is the automorphism of `K ∗ ⟨t⟩` which is the identity on `K` and sends `t` to `x t`
  let α (x : K) : Monoid.Coprod K (Multiplicative ℤ) →* Monoid.Coprod K (Multiplicative ℤ) :=
    Monoid.Coprod.lift Monoid.Coprod.inl
      (zpowersHom _ (Monoid.Coprod.inl x * Monoid.Coprod.inr (Multiplicative.ofAdd 1)))
  have hα : (α ⟨k, hk⟩⁻¹).comp (α ⟨k, hk⟩) = MonoidHom.id _ := by
    refine Monoid.Coprod.hom_ext rfl (MonoidHom.ext_mint ?_)
    simp [α]
  have hc : (Monoid.Coprod.lift K.subtype (zpowersHom U c)).comp (α ⟨k, hk⟩) =
      Monoid.Coprod.lift K.subtype (zpowersHom U (k * c)) := by
    refine Monoid.Coprod.hom_ext rfl (MonoidHom.ext_mint ?_)
    simp [α]
  rw [FreeOver, ← hc, MonoidHom.coe_comp]
  exact Injective.comp h (LeftInverse.injective (DFunLike.congr_fun hα))

theorem FreeOver.mul_right (h : FreeOver K c) (hk : k ∈ K) : FreeOver K (c * k) := by
  simpa using (h.inv.mul_left (K.inv_mem hk)).inv

/-- `⟨K, k c⟩ = ⟨K, c⟩`. -/
theorem sup_zpowers_mul_left (hk : k ∈ K) :
    K ⊔ Subgroup.zpowers (k * c) = K ⊔ Subgroup.zpowers c := by
  have hk' : ∀ x : U, k ∈ K ⊔ Subgroup.zpowers x := fun x => Subgroup.mem_sup_left hk
  have hx : ∀ x : U, x ∈ K ⊔ Subgroup.zpowers x := fun x =>
    Subgroup.mem_sup_right (Subgroup.mem_zpowers x)
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;> rw [Subgroup.zpowers_le]
  · exact mul_mem (hk' c) (hx c)
  · simpa using mul_mem (inv_mem (hk' (k * c))) (hx (k * c))

/-! ### Consequences of the normal form theorem -/

/-- Equation (3) of the paper (`eq:avoidance`): `⟨A, c⟩ ∩ K = A` for `A ≤ K`. -/
theorem FreeOver.sup_inf (h : FreeOver K c) (hA : A ≤ K) : (A ⊔ Subgroup.zpowers c) ⊓ K = A :=
  h.isAmalgam.sup_inf_left hA le_rfl (by simp)

/-- The conjugate `c⁻¹ K c` intersects `K` trivially. -/
theorem FreeOver.eq_one_of_conj_mem (h : FreeOver K c) (hk : k ∈ K) (hkc : c⁻¹ * k * c ∈ K) :
    k = 1 := by
  by_contra hk1
  have hc : c ∉ (⊥ : Subgroup U) := fun hc => h.notMem (bot_le (a := K) hc)
  have hcz : c ∈ Subgroup.zpowers c := Subgroup.mem_zpowers c
  -- if `k ≠ 1`, then `c⁻¹ k c` is a reduced expression of length `3`
  have hr : Red K (Subgroup.zpowers c) ⊥ false false 3 (c⁻¹ * (k * c)) :=
    .cons (b := false) (inv_mem hcz) (fun h' => hc (by simpa using h'))
      (.cons (b := true) hk (by simpa using hk1) (.single (b := false) hcz hc))
  have := (h.isAmalgam.mem_side_iff (d := true) hr).1 (by simpa [mul_assoc] using hkc)
  omega

/-- A non-trivial element of `K` does not commute with `c`. -/
theorem FreeOver.eq_one_of_commute (h : FreeOver K c) (hk : k ∈ K) (hkc : k * c = c * k) : k = 1 :=
  h.eq_one_of_conj_mem hk (by rwa [mul_assoc, hkc, inv_mul_cancel_left])

/-- Uniqueness of the expression `p c q`, with `p, q ∈ K`. -/
theorem FreeOver.mul_mul_inj (h : FreeOver K c) (hp : p ∈ K) (hq : q ∈ K) (hp' : p' ∈ K) (hq' : q' ∈ K)
    (heq : p * c * q = p' * c * q') : p = p' ∧ q = q' := by
  have h₁ : c⁻¹ * (p'⁻¹ * p) * c = q' * q⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    calc c⁻¹ * (p'⁻¹ * p) * c * q = c⁻¹ * p'⁻¹ * (p * c * q) := by group
      _ = q' := by rw [heq]; group
  have h₂ : p'⁻¹ * p = 1 := h.eq_one_of_conj_mem (mul_mem (inv_mem hp') hp)
    (h₁ ▸ mul_mem hq' (inv_mem hq))
  obtain rfl : p' = p := inv_mul_eq_one.1 h₂
  exact ⟨rfl, mul_left_cancel heq⟩

/-- If `c` is free over `K` and `d` is free over `⟨K, c⟩`, then `c * d` is free over `K`. -/
theorem FreeOver.mul_freeOver (hd : FreeOver (K ⊔ Subgroup.zpowers c) d) : FreeOver K (c * d) :=
  (hd.mul_left (Subgroup.mem_sup_right (Subgroup.mem_zpowers c))).mono le_sup_left

theorem FreeOver.mul_freeOver' (hd : FreeOver (K ⊔ Subgroup.zpowers c) d) : FreeOver K (d * c) :=
  (hd.mul_right (Subgroup.mem_sup_right (Subgroup.mem_zpowers c))).mono le_sup_left

theorem FreeOver.map_iff {V : Type v} [Group V] {f : U →* V} (hf : Injective f) :
    FreeOver (K.map f) (f c) ↔ FreeOver K c := by
  have hr : (f.comp K.subtype).range = K.map f := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have hi : Injective (f.comp K.subtype) := by
    rw [MonoidHom.coe_comp]
    exact hf.comp K.subtype_injective
  have hl : Monoid.Coprod.lift (f.comp K.subtype) (zpowersHom V (f c)) =
      f.comp (Monoid.Coprod.lift K.subtype (zpowersHom U c)) := by
    refine Monoid.Coprod.hom_ext rfl (MonoidHom.ext_mint ?_)
    simp
  rw [← hr, FreeOver.range_iff hi, hl, MonoidHom.coe_comp]
  exact hf.of_comp_iff _

/-- The center of `⟨K, c⟩ = K ∗ ⟨c⟩` is trivial if `K ≠ 1`. -/
theorem FreeOver.eq_one_of_central (h : FreeOver K c) (hK : K ≠ ⊥) {x : U}
    (hx : x ∈ K ⊔ Subgroup.zpowers c) (hxc : x * c = c * x) (hxK : ∀ k ∈ K, x * k = k * x) : x = 1 := by
  obtain ⟨⟨k, hk⟩, hk1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hK
  have hkr : Red K (Subgroup.zpowers c) ⊥ true true 1 k :=
    .single (b := true) hk fun h' => hk1 (Subtype.ext (Subgroup.mem_bot.1 h'))
  have hcr : Red K (Subgroup.zpowers c) ⊥ false false 1 c :=
    .single (b := false) (Subgroup.mem_zpowers c) fun h' => h.notMem (bot_le (a := K) h')
  rcases exists_red (K := (⊥ : Subgroup U)) bot_le bot_le hx with hx | ⟨b, b', n, hr⟩
  · exact Subgroup.mem_bot.1 hx
  -- if `x` has a reduced expression of length `n ≥ 1`, then one of `x k x⁻¹ = k` and `x c x⁻¹ = c`, according
  -- to the last factor of `x`, has a reduced expression of length `2 n + 1 > 1`
  · exfalso
    have hn := hr.pos
    cases b' with
    | true =>
      have h₁ := (hr.mul (c := true) hcr).mul (c := false) hr.inv
      rw [hxc, mul_inv_cancel_right] at h₁
      have := (h.isAmalgam.red_unique h₁ hcr).2.2
      omega
    | false =>
      have h₁ := (hr.mul (c := false) hkr).mul (c := true) hr.inv
      rw [hxK k hk, mul_inv_cancel_right] at h₁
      have := (h.isAmalgam.red_unique h₁ hkr).2.2
      omega

/-! ### Pairs of free elements -/

/-- The free product of two infinite cyclic groups is a free group of rank two. -/
private def coprodIntEquiv :
    Monoid.Coprod (Multiplicative ℤ) (Multiplicative ℤ) ≃* FreeGroup (Fin 2) :=
  MonoidHom.toMulEquiv
    (Monoid.Coprod.lift (zpowersHom _ (FreeGroup.of 0)) (zpowersHom _ (FreeGroup.of 1)))
    (FreeGroup.lift ![Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ℤ)),
      Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ))])
    (by refine Monoid.Coprod.hom_ext (MonoidHom.ext_mint ?_) (MonoidHom.ext_mint ?_) <;> simp)
    (by
      refine FreeGroup.ext_hom _ _ fun i => ?_
      fin_cases i <;> simp)

/-- The canonical isomorphism `(B ∗ ⟨s⟩) ∗ ⟨t⟩ → B ∗ F(s, t)`. -/
private def coprodPairEquiv (B : Type u) [Group B] :
    Monoid.Coprod (Monoid.Coprod B (Multiplicative ℤ)) (Multiplicative ℤ) ≃*
      Monoid.Coprod B (FreeGroup (Fin 2)) :=
  (MulEquiv.coprodAssoc B (Multiplicative ℤ) (Multiplicative ℤ)).trans
    (MulEquiv.coprodCongr (MulEquiv.refl B) coprodIntEquiv)

/-- `⟨K, c, d⟩ = K ∗ F(c, d)` if and only if `c` is free over `K` and `d` is free over `⟨K, c⟩`. -/
theorem injective_lift_pair_iff :
    Injective (Monoid.Coprod.lift K.subtype (FreeGroup.lift ![c, d])) ↔
      FreeOver K c ∧ FreeOver (K ⊔ Subgroup.zpowers c) d := by
  have he : (Monoid.Coprod.lift K.subtype (FreeGroup.lift ![c, d])).comp
      (coprodPairEquiv K).toMonoidHom =
        Monoid.Coprod.lift (Monoid.Coprod.lift K.subtype (zpowersHom U c)) (zpowersHom U d) := by
    refine Monoid.Coprod.hom_ext (Monoid.Coprod.hom_ext rfl (MonoidHom.ext_mint ?_))
      (MonoidHom.ext_mint ?_) <;> simp [coprodPairEquiv, coprodIntEquiv]
  have hi : Injective (Monoid.Coprod.lift K.subtype (FreeGroup.lift ![c, d])) ↔ Injective
      (Monoid.Coprod.lift (Monoid.Coprod.lift K.subtype (zpowersHom U c)) (zpowersHom U d)) := by
    rw [← he, MonoidHom.coe_comp]
    exact (Injective.of_comp_iff' _ (coprodPairEquiv K).bijective).symm
  rw [hi, ← range_lift_zpowersHom]
  constructor
  · intro h
    have hc : FreeOver K c := h.comp Monoid.Coprod.inl_injective
    exact ⟨hc, (FreeOver.range_iff hc).2 h⟩
  · rintro ⟨hc, hd⟩
    exact (FreeOver.range_iff hc).1 hd

/-- In `K ∗ C`, where `C` is an infinite cyclic group with generator `c`, the element `c` is free over `K`. -/
theorem freeOver_coprod {A : Type u} [Group A] :
    FreeOver (Monoid.Coprod.inl : A →* Monoid.Coprod A (Multiplicative ℤ)).range
      (Monoid.Coprod.inr (Multiplicative.ofAdd 1)) := by
  have hl : Monoid.Coprod.lift Monoid.Coprod.inl
      (zpowersHom _ (Monoid.Coprod.inr (Multiplicative.ofAdd 1))) =
        MonoidHom.id (Monoid.Coprod A (Multiplicative ℤ)) := by
    refine Monoid.Coprod.hom_ext rfl (MonoidHom.ext_mint ?_)
    simp
  rw [FreeOver.range_iff Monoid.Coprod.inl_injective, hl]
  exact injective_id

end ECGroups
