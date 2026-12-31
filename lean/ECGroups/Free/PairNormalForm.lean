/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.Free.FreeOver

/-!
# Lemma 4.2 of the paper

Let `G = A ∗ F(c, d)`. If `u ∈ ⟨A, c⟩ \ A` and `v ∈ ⟨A, d⟩ \ A` satisfy `u v ∈ ⟨A, c d⟩` and
`v u ∈ ⟨A, d c⟩`, then `u = p c q` and `v = q⁻¹ d p⁻¹` for some `p, q ∈ A`.

The proof uses the decomposition `⟨A, c, d⟩ = ⟨A, c⟩ *_A ⟨A, d⟩`. With respect to it, every element of
`⟨A, c d⟩ \ A` has a reduced expression whose first factor is in `A c` or in `A d⁻¹`; the length of this
expression is `2` only for the elements of `A c d A` and of `A d⁻¹ c⁻¹ A`.
-/

open Function

universe u v

namespace ECGroups

variable {U : Type u} [Group U] {A : Subgroup U} {c d u v : U}

/-- Two homomorphisms on `⟨A, d⟩` which agree on `A` and at `d` are equal. -/
private theorem hom_ext_sup_zpowers {V : Type v} [Group V]
    {f g : (A ⊔ Subgroup.zpowers d : Subgroup U) →* V}
    (hA : ∀ x : (A ⊔ Subgroup.zpowers d : Subgroup U), (x : U) ∈ A → f x = g x)
    (hd : ∀ x : (A ⊔ Subgroup.zpowers d : Subgroup U), (x : U) = d → f x = g x) : f = g := by
  have h : A ⊔ Subgroup.zpowers d ≤ (f.eqLocus g).map (Subgroup.subtype _) :=
    sup_le (fun a ha => ⟨⟨a, Subgroup.mem_sup_left ha⟩, hA _ ha, rfl⟩)
      (Subgroup.zpowers_le.2 ⟨⟨d, Subgroup.mem_sup_right (Subgroup.mem_zpowers d)⟩, hd _ rfl, rfl⟩)
  ext x
  obtain ⟨y, hy, hyx⟩ := h x.2
  rw [← Subtype.ext hyx]
  exact hy

/-- If `d` is free over `G` and `A ≤ G`, then `⟨G, d⟩ = G *_A ⟨A, d⟩`. -/
theorem FreeOver.isAmalgam_sup {G : Subgroup U} (hd : FreeOver G d) (hA : A ≤ G) :
    IsAmalgam G (A ⊔ Subgroup.zpowers d) A := by
  have hL : A ≤ A ⊔ Subgroup.zpowers d := le_sup_left
  let φ := fun b : Bool => Subgroup.inclusion (le_side hA hL b)
  let o := fun b : Bool => (Monoid.PushoutI.of (φ := φ) b)
  -- the inverse of the canonical homomorphism
  obtain ⟨Φ, hΦG, hΦd⟩ := hd.exists_hom (o true)
    (o false ⟨d, Subgroup.mem_sup_right (Subgroup.mem_zpowers d)⟩)
  have hΦA : Φ.comp (Subgroup.inclusion (sup_le_sup_right hA _)) = o false := by
    refine hom_ext_sup_zpowers (fun x hx => ?_) (fun x hx => ?_)
    · refine (hΦG _ (hA hx)).trans ?_
      exact (Monoid.PushoutI.of_apply_eq_base φ true ⟨x, hx⟩).trans
        (Monoid.PushoutI.of_apply_eq_base φ false ⟨x, hx⟩).symm
    · exact (hΦd _ hx).trans (congrArg (o false) (Subtype.ext hx.symm))
  have key : ∀ p, ∃ h : amalgamHom hA hL p ∈ G ⊔ Subgroup.zpowers d, Φ ⟨_, h⟩ = p := by
    have ho : ∀ (b : Bool) (x : side G (A ⊔ Subgroup.zpowers d) b),
        ∃ h : amalgamHom hA hL (o b x) ∈ G ⊔ Subgroup.zpowers d, Φ ⟨_, h⟩ = o b x := by
      intro b x
      have hx : amalgamHom hA hL (o b x) = x := Monoid.PushoutI.lift_of (φ := φ) _ _ _ x
      rw [hx]
      cases b with
      | true => exact ⟨Subgroup.mem_sup_left x.2, hΦG ⟨x, Subgroup.mem_sup_left x.2⟩ x.2⟩
      | false => exact ⟨sup_le_sup_right hA _ x.2, DFunLike.congr_fun hΦA x⟩
    intro p
    induction p using Monoid.PushoutI.induction_on with
    | of b x => exact ho b x
    | base k => rw [← Monoid.PushoutI.of_apply_eq_base φ true k]; exact ho true _
    | mul x y hx hy =>
      obtain ⟨hx, hx'⟩ := hx
      obtain ⟨hy, hy'⟩ := hy
      rw [map_mul]
      refine ⟨mul_mem hx hy, ?_⟩
      exact (map_mul Φ ⟨_, hx⟩ ⟨_, hy⟩).trans (congrArg₂ (· * ·) hx' hy')
  refine ⟨hA, hL, fun x y hxy => ?_⟩
  obtain ⟨hx, hx'⟩ := key x
  obtain ⟨hy, hy'⟩ := key y
  exact hx'.symm.trans ((congrArg Φ (Subtype.ext hxy)).trans hy')

/-- The element `w` is a product `a * y * w'`, where `w'` has a reduced expression, with respect to `G` and
`L` over `K`, whose first factor is in `side G L (!b)`; if this expression has only one factor, then `w'`
belongs to the coset `z K`. -/
private def StartsWith (G L K : Subgroup U) (b : Bool) (y z a w : U) : Prop :=
  ∃ w' e n, w = a * y * w' ∧ Red G L K (!b) e n w' ∧ (n = 1 → ∃ k ∈ K, w' = z * k)

section

variable {G L K : Subgroup U} {b : Bool} {w y z : U}

private theorem StartsWith.mul_left (h : StartsWith G L K b y z 1 w) (a : U) :
    StartsWith G L K b y z a (a * w) := by
  obtain ⟨w', e, n, rfl, hw', hn⟩ := h
  exact ⟨w', e, n, by group, hw', hn⟩

/-- Multiplication by `y * z` on the left: the only possible cancellation occurs when `w` starts with
`z⁻¹ * y⁻¹`. -/
private theorem StartsWith.step (hG : K ≤ G) (hL : K ≤ L) (hy : y ∈ side G L b) (hyK : y ∉ K)
    (hz : z ∈ side G L (!b)) (hzK : z ∉ K) (hconj : ∀ a ∈ K, z * a * z⁻¹ ∈ K → a = 1)
    (hw : w ∈ K ∨ (∃ a ∈ K, StartsWith G L K b y z a w) ∨
      ∃ a ∈ K, a ≠ 1 ∧ StartsWith G L K (!b) z⁻¹ y⁻¹ a w) :
    StartsWith G L K b y z 1 (y * z * w) := by
  have hK : ∀ b, K ≤ side G L b := le_side hG hL
  rcases hw with hw | ⟨a, ha, w', e, n, rfl, hw', -⟩ | ⟨a, ha, ha1, w', e, n, rfl, hw', -⟩
  · exact ⟨z * w, !b, 1, by group,
      .single (mul_mem hz (hK _ hw)) fun h => hzK ((K.mul_mem_cancel_right hw).1 h),
      fun _ => ⟨w, hw, rfl⟩⟩
  · refine ⟨z * a * (y * w'), e, n + 1 + 1, by group, .cons (mul_mem hz (hK _ ha)) (fun h => hzK
      ((K.mul_mem_cancel_right ha).1 h)) (.cons (by simpa using hy) hyK (by simpa using hw')), ?_⟩
    omega
  · have hn := hw'.pos
    refine ⟨z * a * z⁻¹ * w', e, n + 1, by group, .cons
      (mul_mem (mul_mem hz (hK _ ha)) (inv_mem hz)) (fun h => ha1 (hconj a ha h)) hw', ?_⟩
    omega

/-- Multiplication by a positive power of `y * z` on the left. -/
private theorem StartsWith.step_pow (hG : K ≤ G) (hL : K ≤ L) (hy : y ∈ side G L b) (hyK : y ∉ K)
    (hz : z ∈ side G L (!b)) (hzK : z ∉ K) (hconj : ∀ a ∈ K, z * a * z⁻¹ ∈ K → a = 1)
    (hw : w ∈ K ∨ (∃ a ∈ K, StartsWith G L K b y z a w) ∨
      ∃ a ∈ K, a ≠ 1 ∧ StartsWith G L K (!b) z⁻¹ y⁻¹ a w) (m : ℕ) :
    StartsWith G L K b y z 1 ((y * z) ^ (m + 1) * w) := by
  induction m with
  | zero => simpa using StartsWith.step hG hL hy hyK hz hzK hconj hw
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    exact StartsWith.step hG hL hy hyK hz hzK hconj (.inr (.inl ⟨1, one_mem _, ih⟩))

/-- The normal form of the elements of `⟨K, c * d⟩`, where `c ∈ G`, `d ∈ L` and the subgroups `c⁻¹ K c` and
`d K d⁻¹` intersect `K` trivially. -/
private theorem startsWith_of_mem (hG : K ≤ G) (hL : K ≤ L) {c d : U} (hc : c ∈ G) (hcK : c ∉ K)
    (hd : d ∈ L) (hdK : d ∉ K) (hc' : ∀ a ∈ K, c⁻¹ * a * c ∈ K → a = 1)
    (hd' : ∀ a ∈ K, d * a * d⁻¹ ∈ K → a = 1) (hw : w ∈ K ⊔ Subgroup.zpowers (c * d)) :
    w ∈ K ∨ ∃ a ∈ K, StartsWith G L K true c d a w ∨ StartsWith G L K false d⁻¹ c⁻¹ a w := by
  -- multiplication by a non-trivial power of `c * d`
  have hpow : ∀ {k : ℤ} {w : U}, k ≠ 0 → (w ∈ K ∨ ∃ a ∈ K, a ≠ 1 ∧
      (StartsWith G L K true c d a w ∨ StartsWith G L K false d⁻¹ c⁻¹ a w)) →
      StartsWith G L K true c d 1 ((c * d) ^ k * w) ∨
        StartsWith G L K false d⁻¹ c⁻¹ 1 ((c * d) ^ k * w) := by
    intro k w hk hw
    obtain ⟨m, hm | hm⟩ : ∃ m : ℕ, k = (m + 1 : ℕ) ∨ k = -(m + 1 : ℕ) := ⟨k.natAbs - 1, by omega⟩
    · left
      rw [hm, zpow_natCast]
      refine StartsWith.step_pow hG hL hc hcK hd hdK hd' ?_ m
      rcases hw with hw | ⟨a, ha, ha1, hw | hw⟩
      · exact .inl hw
      · exact .inr (.inl ⟨a, ha, hw⟩)
      · exact .inr (.inr ⟨a, ha, ha1, hw⟩)
    · right
      rw [hm, zpow_neg, zpow_natCast, ← inv_pow, mul_inv_rev]
      refine StartsWith.step_pow hG hL (inv_mem hd) (by simpa using hdK) (inv_mem hc)
        (by simpa using hcK) (by simpa using hc') ?_ m
      rcases hw with hw | ⟨a, ha, ha1, hw | hw⟩
      · exact .inl hw
      · exact .inr (.inr ⟨a, ha, ha1, by simpa using hw⟩)
      · exact .inr (.inl ⟨a, ha, hw⟩)
  -- the elements of `⟨K, c * d⟩` have reduced expressions with respect to `K` and `⟨c * d⟩`
  have hred : ∀ {b e n w}, Red K (Subgroup.zpowers (c * d)) ⊥ b e n w →
      (b = true → w ∈ K ∨ ∃ a ∈ K, a ≠ 1 ∧
        (StartsWith G L K true c d a w ∨ StartsWith G L K false d⁻¹ c⁻¹ a w)) ∧
      (b = false → StartsWith G L K true c d 1 w ∨ StartsWith G L K false d⁻¹ c⁻¹ 1 w) := by
    intro b e n w h
    induction h with
    | @single b x hx hx1 =>
      refine ⟨?_, ?_⟩
      · rintro rfl
        exact .inl hx
      · rintro rfl
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
        have hk : k ≠ 0 := by rintro rfl; simp at hx1
        simpa using hpow hk (.inl (one_mem K))
    | @cons b e n x y hx hx1 _ ih =>
      refine ⟨?_, ?_⟩
      · rintro rfl
        refine .inr ⟨x, hx, by simpa using hx1, ?_⟩
        exact (ih.2 rfl).imp (·.mul_left x) (·.mul_left x)
      · rintro rfl
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
        have hk : k ≠ 0 := by rintro rfl; simp at hx1
        exact hpow hk (ih.1 rfl)
  rcases exists_red bot_le bot_le hw with hw | ⟨b, e, n, hw⟩
  · rw [Subgroup.mem_bot.1 hw]
    exact .inl (one_mem K)
  · cases b with
    | true => exact ((hred hw).1 rfl).imp_right fun ⟨a, ha, _, h⟩ => ⟨a, ha, h⟩
    | false => exact .inr ⟨1, one_mem K, (hred hw).2 rfl⟩

/-- If the product of `u ∈ G \ K` and `v ∈ L \ K` belongs to `⟨K, c * d⟩`, then `u = p c q` and
`v = q⁻¹ d r` for some `p, q, r ∈ K`. -/
private theorem exists_eq_of_mul_mem (h : IsAmalgam G L K) {c d u v : U} (hc : c ∈ G) (hcK : c ∉ K)
    (hd : d ∈ L) (hdK : d ∉ K) (hc' : ∀ a ∈ K, c⁻¹ * a * c ∈ K → a = 1)
    (hd' : ∀ a ∈ K, d * a * d⁻¹ ∈ K → a = 1) (hu : u ∈ G) (huK : u ∉ K) (hv : v ∈ L) (hvK : v ∉ K)
    (huv : u * v ∈ K ⊔ Subgroup.zpowers (c * d)) :
    ∃ p ∈ K, ∃ q ∈ K, ∃ r ∈ K, u = p * c * q ∧ v = q⁻¹ * d * r := by
  have hred : Red G L K true false 2 (u * v) := .cons hu huK (.single hv hvK)
  rcases startsWith_of_mem h.le_left h.le_right hc hcK hd hdK hc' hd' huv with
    hw | ⟨a, ha, ⟨w', e, n, heq, hw', hn⟩ | ⟨w', e, n, heq, hw', -⟩⟩
  · exact absurd hw (h.notMem_of_red hred)
  · have hw : Red G L K true e (n + 1) (u * v) := by
      rw [heq]
      exact .cons (mul_mem (h.le_left ha) hc) (fun h' => hcK ((K.mul_mem_cancel_left ha).1 h')) hw'
    obtain ⟨r, hr, rfl⟩ := hn (by have := (h.red_unique hred hw).2.2; omega)
    have hq : (a * c)⁻¹ * u = d * r * v⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq, heq]
    have hqK : (a * c)⁻¹ * u ∈ K := by
      rw [← h.inf_eq]
      refine Subgroup.mem_inf.2 ⟨mul_mem (inv_mem (mul_mem (h.le_left ha) hc)) hu, ?_⟩
      rw [hq]
      exact mul_mem (mul_mem hd (h.le_right hr)) (inv_mem hv)
    refine ⟨a, ha, _, hqK, r, hr, by group, ?_⟩
    rw [hq]
    group
  · have hw : Red G L K false e (n + 1) (u * v) := by
      rw [heq]
      exact .cons (mul_mem (h.le_right ha) (inv_mem hd)) (fun h' => hdK (by
        simpa using (K.mul_mem_cancel_left ha).1 h')) hw'
    exact absurd (h.red_unique hred hw).1 (by simp)

end

/-- Lemma 4.2, for a subgroup `A` of a group `U` and elements `c`, `d` such that
`⟨A, c, d⟩ = A ∗ F(c, d)`. -/
theorem pair_normal_form (hc : FreeOver A c) (hd : FreeOver (A ⊔ Subgroup.zpowers c) d)
    (hu : u ∈ A ⊔ Subgroup.zpowers c) (huA : u ∉ A) (hv : v ∈ A ⊔ Subgroup.zpowers d) (hvA : v ∉ A)
    (huv : u * v ∈ A ⊔ Subgroup.zpowers (c * d)) (hvu : v * u ∈ A ⊔ Subgroup.zpowers (d * c)) :
    ∃ p ∈ A, ∃ q ∈ A, u = p * c * q ∧ v = q⁻¹ * d * p⁻¹ := by
  have hdA : FreeOver A d := hd.mono le_sup_left
  have h : IsAmalgam (A ⊔ Subgroup.zpowers c) (A ⊔ Subgroup.zpowers d) A :=
    hd.isAmalgam_sup le_sup_left
  have hcG : c ∈ A ⊔ Subgroup.zpowers c := Subgroup.mem_sup_right (Subgroup.mem_zpowers c)
  have hdL : d ∈ A ⊔ Subgroup.zpowers d := Subgroup.mem_sup_right (Subgroup.mem_zpowers d)
  have hc' : ∀ a ∈ A, c * a * c⁻¹ ∈ A → a = 1 := fun a ha h =>
    hc.inv.eq_one_of_conj_mem ha (by simpa using h)
  have hd' : ∀ a ∈ A, d * a * d⁻¹ ∈ A → a = 1 := fun a ha h =>
    hdA.inv.eq_one_of_conj_mem ha (by simpa using h)
  obtain ⟨p, hp, q, hq, r, hr, rfl, rfl⟩ := exists_eq_of_mul_mem h hcG hc.notMem hdL hdA.notMem
    (fun a ha => hc.eq_one_of_conj_mem ha) hd' hu huA hv hvA huv
  obtain ⟨p', hp', q', hq', r', hr', h₁, h₂⟩ := exists_eq_of_mul_mem h.symm hdL hdA.notMem hcG hc.notMem
    (fun a ha => hdA.eq_one_of_conj_mem ha) hc' hv hvA hu huA hvu
  obtain ⟨-, rfl⟩ := hdA.mul_mul_inj (inv_mem hq) hr hp' hq' h₁
  obtain ⟨rfl, -⟩ := hc.mul_mul_inj hp hq (inv_mem hq') hr' h₂
  exact ⟨_, hp, q, hq, rfl, by rw [inv_inv]⟩

end ECGroups
