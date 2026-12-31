/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.Amalgam.FirstEdge

/-!
# The presentation of a centralizer extension

Let `A ≤ G`. The amalgamated product `G *_A (A × ⟨z⟩)`, where `z` has infinite order, is the group
`⟨G, z | [z, a] = 1 for all a ∈ A⟩`. In terms of subgroups of a group `U`: the subgroup `⟨G, z⟩` is a
centralizer extension of `G` over `A` if and only if the kernel of the canonical homomorphism `G ∗ ⟨z⟩ → U` is
the normal closure of the commutators `[z, a] = z⁻¹ a⁻¹ z a` with `a ∈ A`.
-/

open Function Monoid Monoid.PushoutI

universe u v

namespace ECGroups

variable {U : Type u} [Group U] {G A : Subgroup U} {z : U}

/-- The commutators `[z, a]`, with `a ∈ A`, in the free product of `G` and an infinite cyclic group `⟨z⟩`. -/
private abbrev relators (G A : Subgroup U) : Set (Coprod G (Multiplicative ℤ)) :=
  {x | ∃ a : G, (a : U) ∈ A ∧
    x = (Coprod.inr (.ofAdd 1))⁻¹ * (Coprod.inl a)⁻¹ * Coprod.inr (.ofAdd 1) * Coprod.inl a}

/-- A homomorphism on `G ∗ ⟨z⟩` is trivial on the commutators `[z, a]`, for `a ∈ A`, if and only if the image
of `z` commutes with the image of every element of `A`. -/
private theorem normalClosure_le_ker_iff {V : Type v} [Group V] {φ : Coprod G (Multiplicative ℤ) →* V} :
    Subgroup.normalClosure (relators G A) ≤ φ.ker ↔
      ∀ a : G, (a : U) ∈ A → Commute (φ (.inr (.ofAdd 1))) (φ (.inl a)) := by
  have key : ∀ a : G,
      φ ((Coprod.inr (.ofAdd 1))⁻¹ * (Coprod.inl a)⁻¹ * Coprod.inr (.ofAdd 1) * Coprod.inl a) = 1 ↔
        Commute (φ (.inr (.ofAdd 1))) (φ (.inl a)) := fun a => by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, ← mul_inv_rev, mul_assoc, inv_mul_eq_one, eq_comm]
    exact Iff.rfl
  rw [← Subgroup.normalClosure_subset_iff]
  refine ⟨fun h a ha => (key a).1 (h ⟨a, ha, rfl⟩), ?_⟩
  rintro h _ ⟨a, ha, rfl⟩
  exact (key a).2 (h a ha)

/-- The canonical homomorphism from `G ∗ ⟨z⟩` onto the subgroup `⟨G, z⟩` of `U`. -/
private abbrev toSup (G : Subgroup U) (z : U) :
    Coprod G (Multiplicative ℤ) →* (G ⊔ Subgroup.zpowers z : Subgroup U) :=
  Coprod.lift (Subgroup.inclusion le_sup_left)
    (zpowersHom _ ⟨z, Subgroup.mem_sup_right (Subgroup.mem_zpowers z)⟩)

private theorem coe_toSup (x : Coprod G (Multiplicative ℤ)) :
    (toSup G z x : U) = Coprod.lift G.subtype (zpowersHom U z) x := by
  refine DFunLike.congr_fun (f := (Subgroup.subtype _).comp (toSup G z)) ?_ x
  exact Coprod.hom_ext rfl (MonoidHom.ext_mint (by simp))

/-- In a centralizer extension of `G` over `A` the relations between `z` and the elements of `G` are
consequences of the relations `[z, a] = 1` with `a ∈ A`. -/
private theorem IsCentralizerExtension.ker_eq (h : IsCentralizerExtension G A z) :
    (Coprod.lift G.subtype (zpowersHom U z)).ker = Subgroup.normalClosure (relators G A) := by
  refine le_antisymm (fun x hx => ?_) (normalClosure_le_ker_iff.2 fun a ha => ?_)
  · set q := QuotientGroup.mk' (Subgroup.normalClosure (relators G A)) with hq
    obtain ⟨Φ, hΦ, hΦz⟩ := h.exists_hom (q.comp Coprod.inl) (q (.inr (.ofAdd 1)))
      (normalClosure_le_ker_iff.1 (QuotientGroup.ker_mk' _).ge)
    have hΦq : Φ.comp (toSup G z) = q :=
      Coprod.hom_ext (MonoidHom.ext fun g => hΦ g g.2) (MonoidHom.ext_mint (by simpa using hΦz))
    rw [← QuotientGroup.ker_mk' (Subgroup.normalClosure (relators G A)), MonoidHom.mem_ker, ← hq, ← hΦq]
    have hx' : toSup G z x = 1 := Subtype.ext ((coe_toSup x).trans hx)
    rw [MonoidHom.comp_apply, hx', map_one]
  · simpa [Commute, SemiconjBy] using h.comm a ha

/-- The displayed equality `G *_A (A × ⟨z⟩) = ⟨G, z | [z, a] = 1 for all a ∈ A⟩`. -/
theorem isCentralizerExtension_iff_ker_eq (hAG : A ≤ G) :
    IsCentralizerExtension G A z ↔
      (Coprod.lift G.subtype (zpowersHom U z)).ker = Subgroup.normalClosure
        {x | ∃ a : G, (a : U) ∈ A ∧
          x = (Coprod.inr (.ofAdd 1))⁻¹ * (Coprod.inl a)⁻¹ * Coprod.inr (.ofAdd 1) * Coprod.inl a} := by
  refine ⟨fun h => h.ker_eq, fun hker => ?_⟩
  have hcomm : ∀ a ∈ A, z * a = a * z := fun a ha => by
    simpa using (normalClosure_le_ker_iff.1 hker.ge ⟨a, hAG ha⟩ ha).eq
  refine ⟨hcomm, fun n hn => ?_, ⟨hAG, le_sup_left, ?_⟩⟩
  · -- the projection `G ∗ ⟨z⟩ → ⟨z⟩` is trivial on the commutators
    have hx : Coprod.inr (Multiplicative.ofAdd n) * (Coprod.inl ⟨z ^ n, hAG hn⟩)⁻¹ ∈
        (Coprod.lift G.subtype (zpowersHom U z)).ker := by simp [MonoidHom.mem_ker]
    have hsnd : Subgroup.normalClosure (relators G A) ≤ (Coprod.snd : _ →* Multiplicative ℤ).ker :=
      normalClosure_le_ker_iff.2 fun _ _ => Commute.all _ _
    simpa [MonoidHom.mem_ker] using hsnd (hker.le hx)
  · -- the canonical homomorphism `ψ` from `G ∗ ⟨z⟩` onto the amalgamated product
    have hAL : A ≤ A ⊔ Subgroup.zpowers z := le_sup_left
    let incl : ∀ b, A →* side G (A ⊔ Subgroup.zpowers z) b := fun b => Subgroup.inclusion (le_side hAG hAL b)
    let i : ∀ b, side G (A ⊔ Subgroup.zpowers z) b →* PushoutI incl := fun b => PushoutI.of (φ := incl) b
    let t : side G (A ⊔ Subgroup.zpowers z) false := ⟨z, Subgroup.mem_sup_right (Subgroup.mem_zpowers z)⟩
    let ψ : Coprod G (Multiplicative ℤ) →* PushoutI incl := Coprod.lift (i true) (zpowersHom _ (i false t))
    have hψG : ∀ g : G, ψ (.inl g) = i true g := fun g => Coprod.lift_apply_inl _ _ g
    have hψz : ψ (.inr (.ofAdd 1)) = i false t := (Coprod.lift_apply_inr _ _ _).trans (zpow_one (i false t))
    have hi : ∀ b x, amalgamHom hAG hAL (i b x) = x := fun b x => PushoutI.lift_of (φ := incl) _ _ _ x
    have hiA : ∀ (a : U) (ha : a ∈ A), i true ⟨a, hAG ha⟩ = i false ⟨a, Subgroup.mem_sup_left ha⟩ :=
      fun a ha => (PushoutI.of_apply_eq_base incl true ⟨a, ha⟩).trans
        (PushoutI.of_apply_eq_base incl false ⟨a, ha⟩).symm
    have hψ : (amalgamHom hAG hAL).comp ψ = Coprod.lift G.subtype (zpowersHom U z) :=
      Coprod.hom_ext (MonoidHom.ext fun g => (congrArg _ (hψG g)).trans (hi true g)) <| MonoidHom.ext_mint <|
        ((congrArg _ hψz).trans (hi false t)).trans (by simp [t])
    have hψA : Subgroup.normalClosure (relators G A) ≤ ψ.ker := normalClosure_le_ker_iff.2 fun a ha => by
      rw [hψz, show ψ (.inl a) = i false ⟨a, Subgroup.mem_sup_left ha⟩ from (hψG a).trans (hiA a ha)]
      exact Commute.map (Subtype.ext (hcomm a ha) : Commute t ⟨a, Subgroup.mem_sup_left ha⟩) (i false)
    have hsurj : Surjective ψ := by
      have h1 : ∀ x, i true x ∈ ψ.range := fun x => ⟨_, hψG x⟩
      have h2 : A ⊔ Subgroup.zpowers z ≤ (ψ.range.comap (i false)).map (Subgroup.subtype _) :=
        sup_le (fun a ha => ⟨⟨a, Subgroup.mem_sup_left ha⟩, ⟨_, (hψG _).trans (hiA a ha)⟩, rfl⟩)
          (Subgroup.zpowers_le.2 ⟨t, ⟨_, hψz⟩, rfl⟩)
      intro p
      change p ∈ ψ.range
      induction p using PushoutI.induction_on with
      | of b x =>
        cases b
        · obtain ⟨y, hy, hyx⟩ := h2 x.2
          exact (Subtype.ext hyx : y = x) ▸ hy
        · exact h1 x
      | base a => exact PushoutI.of_apply_eq_base incl true a ▸ h1 _
      | mul p q hp hq => exact mul_mem hp hq
    rw [injective_iff_map_eq_one]
    intro p hp
    obtain ⟨x, rfl⟩ := hsurj p
    refine hψA (hker.le ?_)
    rw [MonoidHom.mem_ker, ← hψ]
    exact hp

end ECGroups
