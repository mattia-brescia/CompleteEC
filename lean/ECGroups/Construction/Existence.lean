/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.Construction.ECExtension
import ECGroups.EC.Necessity

/-!
# Existence of `κ`-existentially closed groups

Let `κ` and `χ` be infinite cardinals. There is a `κ`-existentially closed group of cardinality `χ` if and
only if `χ ^< κ = χ`. The introduction of the paper quotes cases of this theorem from Kaya, Kegel and
Kuzucuoğlu and from Corson and Shelah. The condition is necessary by Proposition 2.2. If it is satisfied, we
prove that every group of cardinality at most `χ` embeds in a `κ`-existentially closed group of cardinality
`χ`. The construction is the one of Lemma 3.7, but nothing is required of the extensions except the inclusion;
hence it includes the case `κ = χ = ℵ₀`.
-/

open Cardinal Function

universe u

namespace ECGroups

variable {κ χ : Cardinal.{u}}

/-- The subgroups of cardinality at most `χ` of an ambient group form an inductive class, with respect to the
inclusion. -/
private theorem inductiveClass_le {U : Type u} [Group U] (amb : Ambient χ U) (hκ : ℵ₀ ≤ κ) (hκχ : κ ≤ χ) :
    InductiveClass κ χ {N | amb.Good N ∧ #N ≤ χ} (· ≤ ·) where
  card_le N hN := hN.2
  le h := h
  refl N := le_rfl
  trans h₁ h₂ := h₁.trans h₂
  union hδ hδχ hN hN𝒦 _ :=
    ⟨⟨amb.good_chainUnion hN.mono fun α hα => (hN𝒦 α hα).1,
      mk_chainUnion_le (hκ.trans hκχ) hδχ fun α hα => (hN𝒦 α hα).2⟩, fun α hα => le_chainUnion hα⟩
  solve N hN T hT := by
    obtain ⟨L, -, -, hgood, hc, hsol⟩ := amb.exists_solution hκ hκχ hN.1 hN.2 T hT
    exact ⟨N ⊔ L, ⟨hgood, hc⟩, le_sup_left, hsol⟩

/-- Let `κ` and `χ` be infinite cardinals such that `χ ^< κ = χ`. Every group of cardinality at most `χ`
embeds in a `κ`-existentially closed group of cardinality `χ`. -/
theorem exists_embedding_isKappaExistentiallyClosed (hκ : ℵ₀ ≤ κ) (hχ : ℵ₀ ≤ χ) (hpow : χ ^< κ = χ)
    (G : Type u) [Group G] (hG : #G ≤ χ) :
    ∃ (E : Type u) (_ : Group E) (e : G →* E), Injective e ∧ IsKappaExistentiallyClosed κ E ∧ #E = χ := by
  obtain ⟨U, _, ⟨amb⟩⟩ := exists_ambient χ hχ
  -- the direct product of `G` and a free group of rank `χ` has cardinality `χ`
  have hF : #(FreeGroup χ.out) = χ := isFreeOfRank_mk hχ (by simpa using isFreeOfRank_freeGroup χ.out)
  have hGF : #(G × FreeGroup χ.out) = χ := by
    rw [mk_prod, lift_id, lift_id, hF, mul_eq_right hχ hG (mk_ne_zero G)]
  obtain ⟨j, hj, hgood⟩ := amb.exists_embedding hχ (G × FreeGroup χ.out) hGF.le
  have hjc : #j.range = χ := (mk_congr (MonoidHom.ofInjective hj).toEquiv).symm.trans hGF
  obtain ⟨E, ⟨-, hEc⟩, hjE, hE⟩ := (inductiveClass_le amb hκ (le_of_powerlt_eq hχ hpow))
    |>.exists_isKappaExistentiallyClosed hκ hχ hpow ⟨hgood, hjc.le⟩
  refine ⟨E, inferInstance, (j.codRestrict E fun x => hjE ⟨x, rfl⟩).comp (MonoidHom.inl _ _), ?_, hE,
    hEc.antisymm (hjc.symm.le.trans (mk_le_of_le hjE))⟩
  exact fun x y h => congrArg Prod.fst (hj (congrArg Subtype.val h))

/-- Let `κ` and `χ` be infinite cardinals. There is a `κ`-existentially closed group of cardinality `χ` if and
only if `χ ^< κ = χ`. -/
theorem exists_isKappaExistentiallyClosed_iff (κ χ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (hχ : ℵ₀ ≤ χ) :
    (∃ (G : Type u) (_ : Group G), IsKappaExistentiallyClosed κ G ∧ #G = χ) ↔ χ ^< κ = χ := by
  refine ⟨?_, fun hpow => ?_⟩
  · rintro ⟨G, _, hG, rfl⟩
    have : Infinite G := infinite_iff.2 hχ
    exact hG.powerlt_eq hκ
  · obtain ⟨E, _, -, -, hE, hEc⟩ := exists_embedding_isKappaExistentiallyClosed hκ hχ hpow PUnit
      (mk_le_aleph0.trans hχ)
    exact ⟨E, inferInstance, hE, hEc⟩

end ECGroups
