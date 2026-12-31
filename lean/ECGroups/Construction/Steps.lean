/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.Ambient
import ECGroups.Rigidity.Separation
import ECGroups.Rigidity.RigidFamily

/-!
# Propositions 4.5 and 4.7 of the paper, in an ambient group

These are the two extensions used at the successor stages of the transfinite constructions. The statements of
the paper, for abstract groups, are deduced in `ECGroups.Paper.Section4`.
-/

open Cardinal Function

universe u

namespace ECGroups

variable {U : Type u} [Group U] {κ θ : Cardinal.{u}} (amb : Ambient θ U) {H N : Subgroup U}

private theorem mk_sup_zpowers_eq (hθ : ℵ₀ ≤ θ) (hNc : #N = θ) (z : U) :
    #(N ⊔ Subgroup.zpowers z : Subgroup U) = θ :=
  le_antisymm ((mk_sup_zpowers_le N z).trans (max_le hθ hNc.le))
    (hNc.symm.le.trans (mk_le_of_le le_sup_left))

/-- Proposition 4.5: the extension which prevents a non-inner automorphism `f` of `H` from being extended.
The new element `z` centralizes `A`, but the centralizer of `f(A)` is contained in `H`. -/
theorem Ambient.exists_kill (hκ : ℵ₀ ≤ κ) (hθ : ℵ₀ < θ) (hN : amb.Good N) (hNc : #N = θ)
    (htr : H ≤ₜᵣ N) (hH : FreeExtensionProperty θ H) (f : MulAut H) (hf : ¬ IsInner f)
    {𝓑 : Set (Subgroup U)} (h𝓑c : #𝓑 ≤ θ) (h𝓑 : ∀ B ∈ 𝓑, B ≤ N ∧ #B = θ) :
    ∃ (A : Subgroup H) (z : U), IsFreeOfRank A θ ∧
      IsCentralizerExtension N (A.map H.subtype) z ∧
      amb.Good (N ⊔ Subgroup.zpowers z) ∧ #(N ⊔ Subgroup.zpowers z : Subgroup U) = θ ∧
      Adm κ 𝓑 N (N ⊔ Subgroup.zpowers z) ∧ z ∉ N ∧ #(autImage f A) = θ ∧ (∀ a ∈ A, z * a = a * z) ∧
      ∀ x ∈ N ⊔ Subgroup.zpowers z, (∀ a ∈ autImage f A, x * a = a * x) → x ∈ H := by
  obtain ⟨A, hA, hcen, hfA, hBA⟩ := separation hθ hNc htr hH f hf h𝓑c (fun B : 𝓑 => (B : Subgroup U))
    fun B => (h𝓑 B B.2).2
  obtain ⟨z, hz, hgood⟩ := amb.exists_isCentralizerExtension hθ.le hN hNc.le
    ((Subgroup.map_subtype_le A).trans htr.1)
  have hfree : IsFreeGroup (A.map H.subtype) :=
    isFreeOfRank_isFreeGroup (isFreeOfRank_of_equiv (A.equivMapOfInjective _ H.subtype_injective) hA)
  have hfAN : autImage f A ≤ N := (autImage_le f A).trans htr.1
  -- the extension is admissible also with respect to the subgroup `f(A)`
  have hadm : Adm κ (insert (autImage f A) 𝓑) N (N ⊔ Subgroup.zpowers z) := by
    refine Adm.of_isCentralizerExtension hκ hz hfree ?_
    rintro B (rfl | hB)
    · exact ⟨hfAN, hfA⟩
    · exact ⟨(h𝓑 B hB).1, hBA ⟨B, hB⟩⟩
  refine ⟨A, z, hA, hz, hgood, mk_sup_zpowers_eq hθ.le hNc z, hadm.mono (Set.subset_insert _ _),
    hz.notMem, (mk_autImage f A).trans (isFreeOfRank_mk hθ.le hA), fun a ha => hz.comm _ ⟨a, ha, rfl⟩,
    fun x hx h => hcen x (hadm.transporter _ (Set.mem_insert _ _) x hx fun b hb => ?_) h⟩
  rw [mul_assoc, ← h b hb, inv_mul_cancel_left]
  exact hfAN hb

/-- Let `D i`, for `i < n`, be free subgroups of `N` which contain no conjugate in `N` of the subgroups in
`𝓑`. By `n` successive centralizer extensions we obtain an admissible extension of `N` which contains elements
`z i` with `C_N(z i) = D i`. (Every step is a centralizer extension of the preceding group, in which the
centralizer of the new element is `D i` too, by `IsCentralizerExtension.commute_iff`.) -/
theorem Ambient.exists_iterated_centralizerExtension (hκ : ℵ₀ ≤ κ) (hθ : ℵ₀ ≤ θ) (hN : amb.Good N)
    (hNc : #N = θ) {𝓑 : Set (Subgroup U)} (h𝓑 : ∀ B ∈ 𝓑, B ≤ N) (n : ℕ) (D : Fin n → Subgroup U)
    (hDN : ∀ i, D i ≤ N) (hD : ∀ i, IsFreeGroup (D i))
    (h𝓑D : ∀ i, ∀ B ∈ 𝓑, ∀ g ∈ N, ¬ ∀ b ∈ B, g⁻¹ * b * g ∈ D i) :
    ∃ (P : Subgroup U) (z : Fin n → U), amb.Good P ∧ #P = θ ∧ Adm κ 𝓑 N P ∧
      ∀ i, z i ∈ P ∧ ∀ g ∈ N, z i * g = g * z i ↔ g ∈ D i := by
  induction n with
  | zero => exact ⟨N, Fin.elim0, hN, hNc, Adm.refl κ 𝓑 N, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨P, z, hP, hPc, hadm, hz⟩ := ih (fun i => D i.castSucc) (fun i => hDN _) (fun i => hD _)
      fun i => h𝓑D _
    obtain ⟨t, ht, hgood⟩ := amb.exists_isCentralizerExtension hθ hP hPc.le
      ((hDN (Fin.last n)).trans hadm.le)
    -- if `g ∈ P` and `B ^ g ≤ D i ≤ N`, then `g ∈ N`, contrary to the hypothesis on `D i`
    have hadm' : Adm κ 𝓑 P (P ⊔ Subgroup.zpowers t) := by
      refine Adm.of_isCentralizerExtension hκ ht (hD _) fun B hB => ⟨(h𝓑 B hB).trans hadm.le, ?_⟩
      intro g hg h
      exact h𝓑D _ B hB g (hadm.transporter B hB g hg fun b hb => hDN _ (h b hb)) h
    refine ⟨P ⊔ Subgroup.zpowers t, Fin.snoc z t, hgood, mk_sup_zpowers_eq hθ hPc t,
      hadm.trans hadm' le_rfl, ?_⟩
    rw [Fin.forall_fin_succ']
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    exact ⟨fun i => ⟨Subgroup.mem_sup_left (hz i).1, (hz i).2⟩,
      Subgroup.mem_sup_right (Subgroup.mem_zpowers t), fun g hg => ht.commute_iff (hadm.le hg)⟩

/-- Proposition 4.7: the extension obtained by adjoining five elements whose centralizers in `H` are the
subgroups given by Lemma 4.6. -/
theorem Ambient.exists_rigid (hκ : ℵ₀ ≤ κ) (hθ : ℵ₀ < θ) (hN : amb.Good N) (hNc : #N = θ)
    (hHN : H ≤ N) (hH : FreeExtensionProperty θ H)
    {𝓑 : Set (Subgroup U)} (h𝓑c : #𝓑 ≤ θ) (h𝓑 : ∀ B ∈ 𝓑, B ≤ N ∧ #B = θ) :
    ∃ (P : Subgroup U) (z : Fin 5 → U), amb.Good P ∧ #P = θ ∧ Adm κ 𝓑 N P ∧ (∀ i, z i ∈ P) ∧
      ∀ f : MulAut H, (∀ i, (centralizerIn H (z i)).map f.toMonoidHom = centralizerIn H (z i)) →
        f = 1 := by
  obtain ⟨D, hD, h𝓑D, hrigid⟩ := rigid_family hθ hNc hH h𝓑c (fun B : 𝓑 => (B : Subgroup U))
    fun B => (h𝓑 B B.2).2
  have hfree : ∀ i, IsFreeGroup ((D i).map H.subtype) := fun i =>
    have := hD i
    IsFreeGroup.ofMulEquiv ((D i).equivMapOfInjective _ H.subtype_injective)
  obtain ⟨P, z, hP, hPc, hadm, hz⟩ := amb.exists_iterated_centralizerExtension hκ hθ.le hN hNc
    (fun B hB => (h𝓑 B hB).1) 5 (fun i => (D i).map H.subtype)
    (fun i => (Subgroup.map_subtype_le _).trans hHN) hfree fun i B hB => h𝓑D i ⟨B, hB⟩
  have hcen : ∀ i, centralizerIn H (z i) = D i := fun i => by
    ext h
    simp only [centralizerIn, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff,
      Set.mem_singleton_iff, forall_eq]
    exact ((hz i).2 h (hHN h.2)).trans (Subgroup.mem_map_iff_mem H.subtype_injective)
  refine ⟨P, z, hP, hPc, hadm, fun i => (hz i).1, fun f hf => hrigid f fun i => ?_⟩
  simpa only [hcen] using hf i

end ECGroups
