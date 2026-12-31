/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.Ambient
import ECGroups.EC.Tasks
import ECGroups.SetTheory.CardinalArith
import ECGroups.SetTheory.Transfinite

/-!
# Lemma 3.7 of the paper, in an ambient group

Let `ℵ₀ ≤ κ ≤ χ`, where `χ` is uncountable and `χ ^< κ = χ`, and let `G` be a group of cardinality `χ` whose
abelian subgroups have cardinality at most `κ`. We construct a `κ`-existentially closed group `E ≥ G` of
cardinality `χ` which is an admissible extension of `G`; for `κ = ℵ₀` this is Lemma 3.7. The construction has
two steps: first we pass to the free product `G ∗ F`, where `F` is a free group of rank `χ`; then we solve
successively, along a chain of length `χ`, all the extension problems over the members of the chain.

The second step depends only on two properties of the class to which the members of the chain belong: it is
closed under unions of chains, and the extension problems can be solved in it. Here such classes are called
inductive.
-/

open Cardinal Function Order

universe u v w

namespace ECGroups

variable {U : Type u} [Group U] {κ χ : Cardinal.{u}}

/-! ### Inductive classes -/

/-- A class `𝒦` of subgroups of `U` of cardinality at most `χ` is inductive, with respect to a reflexive and
transitive relation `R` which is finer than the inclusion, if it is closed under unions of chains and if every
extension problem over a member of `𝒦` can be solved in `𝒦`. -/
structure InductiveClass (κ χ : Cardinal.{u}) (𝒦 : Set (Subgroup U)) (R : Subgroup U → Subgroup U → Prop) :
    Prop where
  card_le : ∀ N ∈ 𝒦, #N ≤ χ
  le : ∀ {N P}, R N P → N ≤ P
  refl : ∀ N, R N N
  trans : ∀ {N P Q}, R N P → R P Q → R N Q
  /-- The union of a chain belongs to `𝒦`, and it is an extension of the members of the chain. -/
  union : ∀ {δ : Ordinal.{u}} {N : Ordinal.{u} → Subgroup U}, IsSuccLimit δ → δ.card ≤ χ →
    IsContinuousChain δ N → (∀ α < δ, N α ∈ 𝒦) → (∀ α β, α < β → β < δ → R (N α) (N β)) →
    chainUnion δ N ∈ 𝒦 ∧ ∀ α < δ, R (N α) (chainUnion δ N)
  /-- The extension problem `T` has a solution in an extension of `N`. -/
  solve : ∀ N ∈ 𝒦, ∀ T : ExtTask κ U, T.K ≤ N → ∃ P ∈ 𝒦, R N P ∧ T.SolvedIn P

/-- Transfinite recursion, when the requirement `J i s a` on the term `a = s i` depends only on the terms
`s j` with `j < i`. -/
private theorem exists_seq_of_step {ι : Type v} [LinearOrder ι] [WellFoundedLT ι] {A : Type w} [Nonempty A]
    (J : ι → (ι → A) → A → Prop) (hJ : ∀ i s t a, (∀ j < i, s j = t j) → J i s a → J i t a)
    (hstep : ∀ i s, (∀ j < i, J j s (s j)) → ∃ a, J i s a) : ∃ s, ∀ i, J i s (s i) :=
  exists_transfinite_seq (fun i s => J i s (s i))
    (fun i s t h hs => h i le_rfl ▸ hJ i s t _ (fun j hj => h j hj.le) hs)
    fun i s hs => (hstep i s hs).imp fun a ha => by
      rw [update_self]
      exact hJ i s _ a (fun j hj => (update_of_ne hj.ne a s).symm) ha

namespace InductiveClass

variable {𝒦 : Set (Subgroup U)} {R : Subgroup U → Subgroup U → Prop}

/-- Let at most `χ` extension problems `T N l` be given over every subgroup `N`. Every member `E₀` of `𝒦` is
the first term of a continuous chain of length `χ` in `𝒦`, such that the problems `T (N α) l` over the members
of the chain are solved in members of the chain. -/
private theorem exists_solving_chain (h𝒦 : InductiveClass κ χ 𝒦 R) (hχ : ℵ₀ ≤ χ) {E₀ : Subgroup U}
    (hE₀ : E₀ ∈ 𝒦) {Λ : Type u} [Nonempty Λ] (hΛ : #Λ ≤ χ) (T : Subgroup U → Λ → ExtTask κ U)
    (hT : ∀ N l, (T N l).K ≤ N) :
    ∃ N : Ordinal.{u} → Subgroup U, N 0 = E₀ ∧ IsContinuousChain χ.ord N ∧ (∀ α < χ.ord, N α ∈ 𝒦) ∧
      (∀ α β, α < β → β < χ.ord → R (N α) (N β)) ∧
      ∀ α < χ.ord, ∀ l, ∃ β < χ.ord, (T (N α) l).SolvedIn (N β) := by
  have hlim : IsSuccLimit χ.ord := isSuccLimit_ord hχ
  obtain ⟨a, haσ, ha⟩ := exists_bookkeeping_ord hχ hΛ
  -- the conditions on the group `P = N σ`, when the groups `N τ` with `τ < σ` are given
  let J : Ordinal.{u} → (Ordinal.{u} → Subgroup U) → Subgroup U → Prop := fun σ N P => σ < χ.ord →
    (P ∈ 𝒦 ∧ ∀ τ < σ, R (N τ) P) ∧ (σ = 0 → P = E₀) ∧ (IsSuccLimit σ → P = chainUnion σ N) ∧
      ∀ ρ, σ = succ ρ → (T (N (a ρ).1) (a ρ).2).SolvedIn P
  have hR : ∀ {N : Ordinal.{u} → Subgroup U} {δ}, δ ≤ χ.ord → (∀ σ < δ, J σ N (N σ)) →
      ∀ α β, α ≤ β → β < δ → R (N α) (N β) := by
    intro N δ hδ hN α β hαβ hβ
    rcases hαβ.eq_or_lt with rfl | h
    exacts [h𝒦.refl _, (hN β hβ (hβ.trans_le hδ)).1.2 α h]
  have hchain : ∀ {N : Ordinal.{u} → Subgroup U} {δ}, δ ≤ χ.ord → (∀ σ < δ, J σ N (N σ)) →
      IsContinuousChain δ N := by
    intro N δ hδ hN
    have hmono : ∀ α β, α ≤ β → β < δ → N α ≤ N β := fun α β hαβ hβ => h𝒦.le (hR hδ hN α β hαβ hβ)
    refine ⟨hmono, fun γ hγ hγl x hx => ?_⟩
    rw [(hN γ hγ (hγ.trans_le hδ)).2.2.1 hγl] at hx
    exact (mem_chainUnion hγl.ne_zero fun α β hαβ hβ => hmono α β hαβ (hβ.trans hγ)).1 hx
  obtain ⟨N, hN⟩ : ∃ N, ∀ σ, J σ N (N σ) := by
    refine exists_seq_of_step J (fun σ N N' P h hP hσ => ?_) fun σ N hN => ?_
    · obtain ⟨⟨hP𝒦, hRP⟩, h0, hl, hs⟩ := hP hσ
      refine ⟨⟨hP𝒦, fun τ hτ => h τ hτ ▸ hRP τ hτ⟩, h0,
        fun hσl => (hl hσl).trans (iSup_congr fun α => h α α.2), ?_⟩
      rintro ρ rfl
      rw [← h _ (lt_succ_of_le (haσ ρ))]
      exact hs ρ rfl
    by_cases hσ : σ < χ.ord
    swap
    · exact ⟨E₀, fun h => (hσ h).elim⟩
    rcases Ordinal.zero_or_succ_or_isSuccLimit σ with rfl | ⟨ρ, rfl⟩ | hl
    · exact ⟨E₀, fun _ => ⟨⟨hE₀, fun τ hτ => (not_lt_zero hτ).elim⟩, fun _ => rfl,
        fun h => (h.ne_zero rfl).elim, fun ρ h => (succ_ne_bot ρ h.symm).elim⟩⟩
    · have hρ : ρ < succ ρ := lt_succ ρ
      obtain ⟨P, hP, hNP, hsol⟩ := h𝒦.solve (N ρ) (hN ρ hρ (hρ.trans hσ)).1.1 (T (N (a ρ).1) (a ρ).2)
        ((hT _ _).trans (h𝒦.le (hR hσ.le hN _ _ (haσ ρ) hρ)))
      exact ⟨P, fun _ => ⟨⟨hP, fun τ hτ => h𝒦.trans (hR hσ.le hN _ _ (le_of_lt_succ hτ) hρ) hNP⟩,
        fun h => (succ_ne_bot ρ h).elim, fun h => (h.succ_ne ρ rfl).elim,
        fun ρ' h => succ_injective h ▸ hsol⟩⟩
    · exact ⟨chainUnion σ N, fun _ => ⟨h𝒦.union hl (lt_ord.1 hσ).le (hchain hσ.le hN)
        (fun α hα => (hN α hα (hα.trans hσ)).1.1) fun α β hαβ hβ => hR hσ.le hN α β hαβ.le hβ,
        fun h => (hl.ne_zero h).elim, fun _ => rfl, fun ρ h => (hl.succ_ne ρ h.symm).elim⟩⟩
  refine ⟨N, (hN 0 hlim.bot_lt).2.1 rfl, hchain le_rfl fun σ _ => hN σ, fun α hα => (hN α hα).1.1,
    fun α β hαβ hβ => (hN β hβ).1.2 α hαβ, fun α hα l => ?_⟩
  obtain ⟨σ, -, hσ, hσa⟩ := ha α hα l
  have h := (hN (succ σ) (hlim.succ_lt hσ)).2.2.2 σ rfl
  rw [hσa] at h
  exact ⟨succ σ, hlim.succ_lt hσ, h⟩

/-- Let `χ ^< κ = χ`. Every member of an inductive class has an extension in the class which is
`κ`-existentially closed. -/
theorem exists_isKappaExistentiallyClosed (h𝒦 : InductiveClass κ χ 𝒦 R) (hκ : ℵ₀ ≤ κ) (hχ : ℵ₀ ≤ χ)
    (hpow : χ ^< κ = χ) {E₀ : Subgroup U} (hE₀ : E₀ ∈ 𝒦) :
    ∃ E ∈ 𝒦, R E₀ E ∧ IsKappaExistentiallyClosed κ E := by
  obtain ⟨Λ, T, hΛ, hT, hec⟩ := exists_tasks hκ (le_of_powerlt_eq hχ hpow) hpow U
  rcases isEmpty_or_nonempty Λ with hΛ₀ | hΛ₀
  · exact ⟨E₀, hE₀, h𝒦.refl E₀, hec E₀ fun Y hY _ => ⟨E₀, le_rfl, h𝒦.card_le E₀ hE₀, hY, hΛ₀.elim⟩⟩
  obtain ⟨N, rfl, hN, hN𝒦, hR, hsol⟩ := h𝒦.exists_solving_chain hχ hE₀ hΛ T hT
  have hlim : IsSuccLimit χ.ord := isSuccLimit_ord hχ
  obtain ⟨hE, hNE⟩ := h𝒦.union hlim (card_ord χ).le hN hN𝒦 hR
  refine ⟨chainUnion χ.ord N, hE, hNE 0 hlim.bot_lt, hec _ fun Y hY hYc => ?_⟩
  -- since `κ ≤ cf χ`, fewer than `κ` elements of the union belong to a member of the chain
  obtain ⟨α, hα, hYα⟩ := exists_subset_of_card_lt_cof hN.mono hlim hY
    (hYc.trans_le (le_cof_of_powerlt_eq hχ hpow))
  refine ⟨N α, le_chainUnion hα, h𝒦.card_le _ (hN𝒦 α hα), hYα, fun l => ?_⟩
  obtain ⟨β, hβ, j, hj, hjK, hjN⟩ := hsol α hα l
  exact ⟨j, hj, hjK, hjN.trans (le_chainUnion hβ)⟩

end InductiveClass

/-! ### Admissible extensions -/

variable (amb : Ambient χ U) {G : Subgroup U}

/-- An extension problem over a subgroup `N` of the ambient group is solved by an amalgamated product
`N *_K L`, where `L` is generated by fewer than `κ` elements. -/
theorem Ambient.exists_solution (hκ : ℵ₀ ≤ κ) (hκχ : κ ≤ χ) {N : Subgroup U} (hN : amb.Good N)
    (hNc : #N ≤ χ) (T : ExtTask κ U) (hT : T.K ≤ N) :
    ∃ L : Subgroup U, KGen κ L ∧ IsAmalgam N L T.K ∧ amb.Good (N ⊔ L) ∧ #(N ⊔ L : Subgroup U) ≤ χ ∧
      T.SolvedIn (N ⊔ L) := by
  have hχ : ℵ₀ ≤ χ := hκ.trans hκχ
  have hL : #T.L ≤ χ :=
    (mk_congr Subgroup.topEquiv.toEquiv).symm.trans_le ((T.genL.card_le hκ).trans hκχ)
  obtain ⟨j, hj, hjK, h, hgood⟩ := amb.exists_isAmalgam hχ hN hNc hT T.inj hL
  exact ⟨j.range, by simpa [MonoidHom.range_eq_map] using T.genL.map j, h, hgood,
    (mk_sup_le _ _).trans (max_le hχ (max_le hNc (mk_range_le.trans hL))), j, hj, hjK, le_sup_right⟩

/-- The subgroups of cardinality `χ` of the ambient group whose abelian subgroups have cardinality at most `κ`
form an inductive class, with respect to the admissible extensions; the family of subgroups associated to `N`
consists of all its subgroups of cardinality `χ`. -/
private theorem inductiveClass_adm (hκ : ℵ₀ ≤ κ) (hκχ : κ ≤ χ) (hχ : ℵ₀ < χ) :
    InductiveClass κ χ {N | amb.Good N ∧ #N = χ ∧ AbBound κ N}
      fun N P => Adm κ {B | B ≤ N ∧ #B = χ} N P where
  card_le N hN := hN.2.1.le
  le h := h.le
  refl N := Adm.refl κ _ N
  trans h₁ h₂ := h₁.trans h₂ fun B hB => ⟨hB.1.trans h₁.le, hB.2⟩
  union {δ N} hδ hδχ hN hN𝒦 hadm := by
    have h0 : 0 < δ := hδ.bot_lt
    have h : ∀ α < δ, Adm κ {B | B ≤ N α ∧ #B = χ} (N α) (chainUnion δ N) := fun α hα =>
      Adm.chainUnion (𝓗 := fun α => {B | B ≤ N α ∧ #B = χ}) hκ hδ hN (fun β hβ => (hN𝒦 β hβ).2.2)
        hadm hα
    refine ⟨⟨amb.good_chainUnion hN.mono fun α hα => (hN𝒦 α hα).1, le_antisymm ?_ ?_,
      (h 0 h0).abBound (hN𝒦 0 h0).2.2⟩, h⟩
    · exact mk_chainUnion_le hχ.le hδχ fun α hα => (hN𝒦 α hα).2.1.le
    · exact (hN𝒦 0 h0).2.1.symm.le.trans (mk_le_of_le (le_chainUnion h0))
  solve N hN T hT := by
    obtain ⟨L, hL, h, hgood, hc, hsol⟩ := amb.exists_solution hκ hκχ hN.1 hN.2.1.le T hT
    have hadm : Adm κ {B | B ≤ N ∧ #B = χ} N (N ⊔ L) := Adm.of_isAmalgam hκ h T.genK hL fun B hB =>
      ⟨hB.1, (T.genK.card_lt_of_le hκχ hχ).trans_eq hB.2.symm⟩
    exact ⟨N ⊔ L, ⟨hgood, hc.antisymm (hN.2.1.symm.le.trans (mk_le_of_le le_sup_left)),
      hadm.abBound hN.2.2⟩, hadm, hsol⟩

/-- The free product of `G` and a free group of rank `χ`, in an ambient group. -/
private theorem exists_free_factor (hχ : ℵ₀ ≤ χ) (hG : amb.Good G) (hGc : #G = χ) :
    ∃ F : Subgroup U, IsFreeOfRank F χ ∧ IsAmalgam G F ⊥ ∧ amb.Good (G ⊔ F) := by
  have hF : IsFreeOfRank (FreeGroup χ.out) χ := by simpa using isFreeOfRank_freeGroup χ.out
  obtain ⟨j, hj, -, h, hgood⟩ := amb.exists_isAmalgam hχ hG hGc.le bot_le
    (i := (1 : (⊥ : Subgroup U) →* FreeGroup χ.out)) (injective_of_subsingleton _)
    (isFreeOfRank_mk hχ hF).le
  exact ⟨j.range, isFreeOfRank_of_equiv (MonoidHom.ofInjective hj) hF, h, hgood⟩

/-- Lemma 3.7 for `κ`-existentially closed groups, for a subgroup `G` of an ambient group. Let `ℵ₀ ≤ κ ≤ χ`,
where `χ` is uncountable and `χ ^< κ = χ`. If `G` has cardinality `χ` and its abelian subgroups have
cardinality at most `κ`, then there is an admissible extension `E` of `G` with the same properties which is
`κ`-existentially closed. Moreover, `E` contains a subgroup of the form `G ∗ F`, where `F` is a free group of
rank `χ`. -/
theorem Ambient.exists_kappa_ecExtension (hκ : ℵ₀ ≤ κ) (hκχ : κ ≤ χ) (hχ : ℵ₀ < χ) (hpow : χ ^< κ = χ)
    (hG : amb.Good G) (hGc : #G = χ) (hab : AbBound κ G) {𝓑 : Set (Subgroup U)}
    (h𝓑 : ∀ B ∈ 𝓑, B ≤ G ∧ #B = χ) :
    ∃ E : Subgroup U, amb.Good E ∧ #E = χ ∧ IsKappaExistentiallyClosed κ E ∧ AbBound κ E ∧ Adm κ 𝓑 G E ∧
      ∃ F ≤ E, IsFreeOfRank F χ ∧ IsAmalgam G F ⊥ := by
  -- the free product `G ∗ F`
  obtain ⟨F, hF, hGF, hgood⟩ := exists_free_factor amb hχ.le hG hGc
  have hadm : Adm κ 𝓑 G (G ⊔ F) := by
    refine Adm.of_isAmalgam_bot hκ hGF (abBound_of_isFreeGroup hκ (isFreeOfRank_isFreeGroup hF)) fun B hB =>
      ⟨(h𝓑 B hB).1, ?_⟩
    rintro rfl
    exact (mk_le_aleph0.trans_lt hχ).ne (h𝓑 ⊥ hB).2
  have hc : #(G ⊔ F : Subgroup U) = χ := by
    refine le_antisymm ((mk_sup_le _ _).trans (max_le hχ.le (max_le hGc.le ?_)))
      (hGc.symm.le.trans (mk_le_of_le le_sup_left))
    exact (isFreeOfRank_mk hχ.le hF).le
  -- the `κ`-existentially closed extension of `G ∗ F`
  obtain ⟨E, ⟨hE, hEc, habE⟩, hadmE, hec⟩ :=
    (inductiveClass_adm amb hκ hκχ hχ).exists_isKappaExistentiallyClosed hκ hχ.le hpow
      ⟨hgood, hc, hadm.abBound hab⟩
  exact ⟨E, hE, hEc, hec, habE,
    hadm.trans hadmE fun B hB => ⟨(h𝓑 B hB).1.trans le_sup_left, (h𝓑 B hB).2⟩,
    F, le_sup_right.trans hadmE.le, hF, hGF⟩

/-- Lemma 3.7, for a subgroup `G` of an ambient group. -/
theorem Ambient.exists_ecExtension (hχ : ℵ₀ < χ) (hG : amb.Good G) (hGc : #G = χ) (hab : AbBound ℵ₀ G)
    {𝓑 : Set (Subgroup U)} (h𝓑 : ∀ B ∈ 𝓑, B ≤ G ∧ #B = χ) :
    ∃ E : Subgroup U, amb.Good E ∧ #E = χ ∧ IsExistentiallyClosed E ∧ AbBound ℵ₀ E ∧ Adm ℵ₀ 𝓑 G E ∧
      ∃ F ≤ E, IsFreeOfRank F χ ∧ IsAmalgam G F ⊥ := by
  simpa only [isKappaExistentiallyClosed_aleph0_iff] using
    amb.exists_kappa_ecExtension le_rfl hχ.le hχ (powerlt_aleph0_eq_self hχ.le) hG hGc hab h𝓑

end ECGroups
