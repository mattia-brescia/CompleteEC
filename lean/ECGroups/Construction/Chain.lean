/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.Ambient
import ECGroups.SetTheory.Transfinite

/-!
# Chains of admissible extensions

This file contains the general form of the transfinite constructions of the paper: a chain of admissible
extensions exists as soon as each successor stage can be constructed.
-/

open Cardinal Function Order

universe u w

namespace ECGroups

variable {U : Type u} [Group U] {κ θ : Cardinal.{u}}

/-- The family of the subgroups which are protected from the stage `α` on: the subgroups in a given set `𝓑`,
the groups `N β` and the subgroups `B β`, for `β ≤ α`. -/
def protectedFam (𝓑 : Set (Subgroup U)) (N B : Ordinal.{u} → Subgroup U) (α : Ordinal.{u}) :
    Set (Subgroup U) :=
  𝓑 ∪ (N '' Set.Iic α ∪ B '' Set.Iic α)

/-- The conditions satisfied at the stage `σ` by the chains of subgroups of the ambient group. -/
structure ChainAt (κ : Cardinal.{u}) (amb : Ambient θ U) (𝓑 : Set (Subgroup U))
    (N B : Ordinal.{u} → Subgroup U) (σ : Ordinal.{u}) : Prop where
  good : amb.Good (N σ)
  card_eq : #(N σ) = θ
  abBound : AbBound κ (N σ)
  le : B σ ≤ N σ
  card_eq' : #(B σ) = θ
  adm : ∀ α < σ, Adm κ (protectedFam 𝓑 N B α) (N α) (N σ)
  continuous : IsSuccLimit σ → ∀ x ∈ N σ, ∃ α < σ, x ∈ N α

section Families

variable {𝓑 : Set (Subgroup U)} {N B N' B' : Ordinal.{u} → Subgroup U} {α β σ : Ordinal.{u}}

theorem protectedFam_congr (h : ∀ τ ≤ α, N τ = N' τ ∧ B τ = B' τ) :
    protectedFam 𝓑 N B α = protectedFam 𝓑 N' B' α := by
  unfold protectedFam
  rw [Set.image_congr fun τ hτ => (h τ hτ).1, Set.image_congr fun τ hτ => (h τ hτ).2]

theorem protectedFam_mono (h : α ≤ β) : protectedFam 𝓑 N B α ⊆ protectedFam 𝓑 N B β :=
  Set.union_subset_union_right _ <| Set.union_subset_union
    (Set.image_mono (Set.Iic_subset_Iic.2 h)) (Set.image_mono (Set.Iic_subset_Iic.2 h))

theorem subset_protectedFam : 𝓑 ⊆ protectedFam 𝓑 N B α := Set.subset_union_left

theorem mem_protectedFam_left (h : β ≤ α) : N β ∈ protectedFam 𝓑 N B α :=
  Or.inr (Or.inl ⟨β, h, rfl⟩)

theorem mem_protectedFam_right (h : β ≤ α) : B β ∈ protectedFam 𝓑 N B α :=
  Or.inr (Or.inr ⟨β, h, rfl⟩)

variable {amb : Ambient θ U}

theorem ChainAt.congr (h : ∀ τ ≤ σ, N τ = N' τ ∧ B τ = B' τ) (hc : ChainAt κ amb 𝓑 N B σ) :
    ChainAt κ amb 𝓑 N' B' σ where
  good := (h σ le_rfl).1 ▸ hc.good
  card_eq := (h σ le_rfl).1 ▸ hc.card_eq
  abBound := (h σ le_rfl).1 ▸ hc.abBound
  le := (h σ le_rfl).1 ▸ (h σ le_rfl).2 ▸ hc.le
  card_eq' := (h σ le_rfl).2 ▸ hc.card_eq'
  adm α hα := by
    rw [← protectedFam_congr fun τ hτ => h τ (hτ.trans hα.le), ← (h σ le_rfl).1, ← (h α hα.le).1]
    exact hc.adm α hα
  continuous hσ x hx := by
    rw [← (h σ le_rfl).1] at hx
    obtain ⟨α, hα, hxα⟩ := hc.continuous hσ x hx
    exact ⟨α, hα, (h α hα.le).1 ▸ hxα⟩

/-- Along a chain of admissible extensions the groups are increasing. -/
theorem ChainAt.mono (hc : ∀ τ ≤ σ, ChainAt κ amb 𝓑 N B τ) (hαβ : α ≤ β) (hβ : β ≤ σ) : N α ≤ N β := by
  rcases hαβ.eq_or_lt with rfl | h
  · exact le_rfl
  · exact ((hc β hβ).adm α h).le

theorem isContinuousChain_of_chainAt (hc : ∀ τ < σ, ChainAt κ amb 𝓑 N B τ) :
    IsContinuousChain σ N where
  mono _ β hαβ hβ := ChainAt.mono (σ := β) (fun τ hτ => hc τ (hτ.trans_lt hβ)) hαβ le_rfl
  continuous γ hγ hγl x hx := (hc γ hγ).continuous hγl x hx

/-- The members of the family protected at the stage `σ` are subgroups of `N σ` of cardinality `θ`. -/
theorem ChainAt.mem_protectedFam (hc : ∀ τ ≤ σ, ChainAt κ amb 𝓑 N B τ)
    (h𝓑 : ∀ B ∈ 𝓑, B ≤ N 0 ∧ #B = θ) {H : Subgroup U} (hH : H ∈ protectedFam 𝓑 N B σ) :
    H ≤ N σ ∧ #H = θ := by
  rcases hH with hH | ⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩
  · exact ⟨(h𝓑 H hH).1.trans (ChainAt.mono hc zero_le le_rfl), (h𝓑 H hH).2⟩
  · exact ⟨ChainAt.mono hc hτ le_rfl, (hc τ hτ).card_eq⟩
  · exact ⟨(hc τ hτ).le.trans (ChainAt.mono hc hτ le_rfl), (hc τ hτ).card_eq'⟩

theorem mk_protectedFam_le (hθ : ℵ₀ ≤ θ) (hσ : σ < (succ θ).ord) (h𝓑 : #𝓑 ≤ θ) :
    #(protectedFam 𝓑 N B σ) ≤ θ := by
  refine (mk_union_le _ _).trans ?_
  refine (add_le_add h𝓑 ((mk_union_le _ _).trans
    (add_le_add (mk_image_Iic_le hθ hσ N) (mk_image_Iic_le hθ hσ B)))).trans ?_
  rw [add_eq_self hθ, add_eq_self hθ]

/-- The union of a chain of admissible extensions, at a limit stage. -/
theorem chainAt_limit (hκ : ℵ₀ ≤ κ) (hθ : ℵ₀ ≤ θ) (hσ : IsSuccLimit σ) (hσθ : σ < (succ θ).ord)
    (hc : ∀ τ < σ, ChainAt κ amb 𝓑 N B τ) (hN : N σ = chainUnion σ N) (hB : B σ = N σ) :
    ChainAt κ amb 𝓑 N B σ := by
  have hchain := isContinuousChain_of_chainAt hc
  have hσ0 : 0 < σ := hσ.bot_lt
  have hcard : #(N σ) = θ := by
    refine le_antisymm ?_ ?_
    · rw [hN]
      exact mk_chainUnion_le hθ (card_le_of_lt_ord_succ hσθ) fun α hα => (hc α hα).card_eq.le
    · rw [← (hc 0 hσ0).card_eq, hN]
      exact mk_le_of_le (le_chainUnion hσ0)
  refine ⟨?_, hcard, ?_, hB.le, hB ▸ hcard, ?_, ?_⟩
  · rw [hN]
    exact amb.good_chainUnion hchain.mono fun α hα => (hc α hα).good
  · rw [hN]
    exact limit_abBound hκ hσ hchain (fun α hα => (hc α hα).abBound)
      fun α β hαβ hβ C hC hcomm hs x hx hxC =>
        ((hc β hβ).adm α hαβ).centralizer C hC hcomm hs x hx hxC
  · intro α hα
    rw [hN]
    exact Adm.chainUnion (𝓗 := protectedFam 𝓑 N B) hκ hσ hchain (fun α hα => (hc α hα).abBound)
      (fun α β hαβ hβ => (hc β hβ).adm α hαβ) hα
  · intro _ x hx
    rw [hN] at hx
    exact (mem_chainUnion hσ0.ne' hchain.mono).1 hx

end Families

/-- Existence of chains of admissible extensions of length `δ ≤ θ⁺`. At the stage `σ + 1` one has to satisfy a
requirement `R σ`, which depends on the groups `N τ`, on the protected subgroups `B τ` and on the additional
data `d τ`, for `τ ≤ σ + 1`. -/
theorem exists_chain (hκ : ℵ₀ ≤ κ) (hκθ : κ ≤ θ) (amb : Ambient θ U) {D : Type w} [Nonempty D]
    {δ : Ordinal.{u}} (hδ : δ ≤ (succ θ).ord) {N₀ : Subgroup U} (hN₀ : amb.Good N₀) (hN₀c : #N₀ = θ)
    (hN₀ab : AbBound κ N₀) {𝓑 : Set (Subgroup U)} (h𝓑 : ∀ B ∈ 𝓑, B ≤ N₀ ∧ #B = θ) (h𝓑c : #𝓑 ≤ θ)
    (R : Ordinal.{u} → (Ordinal.{u} → Subgroup U) → (Ordinal.{u} → Subgroup U) →
      (Ordinal.{u} → D) → Prop)
    (hR : ∀ σ N B d N' B' d', (∀ τ ≤ succ σ, N τ = N' τ ∧ B τ = B' τ ∧ d τ = d' τ) →
      R σ N B d → R σ N' B' d')
    (hstep : ∀ σ, succ σ < δ → ∀ N B d, (∀ τ ≤ σ, ChainAt κ amb 𝓑 N B τ) → (∀ τ < σ, R τ N B d) →
      (∀ H ∈ protectedFam 𝓑 N B σ, H ≤ N σ ∧ #H = θ) → #(protectedFam 𝓑 N B σ) ≤ θ →
      ∃ (P B' : Subgroup U) (e : D), amb.Good P ∧ #P = θ ∧ B' ≤ P ∧ #B' = θ ∧
        Adm κ (protectedFam 𝓑 N B σ) (N σ) P ∧
        R σ (update N (succ σ) P) (update B (succ σ) B') (update d (succ σ) e)) :
    ∃ (N B : Ordinal.{u} → Subgroup U) (d : Ordinal.{u} → D), N 0 = N₀ ∧
      (∀ σ < δ, ChainAt κ amb 𝓑 N B σ) ∧ ∀ σ, succ σ < δ → R σ N B d := by
  classical
  have hθ : ℵ₀ ≤ θ := hκ.trans hκθ
  -- the requirement at the stage `σ`, for a triple of sequences
  let J : Ordinal.{u} → (Ordinal.{u} → Subgroup U × Subgroup U × D) → Prop := fun σ s =>
    (σ = 0 → (s 0).1 = N₀) ∧ (σ < δ →
      ChainAt κ amb 𝓑 (fun τ => (s τ).1) (fun τ => (s τ).2.1) σ ∧
      ∀ τ, σ = succ τ → R τ (fun τ => (s τ).1) (fun τ => (s τ).2.1) (fun τ => (s τ).2.2))
  obtain ⟨d₀⟩ : Nonempty D := inferInstance
  have key : ∃ s, ∀ σ, J σ s := by
    have : Nonempty (Subgroup U × Subgroup U × D) := ⟨(N₀, N₀, d₀)⟩
    refine exists_transfinite_seq J ?_ ?_
    · -- locality
      rintro σ s t hst ⟨h0, h⟩
      refine ⟨fun hσ => ?_, fun hσ => ⟨?_, fun τ hτ => ?_⟩⟩
      · rw [← hst 0 zero_le]
        exact h0 hσ
      · exact (h hσ).1.congr fun τ hτ => by simp [hst τ hτ]
      · exact hR τ _ _ _ _ _ _ (fun τ' hτ' => by simp [hst τ' (hτ ▸ hτ')]) ((h hσ).2 τ hτ)
    · -- one more stage
      intro σ s hs
      set N : Ordinal.{u} → Subgroup U := fun τ => (s τ).1 with hN
      set B : Ordinal.{u} → Subgroup U := fun τ => (s τ).2.1 with hB
      set d : Ordinal.{u} → D := fun τ => (s τ).2.2 with hd
      have hupd1 (a) : (fun τ => (update s σ a τ).1) = update N σ a.1 := by
        funext τ; by_cases h : τ = σ
        · subst h; simp
        · simp [h, hN]
      have hupd2 (a) : (fun τ => (update s σ a τ).2.1) = update B σ a.2.1 := by
        funext τ; by_cases h : τ = σ
        · subst h; simp
        · simp [h, hB]
      have hupd3 (a) : (fun τ => (update s σ a τ).2.2) = update d σ a.2.2 := by
        funext τ; by_cases h : τ = σ
        · subst h; simp
        · simp [h, hd]
      by_cases hσδ : σ < δ
      swap
      · exact ⟨(N₀, N₀, d₀), fun h => by subst h; simp, fun h => absurd h hσδ⟩
      have hσθ : σ < (succ θ).ord := hσδ.trans_le hδ
      have hprev : ∀ τ < σ, ChainAt κ amb 𝓑 N B τ := fun τ hτ => ((hs τ hτ).2 (hτ.trans hσδ)).1
      -- the values of the new sequences before the stage `σ`
      have hcongr (P B' : Subgroup U) : ∀ τ < σ, N τ = update N σ P τ ∧ B τ = update B σ B' τ :=
        fun τ hτ => by simp [hτ.ne]
      have hprev' (P B' : Subgroup U) : ∀ τ < σ, ChainAt κ amb 𝓑 (update N σ P) (update B σ B') τ :=
        fun τ hτ => (hprev τ hτ).congr fun τ' hτ' => hcongr P B' τ' (hτ'.trans_lt hτ)
      rcases Ordinal.zero_or_succ_or_isSuccLimit σ with h0 | ⟨τ, hτ⟩ | hlim
      · -- the first stage
        refine ⟨(N₀, N₀, d₀), fun _ => by simp [h0], fun _ => ⟨?_, fun τ hτ => ?_⟩⟩
        · rw [hupd1, hupd2]
          refine ⟨by simpa using hN₀, by simpa using hN₀c, by simpa using hN₀ab, by simp,
            by simpa using hN₀c, fun α hα => ?_, fun hl => ?_⟩
          · exact absurd hα (by simp [h0])
          · exact absurd h0 hl.bot_lt.ne'
        · exact absurd (hτ.symm.trans h0) (succ_ne_bot τ)
      · -- a successor stage
        have hτσ : τ < σ := hτ ▸ lt_succ τ
        have hle : ∀ ρ ≤ τ, ChainAt κ amb 𝓑 N B ρ := fun ρ hρ => hprev ρ (hρ.trans_lt hτσ)
        have hN0 : N 0 = N₀ := (hs 0 (zero_le.trans_lt hτσ)).1 rfl
        have h𝓑' : ∀ B ∈ 𝓑, B ≤ N 0 ∧ #B = θ := hN0 ▸ h𝓑
        have hfam : ∀ H ∈ protectedFam 𝓑 N B τ, H ≤ N τ ∧ #H = θ :=
          fun H hH => ChainAt.mem_protectedFam hle h𝓑' hH
        obtain ⟨P, B', e, hPg, hPc, hB'P, hB'c, hadm, hRτ⟩ := hstep τ (hτ ▸ hσδ) N B d hle
          (fun ρ hρ => ((hs (succ ρ) (hτ ▸ succ_lt_succ hρ)).2
            ((hτ ▸ succ_lt_succ hρ : succ ρ < σ).trans hσδ)).2 ρ rfl)
          hfam (mk_protectedFam_le hθ (hτσ.trans hσθ) h𝓑c)
        refine ⟨(P, B', e), fun h => absurd (hτ.trans h) (succ_ne_bot τ), fun _ => ⟨?_, fun ρ hρ => ?_⟩⟩
        · rw [hupd1, hupd2]
          have hτadm : ∀ α ≤ τ, Adm κ (protectedFam 𝓑 N B α) (N α) P := by
            intro α hα
            rcases hα.eq_or_lt with rfl | hα'
            · exact hadm
            · exact ((hle τ le_rfl).adm α hα').trans hadm (protectedFam_mono hα)
          refine ⟨by simpa using hPg, by simpa using hPc, ?_, by simpa using hB'P, by simpa using hB'c,
            fun α hα => ?_, fun hl => ?_⟩
          · simpa using hadm.abBound (hle τ le_rfl).abBound
          · have hα' : α ≤ τ := lt_succ_iff.1 (hτ ▸ hα)
            rw [← protectedFam_congr fun ρ hρ => hcongr P B' ρ (hρ.trans_lt hα),
              ← (hcongr P B' α hα).1]
            simpa using hτadm α hα'
          · exact absurd hτ (hl.succ_ne τ)
        · rw [hupd1, hupd2, hupd3]
          obtain rfl : τ = ρ := succ_injective (hτ.trans hρ)
          rw [hτ] at *
          exact hRτ
      · -- a limit stage
        refine ⟨(chainUnion σ N, chainUnion σ N, d₀), fun h => absurd h hlim.bot_lt.ne',
          fun _ => ⟨?_, fun τ hτ => absurd hτ.symm (hlim.succ_ne τ)⟩⟩
        rw [hupd1, hupd2]
        refine chainAt_limit hκ hθ hlim hσθ (hprev' _ _) ?_ (by simp)
        rw [update_self]
        unfold chainUnion
        exact iSup_congr fun α => (hcongr _ (chainUnion σ N) α α.2).1
  obtain ⟨s, hs⟩ := key
  exact ⟨fun τ => (s τ).1, fun τ => (s τ).2.1, fun τ => (s τ).2.2, (hs 0).1 rfl,
    fun σ hσ => ((hs σ).2 hσ).1, fun σ hσ => ((hs (succ σ)).2 hσ).2 σ rfl⟩

end ECGroups
