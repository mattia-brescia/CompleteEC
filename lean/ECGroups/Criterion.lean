/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.Admissible
import ECGroups.Free.FreeOver
import ECGroups.SetTheory.Transfinite

/-!
# Section 5 of the paper: the criterion for completeness

* `freeExtensionProperty_of_chain`: Lemma 5.1.
* `completeness_criterion`: Proposition 5.3. An automorphism `F` of the union of the chain leaves `G γ`
  invariant for arbitrarily large `γ` of cofinality `χ` (`exists_invariant`), and it acts on these subgroups
  as the conjugation by one of their elements (`exists_conj_of_invariant`). All these elements are equal,
  since the centralizer of `G γ` in the union is trivial (`eq_one_of_centralizes`).
-/

open Cardinal Function Order

universe u

namespace ECGroups

variable {U : Type u} [Group U] {χ : Cardinal.{u}} {G : Ordinal.{u} → Subgroup U}

/-- Lemma 5.1, for the initial segment of the chain which ends at `γ`. -/
theorem freeExtensionProperty_of_chain (hχ : ℵ₀ ≤ χ) {γ : Ordinal.{u}} (hcof : γ.cof = χ)
    (hmono : ∀ α β, α ≤ β → β ≤ γ → G α ≤ G β) (hcont : ∀ x ∈ G γ, ∃ α < γ, x ∈ G α)
    (hcard : #(G γ) = χ) (ht : ∀ α < γ, ∃ t ∈ G (succ α), FreeOver (G α) t) :
    FreeExtensionProperty χ (G γ) := by
  refine ⟨hcard, fun X hX hXχ => le_antisymm ?_ ?_⟩
  · rw [← hcard]
    exact mk_le_mk_of_subset fun c hc => hc.1
  have hγ : IsSuccLimit γ := isSuccLimit_of_aleph0_le_cof (hχ.trans hcof.ge)
  -- the set `X` is contained in `G β` for some `β < γ`
  choose! a haγ ha using hcont
  have hβ : ⨆ x : X, a x < γ :=
    Ordinal.iSup_lt_of_lt_cof (hXχ.trans_eq hcof.symm) fun x => haγ x (hX x.2)
  set β := ⨆ x : X, a x
  have hXβ : Subgroup.closure X ≤ G β := (Subgroup.closure_le _).2 fun x hx =>
    hmono _ _ (Ordinal.le_iSup (fun x : X => a x) ⟨x, hx⟩) hβ.le (ha x (hX hx))
  -- the ordinals between `β` and `γ` are the ordinals `β + o ξ`, where `ξ` runs over `χ` indices at least
  obtain ⟨δ, rfl⟩ := exists_add_of_le hβ.le
  have hδ : δ ≠ 0 := by
    rintro rfl
    simp at hβ
  let o : δ.ToType → Ordinal.{u} := fun ξ => (Ordinal.ToType.mk.symm ξ : Set.Iio δ)
  have ho : ∀ ξ, β + o ξ < β + δ := fun ξ => add_lt_add_right (Ordinal.ToType.mk.symm ξ).2 β
  have ho_mono : StrictMono o := fun ξ η h => Ordinal.ToType.mk.symm.strictMono h
  choose! t htG htfree using ht
  have hinj : ∀ ξ η, ξ < η → t (β + o ξ) ≠ t (β + o η) := by
    intro ξ η h heq
    refine (htfree _ (ho η)).notMem (heq ▸ ?_)
    exact hmono _ _ (succ_le_of_lt (add_lt_add_right (ho_mono h) β)) (ho η).le (htG _ (ho ξ))
  calc χ = δ.cof := by rw [← hcof, Ordinal.cof_add _ hδ]
    _ ≤ #δ.ToType := by rw [mk_toType]; exact Ordinal.cof_le_card δ
    _ ≤ _ := mk_le_of_injective (f := fun ξ => ⟨t (β + o ξ),
        hmono _ _ (hγ.succ_lt (ho ξ)).le le_rfl (htG _ (ho ξ)),
        (htfree _ (ho ξ)).mono (hXβ.trans (hmono _ _ le_self_add (ho ξ).le))⟩) fun ξ η h => by
      have h' : t (β + o ξ) = t (β + o η) := congrArg Subtype.val h
      rcases lt_trichotomy ξ η with hlt | heq | hlt
      · exact absurd h' (hinj _ _ hlt)
      · exact heq
      · exact absurd h'.symm (hinj _ _ hlt)

/-- Let `χ` be a regular cardinal and let `h` be a map from `χ⁺` to `χ⁺`. Then there are arbitrarily large
ordinals `γ < χ⁺` of cofinality `χ` such that `h` maps a cofinal subset of `γ` to `γ`. -/
private theorem exists_closed_cof_eq (hχ : χ.IsRegular) (h : Ordinal.{u} → Ordinal.{u})
    (hh : ∀ α < (succ χ).ord, h α < (succ χ).ord) {β : Ordinal.{u}} (hβ : β < (succ χ).ord) :
    ∃ γ, β < γ ∧ γ < (succ χ).ord ∧ γ.cof = χ ∧ ∀ α < γ, ∃ δ < γ, α ≤ δ ∧ h δ < γ := by
  have hcof : (succ χ).ord.cof = succ χ := cof_ord_succ hχ.aleph0_le
  have hlim : IsSuccLimit (succ χ).ord := isSuccLimit_ord (hχ.aleph0_le.trans (le_succ χ))
  have hmk : #χ.ord.ToType < (succ χ).ord.cof := by
    rw [hcof, mk_ord_toType]
    exact lt_succ χ
  have : Nonempty χ.ord.ToType := nonempty_ord_toType hχ.ne_zero
  have : NoMaxOrder χ.ord.ToType := Cardinal.noMaxOrder hχ.aleph0_le
  obtain ⟨s, hs⟩ := exists_transfinite_seq (ι := χ.ord.ToType) (A := Ordinal.{u})
    (fun ξ s => (s ξ < (succ χ).ord ∧ β < s ξ) ∧ ∀ η < ξ, s η < s ξ ∧ h (s η) < s ξ)
    (fun ξ s t hst hs => by
      rw [← hst ξ le_rfl]
      exact ⟨hs.1, fun η hη => hst η hη.le ▸ hs.2 η hη⟩)
    (fun ξ s hs => by
      let f : Set.Iio ξ → Ordinal.{u} := fun η => max (s η) (h (s η))
      have hf : ⨆ η, f η + 1 < (succ χ).ord :=
        Ordinal.iSup_add_one_lt_of_lt_cof ((mk_set_le _).trans_lt hmk) fun η =>
          max_lt (hs η η.2).1.1 (hh _ (hs η η.2).1.1)
      refine ⟨max (β + 1) (⨆ η, f η + 1), ?_⟩
      rw [update_self]
      refine ⟨⟨max_lt (hlim.add_one_lt hβ) hf, (lt_add_one β).trans_le (le_max_left _ _)⟩,
        fun η hη => ?_⟩
      rw [update_of_ne hη.ne]
      have h₁ : f ⟨η, hη⟩ < max (β + 1) (⨆ η, f η + 1) :=
        (Ordinal.lt_iSup_add_one f ⟨η, hη⟩).trans_le (le_max_right _ _)
      exact ⟨(le_max_left _ _).trans_lt h₁, (le_max_right _ _).trans_lt h₁⟩)
  have hmono : StrictMono s := fun η ξ hηξ => ((hs ξ).2 η hηξ).1
  have hle : ∀ ξ, s ξ ≤ ⨆ ξ, s ξ := Ordinal.le_iSup s
  refine ⟨⨆ ξ, s ξ, ?_, Ordinal.iSup_lt_of_lt_cof hmk fun ξ => (hs ξ).1.1, ?_, fun α hα => ?_⟩
  · obtain ⟨ξ⟩ := ‹Nonempty χ.ord.ToType›
    exact (hs ξ).1.2.trans_le (hle ξ)
  · rw [Ordinal.cof_iSup hmono, Ordinal.cof_toType, hχ.cof_ord]
  · obtain ⟨ξ, hξ⟩ := Ordinal.lt_iSup_iff.1 hα
    obtain ⟨ζ, hζ⟩ := exists_gt ξ
    exact ⟨s ξ, (hmono hζ).trans_le (hle ζ), hξ.le, ((hs ζ).2 ξ hζ).2.trans_le (hle ζ)⟩

/-- An automorphism of `M` which leaves the subgroup `N ≤ M` invariant induces an automorphism of `N`. -/
private theorem exists_restrict {M N : Subgroup U} (hNM : N ≤ M) (F : MulAut M)
    (h₁ : ∀ x : M, (x : U) ∈ N → (F x : U) ∈ N) (h₂ : ∀ x : M, (x : U) ∈ N → (F⁻¹ x : U) ∈ N) :
    ∃ f : MulAut N, ∀ (x : N) (y : M), (y : U) = x → (F y : U) = f x := by
  refine ⟨
    { toFun := fun x => ⟨F ⟨x, hNM x.2⟩, h₁ _ x.2⟩
      invFun := fun x => ⟨F⁻¹ ⟨x, hNM x.2⟩, h₂ _ x.2⟩
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      map_mul' := fun x y => Subtype.ext <|
        congrArg (fun z : M => (z : U)) (map_mul F ⟨x, hNM x.2⟩ ⟨y, hNM y.2⟩) }, fun x y hxy => ?_⟩
  obtain rfl : y = ⟨x, hNM x.2⟩ := Subtype.ext hxy
  rfl

/-- The centralizer of `G α` in the union of the chain is trivial. -/
private theorem eq_one_of_centralizes (hχ : ℵ₀ ≤ χ) (hG : IsContinuousChain (succ χ).ord G)
    (hcenter : ∀ α < (succ χ).ord, Subgroup.center (G α) = ⊥)
    (htr : ∀ β α, β < α → α < (succ χ).ord → G β ≤ₜᵣ G α) {α : Ordinal.{u}} (hα : α < (succ χ).ord)
    {x : U} (hx : x ∈ chainUnion (succ χ).ord G) (hxα : ∀ a ∈ G α, x * a = a * x) : x = 1 := by
  have hlim : IsSuccLimit (succ χ).ord := isSuccLimit_ord (hχ.trans (le_succ χ))
  obtain ⟨β, hβ, hxβ⟩ := (mem_chainUnion hlim.ne_bot hG.mono).1 hx
  have hmax : max (succ α) β < (succ χ).ord := max_lt (hlim.succ_lt hα) hβ
  have hxG : x ∈ G α := by
    refine (htr α _ ((lt_succ α).trans_le (le_max_left _ β)) hmax).2 x
      (hG.mono _ _ (le_max_right _ _) hmax hxβ) fun a ha => ?_
    rwa [mul_assoc, ← hxα a ha, inv_mul_cancel_left]
  have hxc : (⟨x, hxG⟩ : G α) ∈ Subgroup.center (G α) :=
    Subgroup.mem_center_iff.2 fun a => Subtype.ext (hxα a a.2).symm
  rw [hcenter α hα, Subgroup.mem_bot] at hxc
  exact congrArg Subtype.val hxc

/-- Arbitrarily large members `G γ` of the chain, with `γ` of cofinality `χ`, are left invariant by a given
automorphism `F` of the union and by its inverse. -/
private theorem exists_invariant (hχ : χ.IsRegular) (hG : IsContinuousChain (succ χ).ord G)
    (hcard : ∀ α < (succ χ).ord, #(G α) = χ) (F : MulAut (chainUnion (succ χ).ord G)) {β : Ordinal.{u}}
    (hβ : β < (succ χ).ord) :
    ∃ γ, β < γ ∧ γ < (succ χ).ord ∧ γ.cof = χ ∧
      (∀ x : chainUnion (succ χ).ord G, (x : U) ∈ G γ → (F x : U) ∈ G γ) ∧
      ∀ x : chainUnion (succ χ).ord G, (x : U) ∈ G γ → (F⁻¹ x : U) ∈ G γ := by
  have hlim : IsSuccLimit (succ χ).ord := isSuccLimit_ord (hχ.aleph0_le.trans (le_succ χ))
  -- the image of `G α` has cardinality `χ`, so it is contained in a member of the chain
  have himage : ∀ E : MulAut (chainUnion (succ χ).ord G), ∀ α < (succ χ).ord, ∃ β < (succ χ).ord,
      ∀ x : chainUnion (succ χ).ord G, (x : U) ∈ G α → (E x : U) ∈ G β := by
    intro E α hα
    obtain ⟨β, hβ, hE⟩ := exists_subset_of_card_lt_cof hG.mono hlim
      (X := Set.range fun x : G α => (E ⟨x, le_chainUnion hα x.2⟩ : U))
      (by rintro _ ⟨x, rfl⟩; exact (E _).2)
      (by
        rw [cof_ord_succ hχ.aleph0_le]
        exact (mk_range_le.trans_eq (hcard α hα)).trans_lt (lt_succ χ))
    exact ⟨β, hβ, fun x hx => hE ⟨⟨x, hx⟩, rfl⟩⟩
  have hstep : ∀ α < (succ χ).ord, ∃ β < (succ χ).ord, ∀ x : chainUnion (succ χ).ord G,
      (x : U) ∈ G α → (F x : U) ∈ G β ∧ (F⁻¹ x : U) ∈ G β := by
    intro α hα
    obtain ⟨β₁, hβ₁, h₁⟩ := himage F α hα
    obtain ⟨β₂, hβ₂, h₂⟩ := himage F⁻¹ α hα
    have hβ := max_lt hβ₁ hβ₂
    exact ⟨max β₁ β₂, hβ, fun x hx => ⟨hG.mono _ _ (le_max_left _ _) hβ (h₁ x hx),
      hG.mono _ _ (le_max_right _ _) hβ (h₂ x hx)⟩⟩
  choose! h hh hF using hstep
  obtain ⟨γ, hβγ, hγ, hcof, hclosed⟩ := exists_closed_cof_eq hχ h hh hβ
  have hγF : ∀ x : chainUnion (succ χ).ord G, (x : U) ∈ G γ → (F x : U) ∈ G γ ∧ (F⁻¹ x : U) ∈ G γ := by
    intro x hx
    obtain ⟨α, hα, hxα⟩ :=
      hG.continuous γ hγ (isSuccLimit_of_aleph0_le_cof (hχ.aleph0_le.trans hcof.ge)) x hx
    obtain ⟨δ, hδ, hαδ, hhδ⟩ := hclosed α hα
    have hδ' := hδ.trans hγ
    have hFx := hF δ hδ' x (hG.mono _ _ hαδ hδ' hxα)
    exact ⟨hG.mono _ _ hhδ.le hγ hFx.1, hG.mono _ _ hhδ.le hγ hFx.2⟩
  exact ⟨γ, hβγ, hγ, hcof, fun x hx => (hγF x hx).1, fun x hx => (hγF x hx).2⟩

/-- If `G γ` has the property required in Proposition 5.3 (iii) and the automorphism `F` of the union leaves
`G γ` invariant, then `F` acts on `G γ` as the conjugation by an element of `G γ`. -/
private theorem exists_conj_of_invariant {γ : Ordinal.{u}} (hγ : γ < (succ χ).ord)
    (hkill : ∀ f : MulAut (G γ), ¬ IsInner f →
      (∃ F : MulAut (chainUnion (succ χ).ord G), ∀ (x : G γ) (y : chainUnion (succ χ).ord G),
        (y : U) = x → (F y : U) = f x) →
      ∃ A : Subgroup (G γ), ∃ z ∈ chainUnion (succ χ).ord G, z ∉ G γ ∧
        (∀ a ∈ A, z * a = a * z) ∧
        ∀ x ∈ chainUnion (succ χ).ord G, (∀ a ∈ autImage f A, x * a = a * x) → x ∈ G γ)
    (F : MulAut (chainUnion (succ χ).ord G))
    (h₁ : ∀ x : chainUnion (succ χ).ord G, (x : U) ∈ G γ → (F x : U) ∈ G γ)
    (h₂ : ∀ x : chainUnion (succ χ).ord G, (x : U) ∈ G γ → (F⁻¹ x : U) ∈ G γ) :
    ∃ g ∈ G γ, ∀ x : chainUnion (succ χ).ord G, (x : U) ∈ G γ → (F x : U) = g * x * g⁻¹ := by
  obtain ⟨f, hf⟩ := exists_restrict (le_chainUnion hγ) F h₁ h₂
  have hinner : IsInner f := by
    by_contra hni
    obtain ⟨A, z, hz, hzγ, hzA, hcen⟩ := hkill f hni ⟨F, hf⟩
    -- the element `F z` centralizes `f(A)`, so it belongs to `G γ`
    have hFz : (F ⟨z, hz⟩ : U) ∈ G γ := by
      refine hcen _ (F ⟨z, hz⟩).2 ?_
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      have hfa : (F ⟨a, le_chainUnion hγ a.2⟩ : U) = f a := hf a _ rfl
      have hcomm : (⟨z, hz⟩ : chainUnion (succ χ).ord G) * ⟨a, le_chainUnion hγ a.2⟩ =
          ⟨a, le_chainUnion hγ a.2⟩ * ⟨z, hz⟩ := Subtype.ext (hzA a ha)
      have hF := congrArg (fun x : chainUnion (succ χ).ord G => (F x : U)) hcomm
      simp only [map_mul, Subgroup.coe_mul, hfa] at hF
      exact hF
    exact hzγ (by simpa using h₂ _ hFz)
  obtain ⟨g, rfl⟩ := hinner
  exact ⟨g, g.2, fun x hx => by simp [hf ⟨x, hx⟩ x rfl]⟩

/-- Proposition 5.3, the criterion for completeness.  The union of a chain `(G α)` of length `χ⁺` is a
complete group if (i) `|G α| = χ` and `Z(G α) = 1`; (ii) `G β ≤ₜᵣ G α` for `β < α`; (iii) for every `γ` of
cofinality `χ` and every non-inner automorphism `f` of `G γ` which extends to an automorphism of the union,
there are `A ≤ G γ` and `z ∉ G γ` such that `[z, A] = 1` and the centralizer of `f(A)` is contained in
`G γ`. -/
theorem completeness_criterion (hχ : χ.IsRegular) (hG : IsContinuousChain (succ χ).ord G)
    (hcard : ∀ α < (succ χ).ord, #(G α) = χ)
    (hcenter : ∀ α < (succ χ).ord, Subgroup.center (G α) = ⊥)
    (htr : ∀ β α, β < α → α < (succ χ).ord → G β ≤ₜᵣ G α)
    (hkill : ∀ γ < (succ χ).ord, γ.cof = χ → ∀ f : MulAut (G γ), ¬ IsInner f →
      (∃ F : MulAut (chainUnion (succ χ).ord G), ∀ (x : G γ) (y : chainUnion (succ χ).ord G),
        (y : U) = x → (F y : U) = f x) →
      ∃ A : Subgroup (G γ), ∃ z ∈ chainUnion (succ χ).ord G, z ∉ G γ ∧
        (∀ a ∈ A, z * a = a * z) ∧
        ∀ x ∈ chainUnion (succ χ).ord G, (∀ a ∈ autImage f A, x * a = a * x) → x ∈ G γ) :
    IsCompleteGroup (chainUnion (succ χ).ord G) := by
  have hlim : IsSuccLimit (succ χ).ord := isSuccLimit_ord (hχ.aleph0_le.trans (le_succ χ))
  have hcen : ∀ α < (succ χ).ord, ∀ x ∈ chainUnion (succ χ).ord G, (∀ a ∈ G α, x * a = a * x) → x = 1 :=
    fun α hα x hx => eq_one_of_centralizes hχ.aleph0_le hG hcenter htr hα hx
  refine ⟨eq_bot_iff.2 fun x hx => ?_, fun F => ?_⟩
  · refine Subgroup.mem_bot.2 (Subtype.ext (hcen ⊥ hlim.bot_lt x x.2 fun a ha => ?_))
    exact (congrArg Subtype.val (Subgroup.mem_center_iff.1 hx ⟨a, le_chainUnion hlim.bot_lt ha⟩)).symm
  -- the automorphism `F` acts on some `G γ` as the conjugation by an element `g` of `G γ`
  obtain ⟨γ, -, hγ, hcof, h₁, h₂⟩ := exists_invariant hχ hG hcard F hlim.bot_lt
  obtain ⟨g, hg, hFg⟩ := exists_conj_of_invariant hγ (hkill γ hγ hcof) F h₁ h₂
  refine ⟨⟨g, le_chainUnion hγ hg⟩, MulEquiv.ext fun x => Subtype.ext ?_⟩
  -- the same is true for a larger `G δ`, which contains `x`, and an element `k` of `G δ`
  obtain ⟨α, hα, hxα⟩ := (mem_chainUnion hlim.ne_bot hG.mono).1 x.2
  obtain ⟨δ, hδ', hδ, hcofδ, h₃, h₄⟩ := exists_invariant hχ hG hcard F (max_lt hγ hα)
  obtain ⟨k, hk, hFk⟩ := exists_conj_of_invariant hδ (hkill δ hδ hcofδ) F h₃ h₄
  have hγδ : G γ ≤ G δ := hG.mono _ _ ((le_max_left _ _).trans hδ'.le) hδ
  have hαδ : G α ≤ G δ := hG.mono _ _ ((le_max_right _ _).trans hδ'.le) hδ
  -- the element `g⁻¹ k` centralizes `G γ`, so `g = k`
  have hgk : g⁻¹ * k = 1 := by
    refine hcen γ hγ _ (mul_mem (inv_mem (le_chainUnion hγ hg)) (le_chainUnion hδ hk)) fun a ha => ?_
    have h : g * a * g⁻¹ = k * a * k⁻¹ :=
      (hFg ⟨a, le_chainUnion hγ ha⟩ ha).symm.trans (hFk ⟨a, le_chainUnion hγ ha⟩ (hγδ ha))
    calc g⁻¹ * k * a = g⁻¹ * (k * a * k⁻¹) * k := by group
      _ = a * (g⁻¹ * k) := by rw [← h]; group
  rw [hFk x (hαδ hxα), ← inv_mul_eq_one.1 hgk]
  simp

end ECGroups
