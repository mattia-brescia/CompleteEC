/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.Cardinality

/-!
# Unions of chains and admissible extensions

The relation `Adm κ 𝓑 N P` is transitive and is preserved by unions of chains.  The bound on the
cardinality of abelian subgroups is preserved at limit stages by `limit_abBound`, which contains Lemma 3.6
of the paper (`κ = ℵ₀`) and the corresponding argument in Section 7 (`κ > ℵ₀`).
-/

open Cardinal Function Order

universe u

namespace ECGroups

variable {U : Type u} [Group U] {κ θ : Cardinal.{u}} {𝓑 𝓑' : Set (Subgroup U)}
  {N P Q : Subgroup U} {δ : Ordinal.{u}} {F : Ordinal.{u} → Subgroup U}

/-! ### Unions of chains -/

theorem mem_chainUnion (hδ : δ ≠ 0) (hF : ∀ α β, α ≤ β → β < δ → F α ≤ F β) {x : U} :
    x ∈ chainUnion δ F ↔ ∃ α < δ, x ∈ F α := by
  have : Nonempty (Set.Iio δ) := ⟨⟨0, pos_iff_ne_zero.2 hδ⟩⟩
  have hdir : Directed (· ≤ ·) fun α : Set.Iio δ => F α := fun α β =>
    ⟨max α β, hF _ _ (le_max_left α β) (max α β).2, hF _ _ (le_max_right α β) (max α β).2⟩
  rw [chainUnion, Subgroup.mem_iSup_of_directed hdir]
  simp only [Subtype.exists, Set.mem_Iio, exists_prop]

theorem le_chainUnion {α : Ordinal.{u}} (hα : α < δ) : F α ≤ chainUnion δ F :=
  le_iSup (fun α : Set.Iio δ => F α) ⟨α, hα⟩

/-- A set of fewer than `cof δ` elements of the union is contained in a member of the chain. -/
theorem exists_subset_of_card_lt_cof (hF : ∀ α β, α ≤ β → β < δ → F α ≤ F β) (hδ : IsSuccLimit δ)
    {X : Set U} (hX : X ⊆ chainUnion δ F) (hcard : #X < δ.cof) : ∃ α < δ, X ⊆ F α := by
  choose f hf hXf using fun x : X => (mem_chainUnion hδ.ne_zero hF).1 (hX x.2)
  have hsup : ⨆ x, f x < δ := Ordinal.iSup_lt_of_lt_cof hcard hf
  exact ⟨_, hsup, fun x hx => hF _ _ (Ordinal.le_iSup f ⟨x, hx⟩) hsup (hXf ⟨x, hx⟩)⟩

/-- A finite subset of the union is contained in a member of the chain. -/
private theorem exists_subset_of_card_lt_aleph0 (hF : ∀ α β, α ≤ β → β < δ → F α ≤ F β)
    (hδ : IsSuccLimit δ) {X : Set U} (hX : X ⊆ chainUnion δ F) (hcard : #X < ℵ₀) :
    ∃ α < δ, X ⊆ F α :=
  exists_subset_of_card_lt_cof hF hδ hX
    (hcard.trans_le (Ordinal.aleph0_le_cof_iff.2 (Ordinal.one_lt_cof_iff.2 hδ)))

/-- Every element of the union lies in members of the chain with arbitrarily large index. -/
private theorem exists_lt_mem_of_mem_chainUnion (hF : ∀ α β, α ≤ β → β < δ → F α ≤ F β)
    (hδ : IsSuccLimit δ) {α : Ordinal.{u}} (hα : α < δ) {x : U} (hx : x ∈ chainUnion δ F) :
    ∃ β, α < β ∧ β < δ ∧ x ∈ F β := by
  obtain ⟨β, hβ, hxβ⟩ := (mem_chainUnion hδ.ne_zero hF).1 hx
  have hmax : max (succ α) β < δ := max_lt (hδ.succ_lt hα) hβ
  exact ⟨_, (lt_succ α).trans_le (le_max_left _ _), hmax, hF _ _ (le_max_right _ _) hmax hxβ⟩

theorem mk_chainUnion_le (hθ : ℵ₀ ≤ θ) (hδ : δ.card ≤ θ) (hF : ∀ α < δ, #(F α) ≤ θ) :
    #(chainUnion δ F) ≤ θ := by
  have hunion : (⋃ α : Set.Iio δ, (F α : Set U)) = ⋃ α < δ, (F α : Set U) := by
    ext x
    simp
  rw [chainUnion, Subgroup.iSup_eq_closure, hunion]
  exact (mk_closure_le _).trans (max_le hθ (mk_biUnion_le_of_le hδ hθ (fun α => (F α : Set U)) hF))

/-! ### Admissible extensions -/

theorem Adm.refl (κ : Cardinal.{u}) (𝓑 : Set (Subgroup U)) (N : Subgroup U) : Adm κ 𝓑 N N where
  le := le_rfl
  abBound h := h
  small _ _ h := h
  centralizer _ _ _ _ _ hx _ := hx
  transporter _ _ _ hx _ := hx

theorem Adm.mono (h : Adm κ 𝓑 N P) (h𝓑 : 𝓑' ⊆ 𝓑) : Adm κ 𝓑' N P where
  le := h.le
  abBound := h.abBound
  small := h.small
  centralizer := h.centralizer
  transporter B hB := h.transporter B (h𝓑 hB)

theorem Adm.trans (h₁ : Adm κ 𝓑 N P) (h₂ : Adm κ 𝓑' P Q) (h𝓑 : 𝓑 ⊆ 𝓑') : Adm κ 𝓑 N Q where
  le := h₁.le.trans h₂.le
  abBound h := h₂.abBound (h₁.abBound h)
  small X hX h := h₁.small X hX (h₂.small X (hX.trans h₁.le) h)
  centralizer C hC hcomm hsmall x hx hxC :=
    h₁.centralizer C hC hcomm hsmall x
      (h₂.centralizer C (hC.trans h₁.le) hcomm (fun h => hsmall (h₁.small C hC h)) x hx hxC) hxC
  transporter B hB x hx hBx :=
    h₁.transporter B hB x (h₂.transporter B (h𝓑 hB) x hx fun b hb => h₁.le (hBx b hb)) hBx

/-! ### Abelian subgroups of the union of a chain -/

/-- If `cof δ ≤ κ`, a subset of the union has cardinality at most `κ`, provided that the same is true for
its intersections with the members of the chain. -/
private theorem card_le_of_cof_le (hκ : ℵ₀ ≤ κ) (hδ : δ ≠ 0) (hF : ∀ α β, α ≤ β → β < δ → F α ≤ F β)
    (hcof : δ.cof ≤ κ) {D : Set U} (hD : D ⊆ chainUnion δ F)
    (h : ∀ α < δ, #(D ∩ F α : Set U) ≤ κ) : #D ≤ κ := by
  obtain ⟨s, hs, hcard⟩ := Order.exists_cof_eq δ.ToType
  rw [Ordinal.cof_toType] at hcard
  have hsub : D ⊆ ⋃ i ∈ s, D ∩ F i.toOrd := by
    intro x hx
    obtain ⟨α, hα, hxα⟩ := (mem_chainUnion hδ hF).1 (hD hx)
    obtain ⟨i, his, hi⟩ := hs (Ordinal.ToType.mk ⟨α, hα⟩)
    refine Set.mem_biUnion his ⟨hx, hF _ _ ?_ i.toOrd.2 hxα⟩
    exact Subtype.coe_le_coe.2 ((OrderIso.le_symm_apply _).2 hi)
  calc #D ≤ #s * ⨆ i : s, #(D ∩ F i.1.toOrd : Set U) :=
        (mk_le_mk_of_subset hsub).trans (mk_biUnion_le _ _)
    _ ≤ κ * κ := mul_le_mul' (hcard.trans_le hcof) (ciSup_le' fun i => h _ i.1.toOrd.2)
    _ = κ := mul_eq_self hκ

/-- If `ℵ₀ < κ < cof δ`, every subset of the union with at least `κ` elements has a subset which is
contained in a member of the chain, and is not `κ`-small there. -/
private theorem exists_not_kSmall_of_lt_cof (hκ : ℵ₀ < κ) (hcof : κ < δ.cof) (hδ : IsSuccLimit δ)
    (hF : ∀ α β, α ≤ β → β < δ → F α ≤ F β) {D : Set U} (hD : D ⊆ chainUnion δ F) (hcard : κ ≤ #D) :
    ∃ β < δ, ∃ C ⊆ D, C ⊆ F β ∧ ¬ KSmall κ C (F β) := by
  obtain ⟨C, hCD, rfl⟩ := le_mk_iff_exists_subset.1 hcard
  obtain ⟨β, hβ, hCβ⟩ := exists_subset_of_card_lt_cof hF hδ (hCD.trans hD) hcof
  exact ⟨β, hβ, C, hCD, hCβ, fun h => ((kSmall_iff_card_lt hκ hCβ).1 h).false⟩

/-- Let `δ` have uncountable cofinality. If no member of the chain contains the subset `D` of the union,
then `D` has a subset which is contained in a member of the chain, and is not small there. -/
private theorem exists_not_kSmall_aleph0 (hcof : ℵ₀ < δ.cof) (hF : IsContinuousChain δ F) {D : Set U}
    (hD : D ⊆ chainUnion δ F) (hDF : ∀ α < δ, ¬ D ⊆ F α) :
    ∃ β < δ, ∃ C ⊆ D, C ⊆ F β ∧ ¬ KSmall ℵ₀ C (F β) := by
  have hδ : IsSuccLimit δ := Ordinal.one_lt_cof_iff.1 (one_lt_aleph0.trans hcof)
  -- For `α < δ` choose an element `d α` of `D` outside `F α`, and `s α < δ` such that `d α ∈ F (s α)`.
  have step : ∀ α : Set.Iio δ, ∃ β : Set.Iio δ, ∃ d ∈ D, d ∉ F α ∧ d ∈ F β := fun α => by
    obtain ⟨d, hdD, hd⟩ := Set.not_subset.1 (hDF α α.2)
    obtain ⟨β, hβ, hdβ⟩ := (mem_chainUnion hδ.ne_zero hF.mono).1 (hD hdD)
    exact ⟨⟨β, hβ⟩, d, hdD, hd, hdβ⟩
  choose s d hdD hd hds using step
  have hlt : ∀ α, α < s α := fun α => lt_of_not_ge fun h => hd α (hF.mono _ _ h α.2 (hds α))
  -- Let `β` be the supremum of the sequence `0 < s 0 < s (s 0) < ⋯`. It is a limit ordinal below `δ`.
  let a : ℕ → Set.Iio δ := fun n => s^[n] ⟨0, hδ.pos⟩
  have ha : ∀ n, a (n + 1) = s (a n) := fun n => iterate_succ_apply' s n _
  let β : Ordinal.{u} := ⨆ n, (a n : Ordinal.{u})
  have haβ : ∀ n, (a n : Ordinal.{u}) < β := fun n =>
    (Subtype.coe_lt_coe.2 ((hlt (a n)).trans_eq (ha n).symm)).trans_le
      (Ordinal.le_iSup (fun n => (a n : Ordinal.{u})) (n + 1))
  have hβ : β < δ := Ordinal.lift_iSup_lt_of_lt_cof (by simpa using hcof) fun n => (a n).2
  have hβlim : IsSuccLimit β := by
    refine isSuccLimit_iff_of_orderBot.2 ⟨(haβ 0).ne_bot, isSuccPrelimit_of_succ_lt fun γ hγ => ?_⟩
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hγ
    exact (succ_le_of_lt hn).trans_lt (haβ n)
  refine ⟨β, hβ, Set.range fun n => d (a n), ?_, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hdD _
  · rintro _ ⟨n, rfl⟩
    exact hF.mono _ _ (haβ (n + 1)).le hβ (ha n ▸ hds (a n))
  · -- By continuity, a finite subset `Y` of `F β` is contained in `F γ` for some `γ < β`.
    rintro ⟨Y, hYβ, hY, hCY⟩
    have hYu : Y ⊆ chainUnion β F := fun y hy => by
      obtain ⟨γ, hγ, hyγ⟩ := hF.continuous β hβ hβlim y (hYβ hy)
      exact le_chainUnion hγ hyγ
    obtain ⟨γ, hγ, hYγ⟩ := exists_subset_of_card_lt_aleph0
      (fun α γ h hγ => hF.mono α γ h (hγ.trans hβ)) hβlim hYu hY
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hγ
    have hmem : d (a n) ∈ F γ := (Subgroup.closure_le _).2 hYγ (hCY ⟨n, rfl⟩)
    exact hd (a n) (hF.mono _ _ hn.le (a n).2 hmem)

/-- The abelian subgroups of the union of a chain have cardinality at most `κ`, if the same is true for the
members of the chain and non-small abelian subsets of `F α` have the same centralizer in all `F β`, for
`β ≥ α`.  For `κ = ℵ₀` this is Lemma 3.6 of the paper. -/
theorem limit_abBound (hκ : ℵ₀ ≤ κ) (hδ : IsSuccLimit δ) (hF : IsContinuousChain δ F)
    (hab : ∀ α < δ, AbBound κ (F α))
    (hcen : ∀ α β, α < β → β < δ → ∀ C : Set U, C ⊆ F α → (∀ x ∈ C, ∀ y ∈ C, x * y = y * x) →
      ¬ KSmall κ C (F α) → ∀ x ∈ F β, (∀ c ∈ C, x * c = c * x) → x ∈ F α) :
    AbBound κ (chainUnion δ F) := by
  intro D hD hcomm
  rcases le_or_gt δ.cof κ with hcof | hcof
  · refine card_le_of_cof_le hκ hδ.ne_zero hF.mono hcof hD fun α hα => ?_
    exact hab α hα (D ⊓ F α) inf_le_right fun x hx y hy => hcomm x hx.1 y hy.1
  · by_contra! hcard
    have hDF : ∀ α < δ, ¬ D ≤ F α := fun α hα hle => hcard.not_ge (hab α hα D hle hcomm)
    -- `D` contains a non-small subset `C` of some `F β`, and `D` centralizes `C`, whence `D ≤ F β`.
    obtain ⟨β, hβ, C, hCD, hCβ, hC⟩ : ∃ β < δ, ∃ C ⊆ (D : Set U), C ⊆ F β ∧ ¬ KSmall κ C (F β) := by
      rcases hκ.eq_or_lt with rfl | hκ
      · exact exists_not_kSmall_aleph0 hcof hF hD hDF
      · exact exists_not_kSmall_of_lt_cof hκ hcof hδ hF.mono hD hcard.le
    refine hDF β hβ fun x hx => ?_
    obtain ⟨γ, hβγ, hγ, hxγ⟩ := exists_lt_mem_of_mem_chainUnion hF.mono hδ hβ (hD hx)
    exact hcen β γ hβγ hγ C hCβ (fun x hx y hy => hcomm x (hCD hx) y (hCD hy)) hC x hxγ
      fun c hc => hcomm x hx c (hCD hc)

/-- Admissibility is preserved by unions of chains. -/
theorem Adm.chainUnion (hκ : ℵ₀ ≤ κ) (hδ : IsSuccLimit δ) (hF : IsContinuousChain δ F)
    (hab : ∀ α < δ, AbBound κ (F α)) {𝓗 : Ordinal.{u} → Set (Subgroup U)}
    (h : ∀ α β, α < β → β < δ → Adm κ (𝓗 α) (F α) (F β)) {α : Ordinal.{u}} (hα : α < δ) :
    Adm κ (𝓗 α) (F α) (chainUnion δ F) where
  le := le_chainUnion hα
  abBound _ := limit_abBound hκ hδ hF hab fun α β hαβ hβ => (h α β hαβ hβ).centralizer
  small X hX hsmall := by
    rcases hκ.eq_or_lt with rfl | hκ
    · -- A finite subset of the union is contained in `F γ` for some `γ > α`.
      obtain ⟨Y, hYF, hY, hXY⟩ := hsmall
      obtain ⟨β, hβ, hYβ⟩ := exists_subset_of_card_lt_aleph0 hF.mono hδ hYF hY
      have hγ : max (succ α) β < δ := max_lt (hδ.succ_lt hα) hβ
      exact (h α _ ((lt_succ α).trans_le (le_max_left _ _)) hγ).small X hX
        ⟨Y, hYβ.trans (hF.mono _ _ (le_max_right _ _) hγ), hY, hXY⟩
    · -- For uncountable `κ`, smallness depends only on the cardinality.
      exact (kSmall_iff_card_lt hκ hX).2
        ((kSmall_iff_card_lt hκ (hX.trans (le_chainUnion hα))).1 hsmall)
  centralizer C hC hcomm hsmall x hx hxC := by
    obtain ⟨β, hαβ, hβ, hxβ⟩ := exists_lt_mem_of_mem_chainUnion hF.mono hδ hα hx
    exact (h α β hαβ hβ).centralizer C hC hcomm hsmall x hxβ hxC
  transporter B hB x hx hBx := by
    obtain ⟨β, hαβ, hβ, hxβ⟩ := exists_lt_mem_of_mem_chainUnion hF.mono hδ hα hx
    exact (h α β hαβ hβ).transporter B hB x hxβ hBx

end ECGroups
