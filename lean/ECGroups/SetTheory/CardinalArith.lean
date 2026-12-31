/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.Prelude

/-!
# Cardinal arithmetic

The facts on the powers `λ ^< κ = sup_{μ < κ} λ ^ μ` which are stated in the introduction of the paper and
used in the proofs of its corollaries.
-/

open Cardinal Function Order

universe u

namespace ECGroups

variable {κ θ σ μ : Cardinal.{u}}

/-! ### Initial segments and bounded functions -/

/-- Every cardinal less than `κ` is the cardinality of a proper initial segment of the well-ordered
set `κ`. -/
private theorem exists_mk_Iio_eq (h : μ < κ) : ∃ a : κ.ord.ToType, #(Set.Iio a) = μ := by
  have h' : μ.ord < Ordinal.type (α := κ.ord.ToType) (· < ·) := by
    rwa [Ordinal.type_toType, ord_lt_ord]
  refine ⟨Ordinal.enum (α := κ.ord.ToType) (· < ·) ⟨μ.ord, h'⟩, ?_⟩
  have := Ordinal.card_typein (r := ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop))
    (Ordinal.enum (α := κ.ord.ToType) (· < ·) ⟨μ.ord, h'⟩)
  rw [Ordinal.typein_enum, card_ord] at this
  exact this.symm

/-- The proper initial segments of the well-ordered set `κ` have cardinality less than `κ`. -/
private theorem mk_Iio_toType_lt (a : κ.ord.ToType) : #(Set.Iio a) < κ := by
  simpa using mk_Iio_lt a (by simp)

/-- The functions from a set of cardinality `μ < cf ν` to `ν` are bounded. Hence `ν ^ μ ≤ τ`, if `ν ≤ τ`
and `β ^ μ ≤ τ` for every `β < ν`. -/
private theorem power_le_of_lt_cof {ν τ : Cardinal.{u}} (hμ : μ < ν.ord.cof) (hν : ν ≤ τ)
    (hτ : ℵ₀ ≤ τ) (h : ∀ β < ν, β ^ μ ≤ τ) : ν ^ μ ≤ τ := by
  let F : (Σ a : ν.ord.ToType, μ.out → Set.Iio a) → (μ.out → ν.ord.ToType) := fun p i => p.2 i
  have hF : Surjective F := by
    intro f
    have hf : ¬ IsCofinal (Set.range f) := by
      intro hc
      have h1 := cof_le hc
      rw [Ordinal.cof_toType] at h1
      exact (hμ.trans_le (h1.trans (mk_range_le.trans_eq (mk_out μ)))).false
    obtain ⟨a, ha⟩ := not_isCofinal_iff.1 hf
    exact ⟨⟨a, fun i => ⟨f i, ha _ ⟨i, rfl⟩⟩⟩, rfl⟩
  calc ν ^ μ = #(μ.out → ν.ord.ToType) := by simp
    _ ≤ #(Σ a : ν.ord.ToType, μ.out → Set.Iio a) := mk_le_of_surjective hF
    _ = sum fun a : ν.ord.ToType => #(μ.out → Set.Iio a) := mk_sigma _
    _ ≤ sum fun _ : ν.ord.ToType => τ := sum_le_sum _ _ fun a => by
        simpa using h _ (mk_Iio_toType_lt a)
    _ = ν * τ := by simp
    _ ≤ τ * τ := by gcongr
    _ = τ := mul_eq_self hτ

/-! ### Cardinals with `λ ^< κ = λ` -/

theorem powerlt_eq_self_iff (hκ : 1 < κ) : σ ^< κ = σ ↔ ∀ μ < κ, σ ^ μ ≤ σ := by
  rw [← powerlt_le]
  refine ⟨le_of_eq, fun h => h.antisymm ?_⟩
  simpa using le_powerlt σ hκ

/-- `λ ^< ℵ₀ = λ` for every infinite cardinal `λ`. -/
theorem powerlt_aleph0_eq_self (hσ : ℵ₀ ≤ σ) : σ ^< ℵ₀ = σ :=
  powerlt_aleph0 hσ

/-- If `ρ = 2 ^ κ`, then `ρ ^< κ = ρ`. -/
theorem two_power_powerlt (hκ : ℵ₀ ≤ κ) : ((2 : Cardinal.{u}) ^ κ) ^< κ = 2 ^ κ := by
  refine (powerlt_eq_self_iff (one_lt_aleph0.trans_le hκ)).2 fun μ hμ => ?_
  rw [← power_mul]
  exact power_le_power_left two_ne_zero (mul_le_of_le hκ le_rfl hμ.le)

theorem le_two_powerlt (κ : Cardinal.{u}) : κ ≤ (2 : Cardinal.{u}) ^< κ := by
  by_contra! h
  exact ((cantor _).trans_le (le_powerlt 2 h)).false

/-- Every cardinal less than `2 ^< κ` is less than `2 ^ c` for some `c < κ`. -/
private theorem exists_lt_two_power {β : Cardinal.{u}} (hβ : β < (2 : Cardinal.{u}) ^< κ) :
    ∃ c < κ, β < 2 ^ c := by
  by_contra! h
  exact hβ.not_ge (powerlt_le.2 h)

/-- If `κ` is regular and the supremum `ρ = 2 ^< κ` is not attained, then `κ ≤ cf ρ`. -/
private theorem le_cof_two_powerlt (hκ : κ.IsRegular)
    (h : ∀ c < κ, (2 : Cardinal.{u}) ^ c ≠ 2 ^< κ) : κ ≤ ((2 : Cardinal.{u}) ^< κ).ord.cof := by
  rw [← Ordinal.cof_toType, le_cof_iff]
  intro s hs
  by_contra! hsκ
  choose c hc hc' using fun x : s => exists_lt_two_power (mk_Iio_toType_lt x.1)
  have hsup : ⨆ x, c x < κ := iSup_lt_of_lt_cof_ord (by rwa [hκ.cof_ord]) hc
  obtain ⟨a, ha⟩ := exists_mk_Iio_eq ((le_powerlt 2 hsup).lt_of_ne (h _ hsup))
  obtain ⟨x, hx, hax⟩ := hs a
  refine lt_irrefl #(Set.Iio a) ?_
  calc #(Set.Iio a) ≤ #(Set.Iio x) := mk_le_mk_of_subset (Set.Iio_subset_Iio hax)
    _ < 2 ^ c ⟨x, hx⟩ := hc' ⟨x, hx⟩
    _ ≤ 2 ^ ⨆ x, c x := power_le_power_left two_ne_zero (le_ciSup Cardinal.bddAbove_of_small _)
    _ = #(Set.Iio a) := ha.symm

/-- If `κ` is regular and `ρ = 2 ^< κ`, then `ρ ^< κ = ρ`. -/
theorem two_powerlt_powerlt (hκ : κ.IsRegular) : ((2 : Cardinal.{u}) ^< κ) ^< κ = 2 ^< κ := by
  have h0 := hκ.aleph0_le
  have hρ : ℵ₀ ≤ (2 : Cardinal.{u}) ^< κ := h0.trans (le_two_powerlt κ)
  have key : ∀ c < κ, ∀ μ < κ, ((2 : Cardinal.{u}) ^ c) ^ μ ≤ 2 ^< κ := fun c hc μ hμ => by
    rw [← power_mul]
    exact le_powerlt 2 (mul_lt_of_lt h0 hc hμ)
  refine (powerlt_eq_self_iff (one_lt_aleph0.trans_le h0)).2 fun μ hμ => ?_
  by_cases h : ∀ c < κ, (2 : Cardinal.{u}) ^ c ≠ 2 ^< κ
  · refine power_le_of_lt_cof (hμ.trans_le (le_cof_two_powerlt hκ h)) le_rfl hρ fun β hβ => ?_
    obtain ⟨c, hc, hβc⟩ := exists_lt_two_power hβ
    exact (power_le_power_right hβc.le).trans (key c hc μ hμ)
  · push Not at h
    obtain ⟨c, hc, hc'⟩ := h
    simpa only [hc'] using key c hc μ hμ

/-- If `σ ≥ κ` and `σ ^< κ = σ`, then `(σ⁺) ^< κ = σ⁺`. -/
theorem succ_powerlt (hκ : ℵ₀ ≤ κ) (hσ : κ ≤ σ) (h : σ ^< κ = σ) : (succ σ) ^< κ = succ σ := by
  have hσ0 := hκ.trans hσ
  have hs : ℵ₀ ≤ succ σ := hσ0.trans (le_succ σ)
  refine (powerlt_eq_self_iff (one_lt_aleph0.trans_le hκ)).2 fun μ hμ => ?_
  refine power_le_of_lt_cof ?_ le_rfl hs fun β hβ => ?_
  · rw [(isRegular_succ hσ0).cof_ord]
    exact (hμ.trans_le hσ).trans (lt_succ σ)
  · calc β ^ μ ≤ σ ^ μ := power_le_power_right (le_of_lt_succ hβ)
      _ ≤ σ ^< κ := le_powerlt σ hμ
      _ = σ := h
      _ ≤ succ σ := le_succ σ

/-- If `κ ^< κ = κ`, then `2 ^< κ = κ`. -/
theorem two_powerlt_eq_of_powerlt_eq (hκ : ℵ₀ ≤ κ) (h : κ ^< κ = κ) : (2 : Cardinal.{u}) ^< κ = κ := by
  refine le_antisymm (powerlt_le.2 fun μ hμ => ?_) (le_two_powerlt κ)
  calc (2 : Cardinal.{u}) ^ μ ≤ κ ^ μ := power_le_power_right ((natCast_le_aleph0 (n := 2)).trans hκ)
    _ ≤ κ ^< κ := le_powerlt κ hμ
    _ = κ := h

/-- If `λ` is infinite and `λ ^< κ = λ`, then `κ ≤ cf λ`. -/
theorem le_cof_of_powerlt_eq (hσ : ℵ₀ ≤ σ) (h : σ ^< κ = σ) : κ ≤ σ.ord.cof := by
  by_contra! hlt
  exact ((lt_power_cof_ord hσ).trans_le ((le_powerlt σ hlt).trans_eq h)).false

/-- An infinite cardinal `κ` with `κ ^< κ = κ` is regular. -/
theorem isRegular_of_powerlt_eq (hκ : ℵ₀ ≤ κ) (h : κ ^< κ = κ) : κ.IsRegular :=
  ⟨hκ, le_cof_of_powerlt_eq hκ h⟩

/-- If `κ` is singular and `λ ^< κ = λ`, then `λ ^ κ = λ`. -/
theorem power_eq_of_powerlt_eq_of_not_isRegular (hκ : ℵ₀ ≤ κ) (hκ' : ¬ κ.IsRegular)
    (h : σ ^< κ = σ) : σ ^ κ = σ := by
  have hκ0 : κ ≠ 0 := (aleph0_pos.trans_le hκ).ne'
  have hle : ∀ c < κ, σ ^ c ≤ σ := powerlt_le.1 h.le
  have hσ : σ ≠ 0 := by
    rintro rfl
    simp [zero_powerlt hκ0] at h
  refine le_antisymm ?_ (self_le_power σ (Cardinal.one_le_iff_ne_zero.2 hκ0))
  obtain ⟨s, hs, hs'⟩ := exists_cof_eq κ.ord.ToType
  rw [Ordinal.cof_toType] at hs'
  have hsκ : #s < κ := hs'.trans_lt (IsSingular.of_not_isRegular hκ hκ').cof_ord_lt
  have hcover : κ ≤ sum fun x : s => #(Set.Iic x.1) := by
    have h1 : (⋃ x : s, Set.Iic x.1) = Set.univ := by
      refine Set.eq_univ_iff_forall.2 fun y => ?_
      obtain ⟨x, hx, hxy⟩ := hs y
      exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxy⟩
    have h2 := mk_iUnion_le_sum_mk (f := fun x : s => Set.Iic x.1)
    rwa [h1, mk_univ, mk_ord_toType] at h2
  calc σ ^ κ ≤ σ ^ (sum fun x : s => #(Set.Iic x.1)) := power_le_power_left hσ hcover
    _ = prod fun x : s => σ ^ #(Set.Iic x.1) := power_sum ..
    _ ≤ prod fun _ : s => σ := prod_le_prod _ _ fun x => hle _ <| by
        simpa using mk_Iic_lt x.1 (by simp) (by simpa using hκ)
    _ = σ ^ #s := by simp
    _ ≤ σ := hle _ hsκ

/-- Under the continuum hypothesis `ℵ₁ ^< ℵ₁ = ℵ₁`. -/
private theorem aleph_one_powerlt_aleph_one
    (h : (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) ≤ ℵ₁) : (ℵ₁ : Cardinal.{u}) ^< ℵ₁ = ℵ₁ := by
  have h1 : (ℵ₁ : Cardinal.{u}) = 2 ^ (ℵ₀ : Cardinal.{u}) := by
    refine h.antisymm' ?_
    rw [← succ_aleph0]
    exact succ_le_of_lt (cantor _)
  rw [← succ_aleph0, powerlt_succ (succ_ne_zero _), succ_aleph0, h1, ← power_mul, aleph0_mul_aleph0]

theorem aleph_two_eq : (ℵ_ 2 : Cardinal.{u}) = succ ℵ₁ := by
  rw [succ_aleph, one_add_one_eq_two]

/-- `ℵ₂ ^< ℵ₁ = ℵ₂ ^ ℵ₀ = max(ℵ₂, 2 ^ ℵ₀)`. -/
theorem aleph_two_powerlt_aleph_one :
    (ℵ_ 2 : Cardinal.{u}) ^< ℵ₁ = ℵ_ 2 ^ (ℵ₀ : Cardinal.{u}) ∧
      (ℵ_ 2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) = max (ℵ_ 2) (2 ^ (ℵ₀ : Cardinal.{u})) := by
  have h0 : (ℵ₀ : Cardinal.{u}) ≤ ℵ_ 2 := aleph0_le_aleph 2
  have h1 : (ℵ_ 2 : Cardinal.{u}) ^< ℵ₁ = ℵ_ 2 ^ (ℵ₀ : Cardinal.{u}) := by
    rw [← succ_aleph0, powerlt_succ (aleph0_pos.trans_le h0).ne']
  refine ⟨h1, le_antisymm ?_ (max_le (self_le_power _ one_le_aleph0)
    (power_le_power_right ((natCast_le_aleph0 (n := 2)).trans h0)))⟩
  rcases lt_or_ge ((2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u})) (ℵ_ 2) with h | h
  · rw [max_eq_left h.le, ← h1, aleph_two_eq]
    rw [aleph_two_eq] at h
    exact (succ_powerlt aleph0_lt_aleph_one.le le_rfl (aleph_one_powerlt_aleph_one (le_of_lt_succ h))).le
  · rw [max_eq_right h]
    calc (ℵ_ 2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) ≤ (2 ^ (ℵ₀ : Cardinal.{u})) ^ (ℵ₀ : Cardinal.{u}) :=
          power_le_power_right h
      _ = 2 ^ (ℵ₀ : Cardinal.{u}) := by rw [← power_mul, aleph0_mul_aleph0]

/-- `ℵ₂ ^< ℵ₁ = ℵ₂` if and only if `2 ^ ℵ₀ ≤ ℵ₂`. -/
theorem aleph_two_powerlt_aleph_one_iff :
    (ℵ_ 2 : Cardinal.{u}) ^< ℵ₁ = ℵ_ 2 ↔ (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) ≤ ℵ_ 2 := by
  rw [aleph_two_powerlt_aleph_one.1, aleph_two_powerlt_aleph_one.2, max_eq_left_iff]

/-- If `λ` is infinite and `λ ^< κ = λ`, then `κ ≤ λ`. -/
theorem le_of_powerlt_eq (hσ : ℵ₀ ≤ σ) (h : σ ^< κ = σ) : κ ≤ σ := by
  by_contra! hlt
  refine ((cantor σ).trans_le ?_).false
  calc (2 : Cardinal.{u}) ^ σ ≤ σ ^ σ := power_le_power_right ((natCast_le_aleph0 (n := 2)).trans hσ)
    _ ≤ σ ^< κ := le_powerlt σ hlt
    _ = σ := h

/-- The number of subsets of cardinality less than `κ` of a set of cardinality at most `μ`, if
`μ ^< κ = μ`. -/
theorem mk_subsets_lt_le {α : Type u} (hκ : ℵ₀ ≤ κ) (hκμ : κ ≤ μ) (hμ : μ ^< κ = μ) (hα : #α ≤ μ) :
    #{s : Set α // #s < κ} ≤ μ := by
  let F : (Σ a : κ.ord.ToType, Set.Iio a → α) → {s : Set α // #s < κ} := fun p =>
    ⟨Set.range p.2, mk_range_le.trans_lt (mk_Iio_toType_lt p.1)⟩
  have hF : Surjective F := by
    rintro ⟨s, hs⟩
    obtain ⟨a, ha⟩ := exists_mk_Iio_eq hs
    obtain ⟨e⟩ := Cardinal.eq.1 ha
    refine ⟨⟨a, fun i => e i⟩, Subtype.ext ?_⟩
    ext x
    refine ⟨?_, fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
    rintro ⟨i, rfl⟩
    exact (e i).2
  calc #{s : Set α // #s < κ} ≤ #(Σ a : κ.ord.ToType, Set.Iio a → α) := mk_le_of_surjective hF
    _ = sum fun a : κ.ord.ToType => #(Set.Iio a → α) := mk_sigma _
    _ ≤ sum fun _ : κ.ord.ToType => μ := sum_le_sum _ _ fun a => by
        rw [← power_def]
        exact (power_le_power_right hα).trans ((le_powerlt μ (mk_Iio_toType_lt a)).trans_eq hμ)
    _ = κ * μ := by simp
    _ ≤ μ * μ := by gcongr
    _ = μ := mul_eq_self (hκ.trans hκμ)

end ECGroups
