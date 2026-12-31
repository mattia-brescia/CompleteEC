/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.Construction.Existence
import ECGroups.EC.Automorphisms
import ECGroups.Paper.Main
import ECGroups.Paper.Section3

/-!
# The assertions of the introduction

Besides the numbered results, the introduction of the paper contains some assertions on the equivalence
`≡_{∞ω}`, on groups whose abelian subgroups are countable, on complete groups, and on the cardinality of
`κ`-existentially closed groups; the last ones show in which sense Corollaries 1.4 and 1.5 are optimal. They
depend on the following theorems from the literature, which are proved in this development.

* `intro_infEquiv_iff`: the theorem of Macintyre and Fischer on the existentially closed groups which satisfy
  the same sentences of `L_{∞ω}`.
* `intro_exists_iff`: the existence of `κ`-existentially closed groups. The paper quotes cases of this theorem
  from articles of Corson and Shelah and of Kaya, Kegel and Kuzucuoğlu.
* `intro_mk_mulAut`: the number of automorphisms of a `κ`-existentially closed group of regular cardinality
  `κ`, a theorem of Kaya, Kuzucuoğlu, Longobardi and Maj.
-/

open Cardinal Function Order

universe u v w

namespace ECGroups

/-! ### The equivalence `≡_{∞ω}` -/

/-- As a consequence of Karp's theorem, two groups `G` and `H` such that `G ≡_{∞ω} H` have the same countable
subgroups up to isomorphism. -/
theorem intro_countable_subgroups (G : Type u) [Group G] (H : Type v) [Group H]
    (h : InfEquiv.{u, v, max u v w} G H) (C : Type) [Group C] [Countable C] :
    (∃ j : C →* G, Injective j) ↔ ∃ j : C →* H, Injective j :=
  ⟨h.exists_injective_of_countable, InfEquiv.exists_injective_of_countable.{v, u, w} h.symm⟩

/-- The theorem of Macintyre and Fischer: two existentially closed groups `G` and `H` satisfy `G ≡_{∞ω} H` if
and only if they have the same finitely generated subgroups up to isomorphism. -/
theorem intro_infEquiv_iff (G : Type u) [Group G] (H : Type v) [Group H] (hG : IsExistentiallyClosed G)
    (hH : IsExistentiallyClosed H) :
    InfEquiv.{u, v, w} G H ↔ ∀ (F : Type) [Group F] [Group.FG F],
      (∃ j : F →* G, Injective j) ↔ ∃ j : F →* H, Injective j :=
  hG.infEquiv_iff hH

/-! ### Two theorems from the literature -/

/-- Let `κ` and `χ` be infinite cardinals. There is a `κ`-existentially closed group of cardinality `χ` if and
only if `χ ^< κ = χ`. -/
theorem intro_exists_iff (κ χ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (hχ : ℵ₀ ≤ χ) :
    (∃ (G : Type u) (_ : Group G), IsKappaExistentiallyClosed κ G ∧ #G = χ) ↔ χ ^< κ = χ :=
  exists_isKappaExistentiallyClosed_iff κ χ hκ hχ

/-- If `κ` is regular and `G` is a `κ`-existentially closed group of cardinality `κ`, then
`|Aut G| = 2 ^ κ`. -/
theorem intro_mk_mulAut (κ : Cardinal.{u}) (hκ : κ.IsRegular) (G : Type u) [Group G]
    (hG : IsKappaExistentiallyClosed κ G) (hGc : #G = κ) : #(MulAut G) = 2 ^ κ :=
  hG.mk_mulAut hκ hGc

/-! ### Groups whose abelian subgroups are countable -/

/-- If every subgroup of uncountable regular cardinality of a group `G` contains a free subgroup of the same
cardinality, then all the abelian subgroups of `G` are countable. -/
theorem intro_countable_of_free (G : Type u) [Group G]
    (h : ∀ S : Subgroup G, ℵ₀ < #S → (#S).IsRegular →
      ∃ F : Subgroup G, F ≤ S ∧ IsFreeGroup F ∧ #F = #S)
    (A : Subgroup G) (hA : IsMulCommutative A) : Countable A := by
  by_contra hc
  rw [← mk_le_aleph0_iff, not_le, ← succ_le_iff, succ_aleph0] at hc
  -- a subgroup `B` of `A` of cardinality `ℵ₁`
  obtain ⟨S, hS⟩ := le_mk_iff_exists_set.1 hc
  have hSc : #(Subtype.val '' S) = ℵ₁ := (mk_image_eq Subtype.val_injective).trans hS
  obtain ⟨B, hBA, hBc⟩ : ∃ B ≤ A, #B = ℵ₁ := by
    refine ⟨Subgroup.closure (Subtype.val '' S), (Subgroup.closure_le A).2 ?_, le_antisymm ?_ ?_⟩
    · rintro _ ⟨x, -, rfl⟩
      exact x.2
    · exact (mk_closure_le _).trans (max_le aleph0_lt_aleph_one.le hSc.le)
    · exact hSc.symm.trans_le (mk_le_mk_of_subset Subgroup.subset_closure)
  -- a free subgroup of `B` is abelian, hence cyclic
  obtain ⟨F, hFB, hF, hFc⟩ := h B (hBc ▸ aleph0_lt_aleph_one) (hBc ▸ isRegular_aleph_one)
  have := abBound_of_isFreeGroup le_rfl hF F le_rfl fun x hx y hy =>
    A.le_centralizer (hBA (hFB hy)) x (hBA (hFB hx))
  exact ((hFc.trans hBc).symm.trans_le this).not_gt aleph0_lt_aleph_one

/-- For every uncountable cardinal `χ` there is an existentially closed group of cardinality `χ` whose abelian
subgroups are all countable. -/
theorem intro_countable_abelian (χ : Cardinal.{u}) (hχ : ℵ₀ < χ) :
    ∃ (E : Type u) (_ : Group E), IsExistentiallyClosed E ∧ #E = χ ∧
      ∀ A : Subgroup E, IsMulCommutative A → Countable A := by
  -- Lemma 3.7 for a free group of rank `χ`
  have hc : #(FreeGroup χ.out) = χ := by
    rw [isFreeOfRank_mk (by simpa using hχ.le) (isFreeOfRank_freeGroup χ.out), mk_out]
  have hab : ∀ A : Subgroup (FreeGroup χ.out), IsMulCommutative A → Countable A := fun A _ =>
    mk_le_aleph0_iff.1 (abBound_of_isFreeGroup le_rfl (.ofMulEquiv Subgroup.topEquiv.symm) A le_top
      fun x hx y hy => A.le_centralizer hy x hx)
  obtain ⟨E, _, e, -, h1, h2, -, -, -, -, h3, -⟩ := lem_ec_extension χ hχ (FreeGroup χ.out) hc hab
    (I := PEmpty) (J := PEmpty) nofun nofun nofun nofun nofun nofun nofun
  exact ⟨E, inferInstance, h1, h2, h3⟩

/-! ### Complete groups -/

/-- The case `θ = κ` of Theorem 1.3: if `κ` is an uncountable regular cardinal and `(κ⁺) ^< κ = κ⁺`, there is
a complete `κ`-existentially closed group of cardinality `κ⁺`. -/
theorem intro_succ (κ : Cardinal.{u}) (hκ : ℵ₀ < κ) (hreg : κ.IsRegular) (h : (succ κ) ^< κ = succ κ) :
    ExistsCompleteKappaEC κ (succ κ) :=
  (thm_kappa_ec_complete κ κ hκ le_rfl hreg).1.2 h

/-- Completeness determines the entire automorphism group, not just its cardinality: a complete group `G` is
isomorphic to `Aut(G)`. -/
theorem intro_mulAut (G : Type u) [Group G] (hG : IsCompleteGroup G) : Nonempty (G ≃* MulAut G) :=
  hG.nonempty_mulEquiv

/-! ### Cardinal arithmetic -/

/-- The facts of cardinal arithmetic on which Corollary 1.4 depends. Let `κ` be an uncountable cardinal. If
`ρ = 2 ^ κ`, or if `κ` is regular and `ρ = 2 ^< κ`, then `ρ ^< κ = ρ`. If `σ ≥ κ` and `σ ^< κ = σ`, then
`(σ⁺) ^< κ = σ⁺`. If `κ` is regular and `κ ^< κ = κ`, then `2 ^< κ = κ`. -/
theorem intro_cardinal_arithmetic (κ : Cardinal.{u}) (hκ : ℵ₀ < κ) :
    ((2 : Cardinal.{u}) ^ κ) ^< κ = 2 ^ κ ∧
    (κ.IsRegular → ((2 : Cardinal.{u}) ^< κ) ^< κ = 2 ^< κ) ∧
    (∀ σ : Cardinal.{u}, κ ≤ σ → σ ^< κ = σ → (succ σ) ^< κ = succ σ) ∧
    (κ.IsRegular → κ ^< κ = κ → (2 : Cardinal.{u}) ^< κ = κ) :=
  ⟨two_power_powerlt hκ.le, two_powerlt_powerlt, fun _ => succ_powerlt hκ.le,
    fun _ => two_powerlt_eq_of_powerlt_eq hκ.le⟩

/-- The computation in the proof of Corollary 1.5: `ℵ₂ ^< ℵ₁ = ℵ₂ ^ ℵ₀ = max(ℵ₂, 2 ^ ℵ₀)`. -/
theorem intro_aleph_two_powerlt :
    (ℵ_ 2 : Cardinal.{u}) ^< ℵ₁ = ℵ_ 2 ^ (ℵ₀ : Cardinal.{u}) ∧
      (ℵ_ 2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) = max (ℵ_ 2) (2 ^ (ℵ₀ : Cardinal.{u})) :=
  aleph_two_powerlt_aleph_one

/-! ### Lower bounds for the cardinality -/

/-- Every `κ`-existentially closed group has cardinality at least `2 ^< κ`. -/
theorem intro_lower_bound (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (G : Type u) [Group G]
    (hG : IsKappaExistentiallyClosed κ G) : (2 : Cardinal.{u}) ^< κ ≤ #G := by
  have := (hG.isExistentiallyClosed hκ).infinite
  have h2 : (2 : Cardinal.{u}) ≤ #G := (natCast_le_aleph0 (n := 2)).trans (aleph0_le_mk G)
  refine (powerlt_le.2 fun μ hμ => ?_).trans_eq (hG.powerlt_eq hκ)
  exact (power_le_power_right h2).trans (le_powerlt _ hμ)

/-- If `κ` is singular and `λ` is the cardinality of a `κ`-existentially closed group, then `λ ^ κ = λ`, and
hence `λ ≥ 2 ^ κ`. -/
theorem intro_lower_bound_singular (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (hs : ¬ κ.IsRegular) (G : Type u)
    [Group G] (hG : IsKappaExistentiallyClosed κ G) : #G ^ κ = #G ∧ (2 : Cardinal.{u}) ^ κ ≤ #G := by
  have := (hG.isExistentiallyClosed hκ).infinite
  have h : #G ^ κ = #G := power_eq_of_powerlt_eq_of_not_isRegular hκ hs (hG.powerlt_eq hκ)
  have h2 : (2 : Cardinal.{u}) ≤ #G := (natCast_le_aleph0 (n := 2)).trans (aleph0_le_mk G)
  exact ⟨h, (power_le_power_right h2).trans_eq h⟩

/-- Corollary 1.4 is optimal in the sense that it gives a cardinality within two cardinal successors of the
lower bound `ρ`, which is `2 ^< κ` if `κ` is regular and `2 ^ κ` if `κ` is singular. -/
theorem intro_optimal (κ ρ : Cardinal.{u}) (hκ : ℵ₀ < κ) (hreg : κ.IsRegular → ρ = 2 ^< κ)
    (hsing : ¬ κ.IsRegular → ρ = 2 ^ κ) :
    (∀ (G : Type u) [Group G], IsKappaExistentiallyClosed κ G → ρ ≤ #G) ∧
      ExistsCompleteKappaEC κ (succ (succ ρ)) := by
  by_cases h : κ.IsRegular
  · rw [hreg h]
    exact ⟨fun G _ hG => intro_lower_bound κ hκ.le G hG, (cor_zfc_existence κ hκ).2.2.1 h⟩
  · rw [hsing h]
    exact ⟨fun G _ hG => (intro_lower_bound_singular κ hκ.le h G hG).2, (cor_zfc_existence κ hκ).1⟩

/-! ### The case `κ ^< κ = κ` -/

/-- Corollary 1.2 applies when `κ > ℵ₀` and `κ ^< κ = κ`. In this case `κ` is regular, `2 ^ ℵ₀ ≤ κ`, and there
is a `κ`-existentially closed group `G` of cardinality `κ`, to which the group `M` of Corollary 1.2 is
equivalent. -/
theorem intro_powerlt_self (κ : Cardinal.{u}) (hκ : ℵ₀ < κ) (h : κ ^< κ = κ) :
    κ.IsRegular ∧ (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) ≤ κ ∧
      ∃ (M : Type u) (_ : Group M), IsCompleteGroup M ∧ IsExistentiallyClosed M ∧ #M = succ κ ∧
        (∀ A : Subgroup M, IsMulCommutative A → Countable A) ∧
        (∀ (G : Type v) [Group G], IsExistentiallyClosed G → ContainsAllFG G → InfEquiv.{u, v, w} M G) ∧
        ∃ (G : Type u) (_ : Group G), IsKappaExistentiallyClosed κ G ∧ #G = κ ∧ InfEquiv.{u, u, w} M G := by
  have hreg : κ.IsRegular := isRegular_of_powerlt_eq hκ.le h
  have h2 : (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) ≤ κ :=
    (le_powerlt 2 hκ).trans_eq (two_powerlt_eq_of_powerlt_eq hκ.le h)
  obtain ⟨G, _, hG, hGc⟩ := (exists_isKappaExistentiallyClosed_iff κ κ hκ.le hκ.le).2 h
  obtain ⟨M, _, h1, h2', h3, h4, h5, -⟩ := cor_shelah_type.{u, v, w} κ hκ hreg (h2.trans (le_succ κ))
  exact ⟨hreg, h2, M, inferInstance, h1, h2', h3, h4, h5, G, inferInstance, hG, hGc,
    cor_shelah_type_universe h2' h5 G (hG.isExistentiallyClosed hκ.le) (hG.containsAllFG hκ)⟩

/-! ### Groups of cardinality `ℵ₁` and `ℵ₂` -/

/-- An `ℵ₁`-existentially closed group has cardinality at least `2 ^ ℵ₀ ≥ ℵ₁`. -/
theorem intro_continuum_le (G : Type u) [Group G] (hG : IsKappaExistentiallyClosed ℵ₁ G) :
    (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) ≤ #G ∧ ℵ₁ ≤ (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) := by
  refine ⟨(le_powerlt 2 aleph0_lt_aleph_one).trans (intro_lower_bound _ aleph0_lt_aleph_one.le G hG), ?_⟩
  rw [← succ_aleph0]
  exact succ_le_of_lt (cantor _)

/-- An `ℵ₁`-existentially closed group of cardinality `ℵ₁` exists exactly under the continuum hypothesis. It
has `2 ^ ℵ₁` automorphisms, and is not complete. -/
theorem intro_aleph_one :
    ((∃ (G : Type u) (_ : Group G), IsKappaExistentiallyClosed ℵ₁ G ∧ #G = ℵ₁) ↔
      (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) = ℵ₁) ∧
    ∀ (G : Type u) [Group G], IsKappaExistentiallyClosed ℵ₁ G → #G = ℵ₁ →
      #(MulAut G) = 2 ^ (ℵ₁ : Cardinal.{u}) ∧ ¬ IsCompleteGroup G := by
  refine ⟨⟨?_, fun h => ?_⟩, fun G _ hG hGc => ⟨hG.mk_mulAut isRegular_aleph_one hGc,
    hG.not_isCompleteGroup isRegular_aleph_one hGc⟩⟩
  · rintro ⟨G, _, hG, hGc⟩
    obtain ⟨h1, h2⟩ := intro_continuum_le G hG
    exact le_antisymm (h1.trans_eq hGc) h2
  · refine (exists_isKappaExistentiallyClosed_iff _ _ aleph0_lt_aleph_one.le aleph0_lt_aleph_one.le).2 ?_
    refine (powerlt_eq_self_iff (one_lt_aleph0.trans aleph0_lt_aleph_one)).2 fun μ hμ => ?_
    have hμ' : μ ≤ ℵ₀ := by rwa [← succ_aleph0, lt_succ_iff] at hμ
    calc (ℵ₁ : Cardinal.{u}) ^ μ ≤ ℵ₁ ^ (ℵ₀ : Cardinal.{u}) := power_le_power_left (aleph_pos 1).ne' hμ'
      _ = ℵ₁ := by rw [← h, ← power_mul, aleph0_mul_aleph0]

/-- A complete `ℵ₁`-existentially closed group has cardinality at least `ℵ₂`. -/
theorem intro_aleph_two_le (G : Type u) [Group G] (hG : IsKappaExistentiallyClosed ℵ₁ G)
    (hc : IsCompleteGroup G) : ℵ_ 2 ≤ #G := by
  obtain ⟨h1, h2⟩ := intro_continuum_le G hG
  rw [aleph_two_eq]
  exact succ_le_of_lt (lt_of_le_of_ne (h2.trans h1) fun h => (intro_aleph_one.2 G hG h.symm).2 hc)

/-- `ℵ₂` is the least cardinality of a complete `ℵ₁`-existentially closed group if and only if `2 ^ ℵ₀ ≤ ℵ₂`,
that is, if and only if there is such a group of cardinality `ℵ₂` (Corollary 1.5). -/
theorem intro_aleph_two_isLeast :
    IsLeast {μ : Cardinal.{u} | ExistsCompleteKappaEC ℵ₁ μ} (ℵ_ 2) ↔
      (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) ≤ ℵ_ 2 := by
  refine ⟨fun h => cor_aleph_two.1 h.1, fun h => ⟨cor_aleph_two.2 h, ?_⟩⟩
  rintro μ ⟨G, _, hc, hG, rfl⟩
  exact intro_aleph_two_le G hG hc

/-- There is an `ℵ₁`-existentially closed group of cardinality `ℵ₂` if and only if `2 ^ ℵ₀ ≤ ℵ₂`: the same
condition which characterizes the existence of a complete one (Corollary 1.5). -/
theorem intro_aleph_two :
    (∃ (G : Type u) (_ : Group G), IsKappaExistentiallyClosed ℵ₁ G ∧ #G = ℵ_ 2) ↔
      (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) ≤ ℵ_ 2 := by
  refine ⟨fun ⟨G, _, hG, hGc⟩ => (intro_continuum_le G hG).1.trans_eq hGc, fun h => ?_⟩
  obtain ⟨G, _, -, hG, hGc⟩ := cor_aleph_two.2 h
  exact ⟨G, inferInstance, hG, hGc⟩

/-- If `2 ^ ℵ₀ = ℵ₂`, then there are complete `ℵ₁`-existentially closed groups of cardinality `ℵ₂`, although
there is no `ℵ₁`-existentially closed group of cardinality `ℵ₁`. -/
theorem intro_continuum_eq_aleph_two (h : (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) = ℵ_ 2) :
    ExistsCompleteKappaEC.{u} ℵ₁ (ℵ_ 2) ∧
      ¬ ∃ (G : Type u) (_ : Group G), IsKappaExistentiallyClosed ℵ₁ G ∧ #G = ℵ₁ := by
  refine ⟨cor_aleph_two.2 h.le, fun h1 => ?_⟩
  have h2 := h.symm.trans (intro_aleph_one.1.1 h1)
  rw [aleph_two_eq] at h2
  exact (lt_succ _).ne' h2

/-! ### The case `κ = ℵ₀` -/

/-- For `κ = ℵ₀`, the existence of a complete `κ`-existentially closed group of cardinality `θ⁺`, for every
uncountable regular `θ`, follows from Theorem 1.1. -/
theorem intro_aleph0 (θ : Cardinal.{u}) (hθ : ℵ₀ < θ) (hreg : θ.IsRegular) :
    ExistsCompleteKappaEC ℵ₀ (succ θ) := by
  obtain ⟨M, _, h1, h2, h3, -⟩ := (thm_shelah_type θ hθ hreg).1
  exact ⟨M, inferInstance, h1, isKappaExistentiallyClosed_aleph0_iff.2 h2, h3⟩

end ECGroups
