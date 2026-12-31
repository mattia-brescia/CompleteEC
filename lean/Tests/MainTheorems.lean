/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups
import Tests.Chains
import Tests.CompleteGroups
import Tests.ExistentiallyClosed
import Tests.Infinitary

/-!
# The results of the introduction, stated literally

Theorems 1.1 and 1.3 and Corollaries 1.2, 1.4 and 1.5 of the paper are written here in elementary terms, and
deduced from the statements of the library (`ECGroups/Paper/Main.lean`). The first sentence of the abstract
and some assertions of the introduction follow. The statements are written by means of these notions:

* `LiteralComplete G` and `LiteralAbelian A`, defined in `Tests/CompleteGroups.lean`: the group `G` is
  complete, and the subgroup `A` is abelian;
* `LiteralEC G` and `LiteralKappaEC κ G`, defined in `Tests/ExistentiallyClosed.lean`: the group `G` is
  existentially closed, or `κ`-existentially closed, in terms of systems of equations and inequations;
* `LiteralContainsAllFG G`, defined in the same file: `G` contains a copy of every finitely generated group;
* `LiteralInfEquiv G H`, defined in `Tests/Infinitary.lean`: the relation `G ≡_{∞ω} H`, that is, `G` and `H`
  satisfy the same sentences of `L_{∞ω}`;
* `LiteralSucc κ κ'`, `LiteralPowerlt l κ ρ` and `LiteralRegular κ`, defined in `Tests/Chains.lean`:
  `κ' = κ⁺`, `ρ = l ^< κ`, and `κ` is a regular cardinal.

Notation. `∃ (M : Type u) (_ : Group M), …` means that there is a group `M` such that …. The isomorphisms from
`G` to `H` are the elements of `G ≃* H`; hence `G ≃* G` is the set of the automorphisms of `G`, and
`Nonempty (F ≃* B)` means that `F` and `B` are isomorphic. The cardinality of `X` is `#X`. The cardinal which
is called `λ` in the paper is called `l` here, since `λ` is a reserved symbol of Lean.

Universes. Every group belongs to a universe `Type u`. In `LiteralInfEquiv.{u, v, w} M G` the conjunctions and
the disjunctions are indexed by the sets in `Type w`. The universes which are not written in a statement are
arbitrary. The properties `LiteralEC G`, `LiteralContainsAllFG G` and, for infinite `κ`, `LiteralKappaEC κ G`
do not depend on them, because they are equivalent to the corresponding properties of the library.
-/

open Cardinal Function Order

universe u v w v' w'

namespace ECGroups.Tests

/-- There is a complete `κ`-existentially closed group of cardinality `μ`. -/
def ExistsLiteralCompleteKappaEC (κ μ : Cardinal.{u}) : Prop :=
  ∃ (N : Type u) (_ : Group N), LiteralComplete N ∧ LiteralKappaEC.{u, v, w} κ N ∧ #N = μ

/-- For infinite `κ`, the condition `ExistsCompleteKappaEC κ μ` of the library means that there is a complete
`κ`-existentially closed group of cardinality `μ`. -/
theorem existsCompleteKappaEC_iff_literal {κ μ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ExistsCompleteKappaEC κ μ ↔ ExistsLiteralCompleteKappaEC.{u, v, w} κ μ :=
  exists_congr fun _ => exists_congr fun _ => and_congr isCompleteGroup_iff_literalComplete
    (and_congr_left' (isKappaExistentiallyClosed_iff_literalKappaEC hκ))

/-- The bound on the abelian subgroups, in the form in which it occurs in the statements below. -/
private theorem card_le_of_literalAbelian {G : Type u} [Group G]
    (h : ∀ A : Subgroup G, IsMulCommutative A → Countable A) (A : Subgroup G) (hA : LiteralAbelian A) :
    #A ≤ ℵ₀ :=
  mk_le_aleph0_iff.2 (h A ((isMulCommutative_iff_literalAbelian A).2 hA))

/-! ### Theorem 1.1 and Corollary 1.2 -/

/-- **Theorem 1.1.** Let `κ > ℵ₀` be a regular cardinal, and let `κ' = κ⁺`. Then there exists a complete
existentially closed group `M` of cardinality `κ⁺` such that every abelian subgroup of `M` is countable. If
moreover `2 ^ ℵ₀ ≤ κ⁺`, then `M` can be chosen to contain an isomorphic copy of every finitely generated
group. -/
theorem thm_shelah_type_literal (κ κ' : Cardinal.{u}) (hκ : ℵ₀ < κ) (hreg : LiteralRegular κ)
    (hκ' : LiteralSucc κ κ') :
    (∃ (M : Type u) (_ : Group M), LiteralComplete M ∧ LiteralEC M ∧ #M = κ' ∧
      ∀ A : Subgroup M, LiteralAbelian A → #A ≤ ℵ₀) ∧
    (2 ^ ℵ₀ ≤ κ' →
      ∃ (M : Type u) (_ : Group M), LiteralComplete M ∧ LiteralEC M ∧ #M = κ' ∧
        (∀ A : Subgroup M, LiteralAbelian A → #A ≤ ℵ₀) ∧ LiteralContainsAllFG M) := by
  obtain rfl := succ_eq_iff_literalSucc.2 hκ'
  obtain ⟨⟨M, _, h1, h2, h3, h4⟩, h⟩ := thm_shelah_type κ hκ (isRegular_iff_literalRegular.2 hreg)
  refine ⟨⟨M, inferInstance, isCompleteGroup_iff_literalComplete.1 h1,
    isExistentiallyClosed_iff_literalEC.1 h2, h3, card_le_of_literalAbelian h4⟩, fun hc => ?_⟩
  obtain ⟨M, _, h1, h2, h3, h4, h5⟩ := h hc
  exact ⟨M, inferInstance, isCompleteGroup_iff_literalComplete.1 h1,
    isExistentiallyClosed_iff_literalEC.1 h2, h3, card_le_of_literalAbelian h4,
    containsAllFG_iff_literalContainsAllFG.1 h5⟩

/-- **Corollary 1.2.** Let `κ > ℵ₀` be a regular cardinal such that `2 ^ ℵ₀ ≤ κ⁺`, and let `κ' = κ⁺`. Then
there exists a complete existentially closed group `M` of cardinality `κ⁺`, all of whose abelian subgroups are
countable, such that `M ≡_{∞ω} G` for every existentially closed group `G` containing a copy of every finitely
generated group. In particular, `M ≡_{∞ω} G` for every `μ`-existentially closed group `G` with `μ > ℵ₀`. -/
theorem cor_shelah_type_literal (κ κ' : Cardinal.{u}) (hκ : ℵ₀ < κ) (hreg : LiteralRegular κ)
    (hκ' : LiteralSucc κ κ') (hc : 2 ^ ℵ₀ ≤ κ') :
    ∃ (M : Type u) (_ : Group M), LiteralComplete M ∧ LiteralEC M ∧ #M = κ' ∧
      (∀ A : Subgroup M, LiteralAbelian A → #A ≤ ℵ₀) ∧
      (∀ (G : Type v) [Group G], LiteralEC G → LiteralContainsAllFG G → LiteralInfEquiv.{u, v, w} M G) ∧
      ∀ (μ : Cardinal.{v}) (G : Type v) [Group G], ℵ₀ < μ → LiteralKappaEC μ G →
        LiteralInfEquiv.{u, v, w} M G := by
  obtain rfl := succ_eq_iff_literalSucc.2 hκ'
  obtain ⟨M, _, h1, h2, h3, h4, h5, h6⟩ :=
    cor_shelah_type.{u, v, w} κ hκ (isRegular_iff_literalRegular.2 hreg) hc
  exact ⟨M, inferInstance, isCompleteGroup_iff_literalComplete.1 h1,
    isExistentiallyClosed_iff_literalEC.1 h2, h3, card_le_of_literalAbelian h4,
    fun G _ hG hG' => literalInfEquiv_iff_infEquiv.2 (h5 G (isExistentiallyClosed_iff_literalEC.2 hG)
      (containsAllFG_iff_literalContainsAllFG.2 hG')),
    fun μ G _ hμ hG => literalInfEquiv_iff_infEquiv.2 (h6 μ G hμ
      ((isKappaExistentiallyClosed_iff_literalKappaEC hμ.le).2 hG))⟩

/-- One group `M` as in Corollary 1.2 is good for the groups `G` of all universes. Let `M` be an existentially
closed group such that `M ≡_{∞ω} G` for every existentially closed group `G` in `Type v` containing a copy of
every finitely generated group. Then the same holds for the groups `G` in any other universe `Type v'`, also
when the conjunctions and disjunctions are indexed by the sets in another universe `Type w'`; and
`M ≡_{∞ω} G` for every `μ`-existentially closed group `G` in `Type v'` with `μ > ℵ₀`. -/
theorem cor_shelah_type_literal_universe {M : Type u} [Group M] (hM : LiteralEC M)
    (h : ∀ (G : Type v) [Group G], LiteralEC G → LiteralContainsAllFG G → LiteralInfEquiv.{u, v, w} M G) :
    (∀ (G : Type v') [Group G], LiteralEC G → LiteralContainsAllFG G → LiteralInfEquiv.{u, v', w'} M G) ∧
      ∀ (μ : Cardinal.{v'}) (G : Type v') [Group G], ℵ₀ < μ → LiteralKappaEC μ G →
        LiteralInfEquiv.{u, v', w'} M G := by
  have key (G : Type v') [Group G] (hG : IsExistentiallyClosed G) (hG' : ContainsAllFG G) :
      LiteralInfEquiv.{u, v', w'} M G :=
    literalInfEquiv_iff_infEquiv.2 (cor_shelah_type_universe.{u, v, w, v', w'}
      (isExistentiallyClosed_iff_literalEC.2 hM) (fun G _ hG hG' => literalInfEquiv_iff_infEquiv.1
        (h G (isExistentiallyClosed_iff_literalEC.1 hG) (containsAllFG_iff_literalContainsAllFG.1 hG')))
      G hG hG')
  refine ⟨fun G _ hG hG' => key G (isExistentiallyClosed_iff_literalEC.2 hG)
    (containsAllFG_iff_literalContainsAllFG.2 hG'), fun μ G _ hμ hG => ?_⟩
  replace hG := (isKappaExistentiallyClosed_iff_literalKappaEC hμ.le).2 hG
  exact key G (hG.isExistentiallyClosed hμ.le) (hG.containsAllFG hμ)

/-! ### Theorem 1.3 and Corollaries 1.4 and 1.5 -/

/-- **Theorem 1.3.** Let `κ > ℵ₀` be a cardinal and let `θ ≥ κ` be a regular cardinal. Put `l = θ⁺`. Then
there exists a complete `κ`-existentially closed group `N` of cardinality `l` if and only if `l ^< κ = l`. In
this case, `N` can be chosen so that every maximal abelian subgroup of `N` has cardinality `κ`. -/
theorem thm_kappa_ec_complete_literal (κ θ l : Cardinal.{u}) (hκ : ℵ₀ < κ) (hθ : κ ≤ θ)
    (hreg : LiteralRegular θ) (hl : LiteralSucc θ l) :
    ((∃ (N : Type u) (_ : Group N), LiteralComplete N ∧ LiteralKappaEC κ N ∧ #N = l) ↔
      LiteralPowerlt l κ l) ∧
    (LiteralPowerlt l κ l →
      ∃ (N : Type u) (_ : Group N), LiteralComplete N ∧ LiteralKappaEC κ N ∧ #N = l ∧
        ∀ A : Subgroup N, LiteralAbelian A → (∀ B : Subgroup N, LiteralAbelian B → A ≤ B → B = A) →
          #A = κ) := by
  obtain rfl := succ_eq_iff_literalSucc.2 hl
  obtain ⟨h, h'⟩ := thm_kappa_ec_complete κ θ hκ hθ (isRegular_iff_literalRegular.2 hreg)
  rw [← powerlt_eq_iff_literalPowerlt]
  refine ⟨(existsCompleteKappaEC_iff_literal hκ.le).symm.trans h, fun hp => ?_⟩
  obtain ⟨N, _, h1, h2, h3, h4⟩ := h' hp
  refine ⟨N, inferInstance, isCompleteGroup_iff_literalComplete.1 h1,
    (isKappaExistentiallyClosed_iff_literalKappaEC hκ.le).1 h2, h3, fun A hA hmax => h4 A ?_⟩
  simp only [isMulCommutative_iff_literalAbelian]
  exact ⟨hA, fun B hB hAB => (hmax B hB hAB).le⟩

/-- **Corollary 1.4.** Let `κ` be an uncountable cardinal. Then there is a complete `κ`-existentially closed
group of cardinality `(2 ^ κ)⁺⁺`, and of cardinality `(2 ^ κ)⁺` if `2 ^ κ` is regular. If `κ` is regular,
there is such a group of cardinality `(2 ^< κ)⁺⁺`, and of cardinality `(2 ^< κ)⁺` if `2 ^< κ` is regular. In
particular, if `κ ^< κ = κ`, there is a complete `κ`-existentially closed group of cardinality `κ⁺`.
Consequently, for every uncountable regular `κ`, Question 20.40 of the Kourovka Notebook has a negative answer
even within complete groups: it is not true that `|Aut(G)| = 2 ^ |G|` for every complete `κ`-existentially
closed group `G` of cardinality greater than `κ`. In the formal statement `ρ = 2 ^< κ`, and `σ` and `σ'` are
the first and the second successor of `2 ^ κ`, or of `ρ`. -/
theorem cor_zfc_existence_literal (κ : Cardinal.{u}) (hκ : ℵ₀ < κ) :
    (∀ σ σ' : Cardinal.{u}, LiteralSucc (2 ^ κ) σ → LiteralSucc σ σ' →
      ExistsLiteralCompleteKappaEC κ σ' ∧
      (LiteralRegular (2 ^ κ) → ExistsLiteralCompleteKappaEC κ σ)) ∧
    (LiteralRegular κ → ∀ ρ σ σ' : Cardinal.{u}, LiteralPowerlt 2 κ ρ → LiteralSucc ρ σ → LiteralSucc σ σ' →
      ExistsLiteralCompleteKappaEC κ σ' ∧
      (LiteralRegular ρ → ExistsLiteralCompleteKappaEC κ σ)) ∧
    (LiteralPowerlt κ κ κ → ∀ κ' : Cardinal.{u}, LiteralSucc κ κ' → ExistsLiteralCompleteKappaEC κ κ') ∧
    (LiteralRegular κ → ¬ ∀ (G : Type u) [Group G],
      LiteralComplete G → LiteralKappaEC κ G → κ < #G → #(G ≃* G) = 2 ^ #G) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := cor_zfc_existence κ hκ
  simp only [← succ_eq_iff_literalSucc, ← powerlt_eq_iff_literalPowerlt, ← isRegular_iff_literalRegular]
  refine ⟨?_, ?_, ?_, fun hreg h => ?_⟩
  · rintro _ _ rfl rfl
    exact ⟨(existsCompleteKappaEC_iff_literal hκ.le).1 h1,
      fun hr => (existsCompleteKappaEC_iff_literal hκ.le).1 (h2 hr)⟩
  · rintro hreg _ _ _ rfl rfl rfl
    exact ⟨(existsCompleteKappaEC_iff_literal hκ.le).1 (h3 hreg),
      fun hr => (existsCompleteKappaEC_iff_literal hκ.le).1 (h4 hreg hr)⟩
  · rintro hp _ rfl
    exact (existsCompleteKappaEC_iff_literal hκ.le).1 (h5 hp)
  · obtain ⟨_, G, _, hμ, rfl, hG, hG', hne⟩ := h6 hreg
    exact hne (h G (isCompleteGroup_iff_literalComplete.1 hG')
      ((isKappaExistentiallyClosed_iff_literalKappaEC hκ.le).1 hG) hμ)

/-- **Corollary 1.5.** There is a complete `ℵ₁`-existentially closed group of cardinality `ℵ₂` if and only if
`2 ^ ℵ₀ ≤ ℵ₂`. Here `κ₁ = ℵ₁` is the successor of `ℵ₀`, and `κ₂ = ℵ₂` is the successor of `ℵ₁`. -/
theorem cor_aleph_two_literal (κ₁ κ₂ : Cardinal.{u}) (h₁ : LiteralSucc ℵ₀ κ₁) (h₂ : LiteralSucc κ₁ κ₂) :
    ExistsLiteralCompleteKappaEC κ₁ κ₂ ↔ 2 ^ ℵ₀ ≤ κ₂ := by
  obtain rfl : ℵ₁ = κ₁ := succ_aleph0.symm.trans (succ_eq_iff_literalSucc.2 h₁)
  obtain rfl : ℵ_ 2 = κ₂ := aleph_two_eq.trans (succ_eq_iff_literalSucc.2 h₂)
  exact (existsCompleteKappaEC_iff_literal aleph0_lt_aleph_one.le).symm.trans cor_aleph_two

/-! ### The abstract -/

/-- The first sentence of the abstract. For every uncountable regular cardinal `κ` there is a complete
existentially closed group `M` of cardinality `κ' = κ⁺` all of whose abelian subgroups are countable; if
`2 ^ ℵ₀ ≤ κ⁺`, it can be chosen to be `L_{∞ω}`-equivalent to every `κ`-existentially closed group. -/
theorem abstract_first_sentence_literal (κ κ' : Cardinal.{u}) (hκ : ℵ₀ < κ) (hreg : LiteralRegular κ)
    (hκ' : LiteralSucc κ κ') :
    (∃ (M : Type u) (_ : Group M), LiteralComplete M ∧ LiteralEC M ∧ #M = κ' ∧
      ∀ A : Subgroup M, LiteralAbelian A → #A ≤ ℵ₀) ∧
    (2 ^ ℵ₀ ≤ κ' →
      ∃ (M : Type u) (_ : Group M), LiteralComplete M ∧ LiteralEC M ∧ #M = κ' ∧
        (∀ A : Subgroup M, LiteralAbelian A → #A ≤ ℵ₀) ∧
        ∀ (G : Type u) [Group G], LiteralKappaEC κ G → LiteralInfEquiv.{u, u, w} M G) := by
  refine ⟨(thm_shelah_type_literal.{u, _, _, 0, 0, 0} κ κ' hκ hreg hκ').1, fun hc => ?_⟩
  obtain ⟨M, _, h1, h2, h3, h4, -, h5⟩ :=
    cor_shelah_type_literal.{u, u, w, _, _, 0, 0, 0} κ κ' hκ hreg hκ' hc
  exact ⟨M, inferInstance, h1, h2, h3, h4, fun G _ hG => h5 κ G hκ hG⟩

/-! ### Some assertions of the introduction -/

/-- As a consequence of Karp's theorem, if `G ≡_{∞ω} H` then `G` and `H` have the same countable subgroups up
to isomorphism. Here the conjunctions and the disjunctions are indexed by the sets in an arbitrary universe
which is not smaller than those of `G` and `H`. -/
theorem intro_countable_subgroups_literal {G : Type u} [Group G] {H : Type v} [Group H]
    (h : LiteralInfEquiv.{u, v, max u v w} G H) :
    (∀ A : Subgroup G, #A ≤ ℵ₀ → ∃ B : Subgroup H, Nonempty (A ≃* B)) ∧
      ∀ B : Subgroup H, #B ≤ ℵ₀ → ∃ A : Subgroup G, Nonempty (B ≃* A) := by
  replace h := literalInfEquiv_iff_infEquiv.1 h
  constructor
  · intro A hA
    have := mk_le_aleph0_iff.1 hA
    obtain ⟨j, hj⟩ := h.exists_injective_of_countable ⟨A.subtype, A.subtype_injective⟩
    exact ⟨j.range, ⟨MonoidHom.ofInjective hj⟩⟩
  · intro B hB
    have := mk_le_aleph0_iff.1 hB
    obtain ⟨j, hj⟩ := InfEquiv.exists_injective_of_countable.{v, u, w} h.symm
      ⟨B.subtype, B.subtype_injective⟩
    exact ⟨j.range, ⟨MonoidHom.ofInjective hj⟩⟩

/-- The theorem of Macintyre and Fischer: two existentially closed groups `G` and `H` satisfy `G ≡_{∞ω} H` if
and only if they have the same finitely generated subgroups up to isomorphism. -/
theorem intro_infEquiv_iff_literal {G : Type u} [Group G] {H : Type v} [Group H] (hG : LiteralEC G)
    (hH : LiteralEC H) :
    LiteralInfEquiv.{u, v, w} G H ↔
      (∀ A : Subgroup G, A.FG → ∃ B : Subgroup H, Nonempty (A ≃* B)) ∧
        ∀ B : Subgroup H, B.FG → ∃ A : Subgroup G, Nonempty (B ≃* A) :=
  literalInfEquiv_iff_infEquiv.trans <| (intro_infEquiv_iff G H
    (isExistentiallyClosed_iff_literalEC.2 hG) (isExistentiallyClosed_iff_literalEC.2 hH)).trans
      sameFGSubgroups_iff_exists_subgroup

/-- A `μ`-existentially closed group `G` with `μ > ℵ₀` contains a copy of every countable group `C`. -/
theorem LiteralKappaEC.exists_subgroup_mulEquiv_of_countable {μ : Cardinal.{u}} {G : Type u} [Group G]
    (hG : LiteralKappaEC μ G) (hμ : ℵ₀ < μ) (C : Type v) [Group C] (hC : #C ≤ ℵ₀) :
    ∃ B : Subgroup G, Nonempty (C ≃* B) := by
  have := mk_le_aleph0_iff.1 hC
  have : Countable (Shrink.{u} C) := (equivShrink.{u} C).symm.injective.countable
  obtain ⟨j, hj⟩ := ((isKappaExistentiallyClosed_iff_literalKappaEC hμ.le).2 hG).exists_embedding hμ.le
    (Shrink.{u} C) (mk_le_aleph0.trans_lt hμ)
  exact ⟨j.range, ⟨Shrink.mulEquiv.symm.trans (MonoidHom.ofInjective hj)⟩⟩

open scoped Ordinal in
/-- In Theorem 1.3 and in the first sentence of Corollary 1.4 the cardinal `κ` may be singular. For instance,
`ℵ_ω` is not regular, and there is a complete `ℵ_ω`-existentially closed group of cardinality
`σ' = (2 ^ ℵ_ω)⁺⁺`. -/
theorem exists_literalComplete_aleph_omega (σ σ' : Cardinal.{u}) (h₁ : LiteralSucc (2 ^ ℵ_ ω) σ)
    (h₂ : LiteralSucc σ σ') :
    ¬ LiteralRegular (ℵ_ ω : Cardinal.{u}) ∧ ExistsLiteralCompleteKappaEC (ℵ_ ω) σ' := by
  obtain rfl := succ_eq_iff_literalSucc.2 h₁
  obtain rfl := succ_eq_iff_literalSucc.2 h₂
  refine ⟨fun h => ?_, (existsCompleteKappaEC_iff_literal (aleph0_le_aleph ω)).1
    (cor_zfc_existence (ℵ_ ω) (by simp)).1⟩
  have h1 := (isRegular_iff_literalRegular.2 h).cof_ord
  rw [ord_aleph, Ordinal.cof_omega Ordinal.isSuccLimit_omega0, Ordinal.cof_omega0] at h1
  exact absurd h1 (by simp)

end ECGroups.Tests
