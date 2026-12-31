/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.Construction.Master
import ECGroups.EC.Tasks
import ECGroups.EC.Necessity
import ECGroups.Infinitary
import ECGroups.SetTheory.CardinalArith

/-!
# The main theorems of the paper and their corollaries
-/

open Cardinal Function Order

universe u v w v' w'

namespace ECGroups

/-! ### The construction of the groups -/

/-- The groups of Theorem 1.3. -/
theorem exists_complete_kappa_ec (κ θ : Cardinal.{u}) (hκ : ℵ₀ < κ) (hθ : κ ≤ θ) (hreg : θ.IsRegular)
    (hpow : succ θ ^< κ = succ θ) :
    ∃ (N : Type u) (_ : Group N), IsCompleteGroup N ∧ IsKappaExistentiallyClosed κ N ∧
      #N = succ θ ∧
      ∀ A : Subgroup N, Maximal (fun A : Subgroup N => IsMulCommutative A) A → #A = κ := by
  have hθ' : ℵ₀ < θ := hκ.trans_le hθ
  obtain ⟨U, _, ⟨amb⟩⟩ := exists_ambient θ hθ'.le
  obtain ⟨Λ, T, hΛ, hT, hec⟩ := exists_tasks hκ.le (hθ.trans (le_succ θ)) hpow U
  obtain ⟨N, hchain, hcard, hcomplete, hMc, hab, hsol⟩ := master hκ.le hθ hreg hθ' amb hΛ T hT
  have hlim : IsSuccLimit (succ θ).ord := isSuccLimit_ord (hθ'.le.trans (le_succ θ))
  have hkec : IsKappaExistentiallyClosed κ (chainUnion (succ θ).ord N) := by
    refine hec _ fun Y hY hYc => ?_
    obtain ⟨α, hα, hYα⟩ := exists_subset_of_card_lt_cof hchain.mono hlim hY (by
      rw [cof_ord_succ hθ'.le]
      exact hYc.trans_le (hθ.trans (le_succ θ)))
    exact ⟨N α, le_chainUnion hα, (hcard α hα).le.trans (le_succ θ), hYα, hsol α hα⟩
  refine ⟨chainUnion (succ θ).ord N, inferInstance, hcomplete, hkec, hMc, fun A hA => ?_⟩
  exact le_antisymm (abBound_iff.1 hab A hA.prop) (hkec.le_card_of_maximal hκ.le hA)

/-- The groups of Theorem 1.1, containing copies of the members of a given family of finitely generated
groups. -/
theorem exists_complete_ec (κ : Cardinal.{u}) (hκ : ℵ₀ < κ) (hreg : κ.IsRegular) {Λ' : Type u}
    (hΛ' : #Λ' ≤ succ κ) (F : Λ' → Type u) [∀ l, Group (F l)]
    (hF : ∀ l, KGen ℵ₀ (⊤ : Subgroup (F l))) :
    ∃ (M : Type u) (_ : Group M), IsCompleteGroup M ∧ IsExistentiallyClosed M ∧ #M = succ κ ∧
      (∀ A : Subgroup M, IsMulCommutative A → Countable A) ∧
      ∀ l, ∃ j : F l →* M, Injective j := by
  have hsκ : ℵ₀ ≤ succ κ := hκ.le.trans (le_succ κ)
  obtain ⟨U, _, ⟨amb⟩⟩ := exists_ambient κ hκ.le
  obtain ⟨Λ, T, hΛ, hT, hec⟩ := exists_tasks le_rfl hsκ (powerlt_aleph0_eq_self hsκ) U
  -- the embedding of `F l` is an extension problem over the trivial subgroup
  let T' : Λ' → ExtTask ℵ₀ U := fun l =>
    { K := ⊥
      L := F l
      i := 1
      inj := injective_of_subsingleton _
      genK := kGen_bot aleph0_ne_zero
      genL := hF l }
  obtain ⟨N, hchain, hcard, hcomplete, hMc, hab, hsol⟩ := master le_rfl hκ.le hreg hκ amb
    (Λ := Λ ⊕ Λ') (by
      rw [mk_sum, lift_id, lift_id]
      exact (add_le_add hΛ hΛ').trans (add_eq_self hsκ).le)
    (fun N l => Sum.elim (T N) T' l) (by
      rintro N (l | l)
      · exact hT N l
      · exact bot_le)
  have hlim : IsSuccLimit (succ κ).ord := isSuccLimit_ord hsκ
  have hkec : IsKappaExistentiallyClosed ℵ₀ (chainUnion (succ κ).ord N) := by
    refine hec _ fun Y hY hYc => ?_
    obtain ⟨α, hα, hYα⟩ := exists_subset_of_card_lt_cof hchain.mono hlim hY (by
      rw [cof_ord_succ hκ.le]
      exact hYc.trans_le hsκ)
    exact ⟨N α, le_chainUnion hα, (hcard α hα).le.trans (le_succ κ), hYα, fun l =>
      hsol α hα (Sum.inl l)⟩
  refine ⟨chainUnion (succ κ).ord N, inferInstance, hcomplete,
    isKappaExistentiallyClosed_aleph0_iff.1 hkec, hMc, abBound_aleph0_iff.1 hab, fun l => ?_⟩
  obtain ⟨j, hj, -, hjN⟩ := hsol 0 hlim.bot_lt (Sum.inr l)
  exact ⟨j.codRestrict _ fun x => hjN ⟨x, rfl⟩, fun x y h => hj (congrArg Subtype.val h)⟩

/-! ### The theorems of the introduction -/

/-- **Theorem 1.1** (`thm:shelah-type`). Let `κ > ℵ₀` be a regular cardinal. Then there exists a complete
existentially closed group `M` of cardinality `κ⁺` such that every abelian subgroup of `M` is countable. If
moreover `2 ^ ℵ₀ ≤ κ⁺`, then `M` can be chosen to contain an isomorphic copy of every finitely generated
group. -/
theorem thm_shelah_type (κ : Cardinal.{u}) (hκ : ℵ₀ < κ) (hreg : κ.IsRegular) :
    (∃ (M : Type u) (_ : Group M), IsCompleteGroup M ∧ IsExistentiallyClosed M ∧ #M = succ κ ∧
      ∀ A : Subgroup M, IsMulCommutative A → Countable A) ∧
    ((2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) ≤ succ κ →
      ∃ (M : Type u) (_ : Group M), IsCompleteGroup M ∧ IsExistentiallyClosed M ∧ #M = succ κ ∧
        (∀ A : Subgroup M, IsMulCommutative A → Countable A) ∧ ContainsAllFG M) := by
  constructor
  · obtain ⟨M, _, h1, h2, h3, h4, -⟩ := exists_complete_ec κ hκ hreg (Λ' := PEmpty.{u + 1})
      (by simp) (fun _ => PUnit) (fun l => l.elim)
    exact ⟨M, inferInstance, h1, h2, h3, h4⟩
  · intro hc
    obtain ⟨Λ', F, _, hΛ', hF, hall⟩ := exists_fg_family.{u}
    obtain ⟨M, _, h1, h2, h3, h4, h5⟩ := exists_complete_ec κ hκ hreg (Λ' := Λ')
      (hΛ'.trans (by rwa [← two_power_aleph0])) F hF
    refine ⟨M, inferInstance, h1, h2, h3, h4, fun H _ _ => ?_⟩
    obtain ⟨l, ⟨e⟩⟩ := hall H
    obtain ⟨j, hj⟩ := h5 l
    exact ⟨j.comp e.toMonoidHom, hj.comp e.injective⟩

/-- **Corollary 1.2** (`cor:shelah-type`). Let `κ > ℵ₀` be a regular cardinal such that `2 ^ ℵ₀ ≤ κ⁺`. Then
there exists a complete existentially closed group `M` of cardinality `κ⁺`, all of whose abelian subgroups are
countable, such that `M ≡_{∞ω} G` for every existentially closed group `G` containing a copy of every finitely
generated group. In particular, `M ≡_{∞ω} G` for every `μ`-existentially closed group `G` with `μ > ℵ₀`. -/
theorem cor_shelah_type (κ : Cardinal.{u}) (hκ : ℵ₀ < κ) (hreg : κ.IsRegular)
    (hc : (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) ≤ succ κ) :
    ∃ (M : Type u) (_ : Group M), IsCompleteGroup M ∧ IsExistentiallyClosed M ∧ #M = succ κ ∧
      (∀ A : Subgroup M, IsMulCommutative A → Countable A) ∧
      (∀ (G : Type v) [Group G], IsExistentiallyClosed G → ContainsAllFG G → InfEquiv.{u, v, w} M G) ∧
      ∀ (μ : Cardinal.{v}) (G : Type v) [Group G], ℵ₀ < μ → IsKappaExistentiallyClosed μ G →
        InfEquiv.{u, v, w} M G := by
  obtain ⟨M, _, h1, h2, h3, h4, h5⟩ := (thm_shelah_type κ hκ hreg).2 hc
  have key : ∀ (G : Type v) [Group G], IsExistentiallyClosed G → ContainsAllFG G →
      InfEquiv.{u, v, w} M G := fun G _ hG hGall =>
    (h2.infEquiv_iff hG).2 fun F _ _ => ⟨fun _ => hGall F, fun _ => h5 F⟩
  exact ⟨M, inferInstance, h1, h2, h3, h4, key, fun μ G _ hμ hG =>
    key G (hG.isExistentiallyClosed hμ.le) (hG.containsAllFG hμ)⟩

/-- In Corollary 1.2 the group `M` is the same for the groups `G` of all universes: if an existentially closed
group `M` satisfies the conclusion for the groups `G` of one universe, it satisfies it for those of every
universe. -/
theorem cor_shelah_type_universe {M : Type u} [Group M] (hM : IsExistentiallyClosed M)
    (h : ∀ (G : Type v) [Group G], IsExistentiallyClosed G → ContainsAllFG G → InfEquiv.{u, v, w} M G)
    (G : Type v') [Group G] (hG : IsExistentiallyClosed G) (hGall : ContainsAllFG G) :
    InfEquiv.{u, v', w'} M G := by
  -- there is a group `G₀` in the universe `v` to which the hypothesis applies
  obtain ⟨G₀, _, -, h₀, -, -, hall⟩ := (thm_shelah_type.{v} (succ (2 ^ (ℵ₀ : Cardinal.{v})))
    ((cantor _).trans (lt_succ _)) (isRegular_succ (cantor _).le)).2 ((le_succ _).trans (le_succ _))
  exact (hM.infEquiv_iff hG).2 fun F _ _ =>
    ⟨fun _ => hGall F, fun _ => ((h G₀ h₀ hall).sameFGSubgroups F).2 (hall F)⟩

/-- **Theorem 1.3** (`thm:kappa-ec-complete`). Let `κ > ℵ₀` be a cardinal and let `θ ≥ κ` be a regular
cardinal. Put `λ = θ⁺`. Then there exists a complete `κ`-existentially closed group `N` of cardinality `λ` if
and only if `λ ^< κ = λ`. In this case, `N` can be chosen so that every maximal abelian subgroup of `N` has
cardinality `κ`. -/
theorem thm_kappa_ec_complete (κ θ : Cardinal.{u}) (hκ : ℵ₀ < κ) (hθ : κ ≤ θ) (hreg : θ.IsRegular) :
    ((∃ (N : Type u) (_ : Group N), IsCompleteGroup N ∧ IsKappaExistentiallyClosed κ N ∧
        #N = succ θ) ↔ succ θ ^< κ = succ θ) ∧
    (succ θ ^< κ = succ θ →
      ∃ (N : Type u) (_ : Group N), IsCompleteGroup N ∧ IsKappaExistentiallyClosed κ N ∧
        #N = succ θ ∧
        ∀ A : Subgroup N, Maximal (fun A : Subgroup N => IsMulCommutative A) A → #A = κ) := by
  have hex := exists_complete_kappa_ec κ θ hκ hθ hreg
  refine ⟨⟨?_, fun h => ?_⟩, hex⟩
  · rintro ⟨N, _, -, hN, hNc⟩
    have : Infinite N := by
      rw [infinite_iff, hNc]
      exact hκ.le.trans (hθ.trans (le_succ θ))
    rw [← hNc]
    exact hN.powerlt_eq hκ.le
  · obtain ⟨N, _, h1, h2, h3, -⟩ := hex h
    exact ⟨N, inferInstance, h1, h2, h3⟩

/-- In a `κ`-existentially closed group every maximal abelian subgroup has cardinality at least `κ`: the value
`κ` of Theorem 1.3 is the smallest possible one (Section 7). -/
theorem sec7_le_card_of_maximal (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (G : Type u) [Group G]
    (hG : IsKappaExistentiallyClosed κ G) (A : Subgroup G)
    (hA : Maximal (fun A : Subgroup G => IsMulCommutative A) A) : κ ≤ #A :=
  hG.le_card_of_maximal hκ hA

/-- The existence of complete `κ`-existentially closed groups of cardinality `σ⁺`, where `σ ≥ κ` is regular
and `σ ^< κ = σ`. -/
theorem existsCompleteKappaEC_succ {κ σ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hσ : κ ≤ σ)
    (hreg : σ.IsRegular) (h : σ ^< κ = σ) : ExistsCompleteKappaEC κ (succ σ) :=
  (thm_kappa_ec_complete κ σ hκ hσ hreg).1.2 (succ_powerlt hκ.le hσ h)

/-- The existence of complete `κ`-existentially closed groups of cardinality `σ⁺⁺`, where `σ ≥ κ` and
`σ ^< κ = σ`. -/
theorem existsCompleteKappaEC_succ_succ {κ σ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hσ : κ ≤ σ)
    (h : σ ^< κ = σ) : ExistsCompleteKappaEC κ (succ (succ σ)) :=
  existsCompleteKappaEC_succ hκ (hσ.trans (le_succ σ)) (isRegular_succ (hκ.le.trans hσ))
    (succ_powerlt hκ.le hσ h)

/-- The automorphism group of a complete group `G` is isomorphic to `G`. -/
theorem IsCompleteGroup.nonempty_mulEquiv {G : Type u} [Group G] (hG : IsCompleteGroup G) :
    Nonempty (G ≃* MulAut G) := by
  refine ⟨MulEquiv.ofBijective (MulAut.conj : G →* MulAut G) ⟨?_, hG.2⟩⟩
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff, ← hG.1]
  intro g hg
  refine Subgroup.mem_center_iff.2 fun h => ?_
  have h1 : g * h * g⁻¹ = h := by simpa using DFunLike.congr_fun (MonoidHom.mem_ker.1 hg) h
  exact (mul_inv_eq_iff_eq_mul.1 h1).symm

/-- A complete group `G` has `|G|` automorphisms. -/
theorem IsCompleteGroup.mk_mulAut {G : Type u} [Group G] (hG : IsCompleteGroup G) : #(MulAut G) = #G :=
  hG.nonempty_mulEquiv.elim fun e => (mk_congr e.toEquiv).symm

/-- **Corollary 1.4** (`cor:zfc-existence`). Let `κ` be an uncountable cardinal. Then there is a complete
`κ`-existentially closed group of cardinality `(2 ^ κ)⁺⁺`, and of cardinality `(2 ^ κ)⁺` if `2 ^ κ` is
regular. If `κ` is regular, there is such a group of cardinality `(2 ^< κ)⁺⁺`, and of cardinality `(2 ^< κ)⁺`
if `2 ^< κ` is regular. In particular, if `κ ^< κ = κ`, there is a complete `κ`-existentially closed group of
cardinality `κ⁺`. Consequently, for every uncountable regular `κ`, Question 20.40 of the Kourovka Notebook (is
`|Aut G| = 2 ^ μ` for every `κ`-existentially closed group `G` of cardinality `μ > κ`?) has a negative answer
even within complete groups. -/
theorem cor_zfc_existence (κ : Cardinal.{u}) (hκ : ℵ₀ < κ) :
    ExistsCompleteKappaEC κ (succ (succ (2 ^ κ))) ∧
    ((2 ^ κ : Cardinal.{u}).IsRegular → ExistsCompleteKappaEC κ (succ (2 ^ κ))) ∧
    (κ.IsRegular → ExistsCompleteKappaEC κ (succ (succ (2 ^< κ)))) ∧
    (κ.IsRegular → (2 ^< κ : Cardinal.{u}).IsRegular → ExistsCompleteKappaEC κ (succ (2 ^< κ))) ∧
    (κ ^< κ = κ → ExistsCompleteKappaEC κ (succ κ)) ∧
    (κ.IsRegular → ∃ (μ : Cardinal.{u}) (G : Type u) (_ : Group G), κ < μ ∧ #G = μ ∧
      IsKappaExistentiallyClosed κ G ∧ IsCompleteGroup G ∧ #(MulAut G) ≠ 2 ^ μ) := by
  have h1 : κ ≤ 2 ^ κ := (cantor κ).le
  have h2 : κ ≤ 2 ^< κ := le_two_powerlt κ
  refine ⟨existsCompleteKappaEC_succ_succ hκ h1 (two_power_powerlt hκ.le),
    fun hreg => existsCompleteKappaEC_succ hκ h1 hreg (two_power_powerlt hκ.le),
    fun hreg => existsCompleteKappaEC_succ_succ hκ h2 (two_powerlt_powerlt hreg),
    fun hreg hreg' => existsCompleteKappaEC_succ hκ h2 hreg' (two_powerlt_powerlt hreg),
    fun h => existsCompleteKappaEC_succ hκ le_rfl (isRegular_of_powerlt_eq hκ.le h) h, fun _ => ?_⟩
  obtain ⟨G, _, hG, hG', hGc⟩ := existsCompleteKappaEC_succ_succ hκ h1 (two_power_powerlt hκ.le)
  refine ⟨_, G, inferInstance, ?_, hGc, hG', hG, ?_⟩
  · exact (cantor κ).trans ((lt_succ _).trans (lt_succ _))
  · rw [hG.mk_mulAut, ← hGc]
    exact (cantor _).ne

/-- **Corollary 1.5** (`cor:aleph-two`). There is a complete `ℵ₁`-existentially closed group of cardinality
`ℵ₂` if and only if `2 ^ ℵ₀ ≤ ℵ₂`. -/
theorem cor_aleph_two :
    ExistsCompleteKappaEC.{u} ℵ₁ (ℵ_ 2) ↔ (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) ≤ ℵ_ 2 := by
  have h := (thm_kappa_ec_complete.{u} ℵ₁ ℵ₁ aleph0_lt_aleph_one le_rfl isRegular_aleph_one).1
  rw [← aleph_two_eq] at h
  exact h.trans aleph_two_powerlt_aleph_one_iff

end ECGroups
