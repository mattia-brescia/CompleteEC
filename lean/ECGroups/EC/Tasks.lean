/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.EC.Basic
import ECGroups.SetTheory.CardinalArith

/-!
# Systems of equations as extension problems

In order to construct a `κ`-existentially closed group as the union of a chain, it is enough to solve at most
`μ` extension problems over each member of the chain, if `μ ^< κ = μ`.

The groups `L` which occur in the extension problems are not enumerated directly, because there may be too
many of them. We enumerate instead the systems of fewer than `κ` equations and inequations over a subgroup
`N`, in a fixed set of `κ` variables, and we associate an extension problem with each of them.
-/

open Cardinal Function

universe u

namespace ECGroups

section Words

variable {G X : Type u} [Group G] {κ μ : Cardinal.{u}}

/-- The generators of `G ∗ F(X)`: the coefficients and the variables. -/
private def wordGen : G ⊕ X → Monoid.Coprod G (FreeGroup X) :=
  Sum.elim Monoid.Coprod.inl fun x => Monoid.Coprod.inr (FreeGroup.of x)

private theorem closure_range_wordGen :
    Subgroup.closure (Set.range (wordGen : G ⊕ X → Monoid.Coprod G (FreeGroup X))) = ⊤ := by
  have h : Set.range (fun x : X => (Monoid.Coprod.inr (FreeGroup.of x) : Monoid.Coprod G (FreeGroup X))) =
      Monoid.Coprod.inr '' Set.range FreeGroup.of := Set.range_comp _ _
  rw [wordGen, Set.Sum.elim_range, Subgroup.closure_union, h, ← MonoidHom.map_closure,
    FreeGroup.closure_range_of, ← MonoidHom.range_eq_map, ← MonoidHom.coe_range, Subgroup.closure_eq,
    Monoid.Coprod.range_inl_sup_range_inr]

/-- Only finitely many coefficients and variables occur in a word. -/
private theorem exists_finite_support (w : Monoid.Coprod G (FreeGroup X)) :
    ∃ s : Set (G ⊕ X), s.Finite ∧ w ∈ Subgroup.closure (wordGen '' s) := by
  have hw : w ∈ Subgroup.closure (Set.range (wordGen : G ⊕ X → Monoid.Coprod G (FreeGroup X))) := by
    rw [closure_range_wordGen]
    exact Subgroup.mem_top w
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    exact ⟨{y}, Set.finite_singleton y, Subgroup.subset_closure ⟨y, rfl, rfl⟩⟩
  | one => exact ⟨∅, Set.finite_empty, one_mem _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨s, hs, hxs⟩ := hx
    obtain ⟨t, ht, hyt⟩ := hy
    exact ⟨s ∪ t, hs.union ht, mul_mem
      (Subgroup.closure_mono (Set.image_mono Set.subset_union_left) hxs)
      (Subgroup.closure_mono (Set.image_mono Set.subset_union_right) hyt)⟩
  | inv x _ hx =>
    obtain ⟨s, hs, hxs⟩ := hx
    exact ⟨s, hs, inv_mem hxs⟩

/-- Fewer than `κ` coefficients and variables occur in a system of fewer than `κ` equations and
inequations. -/
private theorem exists_support (hκ : ℵ₀ ≤ κ) (S : EqSystem G X) (he : #S.eqs < κ) (hn : #S.ineqs < κ) :
    ∃ s : Set (G ⊕ X), #s < κ ∧ S.eqs ∪ S.ineqs ⊆ Subgroup.closure (wordGen '' s) := by
  choose s hs hws using exists_finite_support (G := G) (X := X)
  set A := S.eqs ∪ S.ineqs
  have hA : #A < κ := (mk_union_le _ _).trans_lt (add_lt_of_lt hκ he hn)
  refine ⟨⋃ w : A, s w, ?_, fun w hw => Subgroup.closure_mono
    (Set.image_mono (Set.subset_iUnion (fun w : A => s w) ⟨w, hw⟩)) (hws w)⟩
  rcases finite_or_infinite A with hfin | hinf
  · exact (Set.finite_iUnion fun w : A => hs w).mk_lt_aleph0.trans_le hκ
  · calc #(⋃ w : A, s w) ≤ #A * ⨆ w : A, #(s w) := mk_iUnion_le _
      _ ≤ #A * ℵ₀ := by
        gcongr
        exact ciSup_le' fun w => (hs w).mk_lt_aleph0.le
      _ = #A := mul_aleph0_eq (aleph0_le_mk _)
      _ < κ := hA

/-- The cardinality of `G ∗ F(X)`. -/
private theorem mk_words_le (hμ : ℵ₀ ≤ μ) (hG : #G ≤ μ) (hX : #X ≤ μ) :
    #(Monoid.Coprod G (FreeGroup X)) ≤ μ := by
  have h := mk_closure_le (Set.range (wordGen : G ⊕ X → Monoid.Coprod G (FreeGroup X)))
  rw [closure_range_wordGen, mk_congr Subgroup.topEquiv.toEquiv] at h
  refine h.trans (max_le hμ (mk_range_le.trans ?_))
  simpa using add_le_of_le hμ hG hX

/-- The number of systems of fewer than `κ` equations and inequations with coefficients in `G`, in the
variables `X`. -/
private theorem mk_systems_le (hκ : ℵ₀ ≤ κ) (hκμ : κ ≤ μ) (hμ : μ ^< κ = μ) (hG : #G ≤ μ) (hX : #X ≤ μ) :
    #({E : Set (Monoid.Coprod G (FreeGroup X)) // #E < κ} ×
      {I : Set (Monoid.Coprod G (FreeGroup X)) // #I < κ}) ≤ μ := by
  have h := mk_subsets_lt_le hκ hκμ hμ (mk_words_le (hκ.trans hκμ) hG hX)
  simpa using mul_le_of_le (hκ.trans hκμ) h h

end Words

section Subgroups

variable {U : Type u} [Group U] {κ : Cardinal.{u}}

/-- A word over `M` whose coefficients belong to `N ≤ M` comes from a word over `N`; at the same time, the
variables are renamed along `r`. -/
private theorem exists_lift_word {M N : Subgroup U} (hNM : N ≤ M) {X V : Type u} (r : X → V)
    {s : Set (M ⊕ X)} (hs : ∀ y : M, Sum.inl y ∈ s → (y : U) ∈ N) {w : Monoid.Coprod M (FreeGroup X)}
    (hw : w ∈ Subgroup.closure (wordGen '' s)) :
    ∃ w' : Monoid.Coprod N (FreeGroup V), ∀ (H : Type u) [Group H] (i : M →* H) (b : V → H),
      evalWord (i.comp (Subgroup.inclusion hNM)) b w' = evalWord i (b ∘ r) w := by
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨y | x, hx, rfl⟩ := hx
    · exact ⟨Monoid.Coprod.inl ⟨y, hs y hx⟩, fun H _ i b =>
        (evalWord_inl _ _ _).trans (evalWord_inl i (b ∘ r) y).symm⟩
    · exact ⟨Monoid.Coprod.inr (FreeGroup.of (r x)), fun H _ i b => by simp [wordGen]⟩
  | one => exact ⟨1, fun H _ i b => by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨x', hx'⟩ := hx
    obtain ⟨y', hy'⟩ := hy
    exact ⟨x' * y', fun H _ i b => by rw [map_mul, map_mul, hx', hy']⟩
  | inv x _ hx =>
    obtain ⟨x', hx'⟩ := hx
    exact ⟨x'⁻¹, fun H _ i b => by rw [map_inv, map_inv, hx']⟩

/-- A system over `M` whose coefficients belong to `N ≤ M` comes from a system over `N`; at the same time, the
variables are renamed along `r`. -/
private theorem exists_lift_system {M N : Subgroup U} (hNM : N ≤ M) {X V : Type u} (r : X → V)
    {s : Set (M ⊕ X)} (hs : ∀ y : M, Sum.inl y ∈ s → (y : U) ∈ N) (S : EqSystem M X)
    (hsS : S.eqs ∪ S.ineqs ⊆ Subgroup.closure (wordGen '' s)) :
    ∃ S' : EqSystem N V, #S'.eqs ≤ #S.eqs ∧ #S'.ineqs ≤ #S.ineqs ∧
      ∀ (H : Type u) [Group H] (i : M →* H) (b : V → H),
        S'.IsSolution (i.comp (Subgroup.inclusion hNM)) b ↔ S.IsSolution i (b ∘ r) := by
  choose! f hf using fun w (hw : w ∈ Subgroup.closure (wordGen '' s)) => exists_lift_word hNM r hs hw
  refine ⟨⟨f '' S.eqs, f '' S.ineqs⟩, mk_image_le, mk_image_le, fun H _ i b => ?_⟩
  simp only [EqSystem.IsSolution, Set.forall_mem_image]
  exact and_congr
    (forall₂_congr fun w hw => by rw [hf w (hsS (Or.inl hw))])
    (forall₂_congr fun w hw => by rw [hf w (hsS (Or.inr hw))])

/-- If the subgroup `K` is generated by fewer than `κ` elements, then so is the group `K`. -/
private theorem kGen_top_of_kGen {K : Subgroup U} (hK : KGen κ K) : KGen κ (⊤ : Subgroup K) := by
  obtain ⟨Y, hY, rfl⟩ := hK
  exact ⟨_, (mk_preimage_of_injective _ _ Subtype.val_injective).trans_lt hY,
    Subgroup.closure_closure_coe_preimage⟩

/-- The extension problem associated with a system `S` over `N`: if `S` is solvable in some overgroup of `N`,
then every solution of the extension problem in `M ≥ N` gives a solution of `S` in `M`. -/
private theorem exists_task (hκ : ℵ₀ ≤ κ) {N : Subgroup U} {V : Type u} (S : EqSystem N V)
    (he : #S.eqs < κ) (hn : #S.ineqs < κ) :
    ∃ T : ExtTask κ U, T.K ≤ N ∧ ∀ (M : Subgroup U) (hNM : N ≤ M), T.SolvedIn M →
      ∀ (H : Type u) [Group H] (i : N →* H), Injective i → S.SolvableIn i →
        S.SolvableIn (Subgroup.inclusion hNM) := by
  by_cases h : ∃ (H : Type u) (_ : Group H) (i : N →* H), Injective i ∧ S.SolvableIn i
  swap
  · -- the trivial extension problem
    have hbot : KGen κ (⊥ : Subgroup U) := kGen_bot (aleph0_pos.trans_le hκ).ne'
    exact ⟨⟨⊥, (⊥ : Subgroup U), MonoidHom.id _, injective_id, hbot, kGen_top_of_kGen hbot⟩, bot_le,
      fun M hNM _ H _ i hi hS => (h ⟨H, _, i, hi, hS⟩).elim⟩
  obtain ⟨H, _, i, hi, b, hb⟩ := h
  -- the words of `S` belong to the subgroup `D` generated by a small set `s` of coefficients and variables;
  -- `K` is generated by the coefficients in `s`, and `L` is the subgroup of `H` formed by the values of `D`
  obtain ⟨s, hs, hsS⟩ := exists_support hκ S he hn
  let D := Subgroup.closure (wordGen '' s)
  have hD : KGen κ D := ⟨_, mk_image_le.trans_lt hs, rfl⟩
  have hY : KGen κ (Subgroup.closure (Sum.inl ⁻¹' s : Set N)) :=
    ⟨_, (mk_preimage_of_injective _ _ Sum.inl_injective).trans_lt hs, rfl⟩
  let K := (Subgroup.closure (Sum.inl ⁻¹' s : Set N)).map N.subtype
  let L := D.map (evalWord i b)
  let e : D →* L := (evalWord i b).subgroupMap D
  have hKN : K ≤ N := Subgroup.map_subtype_le _
  have hKD : ∀ k : K, Monoid.Coprod.inl (Subgroup.inclusion hKN k) ∈ D := by
    rintro ⟨_, y, hy, rfl⟩
    have hle : Subgroup.closure (Sum.inl ⁻¹' s : Set N) ≤ D.comap Monoid.Coprod.inl :=
      (Subgroup.closure_le _).2 fun y hy => Subgroup.subset_closure ⟨Sum.inl y, hy, rfl⟩
    exact hle hy
  let i' : K →* L := e.comp ((Monoid.Coprod.inl.comp (Subgroup.inclusion hKN)).codRestrict D hKD)
  have hi' : ∀ k : K, (i' k : H) = i (Subgroup.inclusion hKN k) := fun k => evalWord_inl i b _
  refine ⟨⟨K, L, i', fun k l hkl => Subgroup.inclusion_injective hKN (hi ?_), hY.map _,
    kGen_top_of_kGen (hD.map _)⟩, hKN, ?_⟩
  · rw [← hi', ← hi', hkl]
  rintro M hNM ⟨j, hj, hjK, hjM⟩ - - - - -
  classical
  -- the solution `c` in `M` is the image under `j` of the solution `b` in `H`
  let c : V → M := fun v => if hv : Sum.inr v ∈ s then
    ⟨j (e ⟨wordGen (Sum.inr v), Subgroup.subset_closure ⟨_, hv, rfl⟩⟩), hjM ⟨_, rfl⟩⟩ else 1
  have key : (M.subtype.comp (evalWord (Subgroup.inclusion hNM) c)).comp D.subtype = j.comp e := by
    refine MonoidHom.eq_of_eqOn_dense Subgroup.closure_closure_coe_preimage ?_
    rintro ⟨_, _⟩ ⟨y | v, hx, rfl⟩
    · have h : ((evalWord (Subgroup.inclusion hNM) c (wordGen (Sum.inl y)) : M) : U) = y := by
        simp [wordGen]
      exact h.trans (hjK ⟨y, y, Subgroup.subset_closure hx, rfl⟩).symm
    · have h : evalWord (Subgroup.inclusion hNM) c (wordGen (Sum.inr v)) = c v := by simp [wordGen]
      exact congrArg Subtype.val (h.trans (dite_eq_left hx))
  have hc : ∀ w ∈ D, evalWord (Subgroup.inclusion hNM) c w = 1 ↔ evalWord i b w = 1 := by
    intro w hw
    have h : ((evalWord (Subgroup.inclusion hNM) c w : M) : U) = j (e ⟨w, hw⟩) :=
      DFunLike.congr_fun key (⟨w, hw⟩ : D)
    rw [← OneMemClass.coe_eq_one, h, map_eq_one_iff j hj, ← OneMemClass.coe_eq_one]
    rfl
  exact ⟨c, fun w hw => (hc w (hsS (Or.inl hw))).2 (hb.1 w hw),
    fun w hw => (hc w (hsS (Or.inr hw))).not.2 (hb.2 w hw)⟩

end Subgroups

/-- Let `μ ^< κ = μ`. To every subgroup `N` of `U` we can associate a family `(T N l)` of at most `μ`
extension problems over subgroups of `N`, in such a way that the following holds: if every subset `Y` of `M`
with fewer than `κ` elements is contained in a subgroup `N ≤ M` with `|N| ≤ μ` such that all the problems
`T N l` have a solution in `M`, then `M` is `κ`-existentially closed. -/
theorem exists_tasks {κ μ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hκμ : κ ≤ μ) (hμ : μ ^< κ = μ)
    (U : Type u) [Group U] :
    ∃ (Λ : Type u) (T : Subgroup U → Λ → ExtTask κ U), #Λ ≤ μ ∧ (∀ N l, (T N l).K ≤ N) ∧
      ∀ M : Subgroup U,
        (∀ Y : Set U, Y ⊆ M → #Y < κ →
          ∃ N ≤ M, #N ≤ μ ∧ Y ⊆ N ∧ ∀ l, (T N l).SolvedIn M) →
        IsKappaExistentiallyClosed κ M := by
  let V : Type u := κ.out
  have hV : #V = κ := mk_out κ
  let Sys (N : Subgroup U) : Type u := {E : Set (Monoid.Coprod N (FreeGroup V)) // #E < κ} ×
    {I : Set (Monoid.Coprod N (FreeGroup V)) // #I < κ}
  have hκ0 : 0 < κ := aleph0_pos.trans_le hκ
  have hSys : ∀ N, Nonempty (Sys N) := fun N => ⟨⟨∅, by simpa using hκ0⟩, ⟨∅, by simpa using hκ0⟩⟩
  -- an enumeration of the systems over every subgroup with at most `μ` elements
  have hf : ∀ N : Subgroup U, ∃ f : μ.out → Sys N, #N ≤ μ → Surjective f := by
    intro N
    by_cases hN : #N ≤ μ
    · obtain ⟨g⟩ : Nonempty (Sys N ↪ μ.out) :=
        (mk_systems_le hκ hκμ hμ hN (hV.trans_le hκμ)).trans_eq (mk_out μ).symm
      exact ⟨invFun g, fun _ => invFun_surjective g.injective⟩
    · exact ⟨fun _ => (hSys N).some, fun h => (hN h).elim⟩
  choose f hf using hf
  choose T hTN hT using fun (N : Subgroup U) (l : μ.out) =>
    exists_task hκ (N := N) (V := V) ⟨(f N l).1, (f N l).2⟩ (f N l).1.2 (f N l).2.2
  refine ⟨μ.out, T, (mk_out μ).le, hTN, ?_⟩
  intro M hM X S hX he hn H _ i hi ⟨b, hb⟩
  -- a subgroup `N` containing the coefficients of `S`
  obtain ⟨s, hs, hsS⟩ := exists_support hκ S he hn
  obtain ⟨N, hNM, hN, hsN, hTM⟩ := hM (Subtype.val '' (Sum.inl ⁻¹' s : Set M))
    (by rintro _ ⟨y, -, rfl⟩; exact y.2)
    (mk_image_le.trans_lt ((mk_preimage_of_injective _ _ Sum.inl_injective).trans_lt hs))
  -- `S` comes from a system `S'` over `N`, in the variables `V`
  obtain ⟨r⟩ : Nonempty (X ↪ V) := hX.le.trans_eq hV.symm
  obtain ⟨S', he', hn', hS'⟩ := exists_lift_system hNM r (fun y hy => hsN ⟨y, hy, rfl⟩) S hsS
  obtain ⟨l, hl⟩ := hf N hN (⟨S'.eqs, he'.trans_lt he⟩, ⟨S'.ineqs, hn'.trans_lt hn⟩)
  have h := hT N l M hNM (hTM l) H (i.comp (Subgroup.inclusion hNM))
    (hi.comp (Subgroup.inclusion_injective hNM))
  rw [hl] at h
  obtain ⟨c, hc⟩ := h ⟨extend r b 1, (hS' H i _).2 (by rwa [extend_comp r.injective])⟩
  exact ⟨c ∘ r, (hS' M (MonoidHom.id M) c).1 hc⟩

/-- A family of at most `2 ^ ℵ₀` finitely generated groups, containing up to isomorphism all of them. -/
theorem exists_fg_family :
    ∃ (Λ : Type u) (F : Λ → Type u) (_ : ∀ l, Group (F l)), #Λ ≤ 𝔠 ∧
      (∀ l, KGen ℵ₀ (⊤ : Subgroup (F l))) ∧
      ∀ (H : Type) [Group H] [Group.FG H], ∃ l, Nonempty (H ≃* F l) := by
  -- the quotients of the free groups of finite rank
  have hN : ∀ l : ULift.{u} (Σ n : ℕ, {N : Subgroup (FreeGroup (Fin n)) // N.Normal}),
      l.down.2.1.Normal := fun l => l.down.2.2
  refine ⟨ULift.{u} (Σ n : ℕ, {N : Subgroup (FreeGroup (Fin n)) // N.Normal}),
    fun l => ULift.{u} (FreeGroup (Fin l.down.1) ⧸ l.down.2.1), fun l => inferInstance, ?_, ?_, ?_⟩
  · have h : ∀ n : ℕ, #{N : Subgroup (FreeGroup (Fin n)) // N.Normal} ≤ 𝔠 := fun n =>
      calc #{N : Subgroup (FreeGroup (Fin n)) // N.Normal}
          ≤ #(Subgroup (FreeGroup (Fin n))) := mk_subtype_le _
        _ ≤ #(Set (FreeGroup (Fin n))) := mk_le_of_injective SetLike.coe_injective
        _ = 2 ^ #(FreeGroup (Fin n)) := mk_set
        _ ≤ 2 ^ ℵ₀ := power_le_power_left two_ne_zero mk_le_aleph0
        _ = 𝔠 := two_power_aleph0
    rw [mk_uLift, lift_le_continuum, mk_sigma]
    calc sum (fun n : ℕ => #{N : Subgroup (FreeGroup (Fin n)) // N.Normal})
        ≤ sum (fun _ : ℕ => 𝔠) := sum_le_sum _ _ h
      _ = 𝔠 := by simp
  · intro l
    rw [kGen_aleph0_iff, ← Group.fg_def]
    exact Group.fg_of_surjective (f := (MulEquiv.ulift.symm : (_ ⧸ l.down.2.1) ≃* _).toMonoidHom)
      (MulEquiv.surjective _)
  · intro H _ hH
    obtain ⟨S, _, f, hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.1 hH
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin S
    let g : FreeGroup (Fin n) →* H := f.comp (FreeGroup.freeGroupCongr e.symm).toMonoidHom
    have hg : Surjective g := hf.comp (FreeGroup.freeGroupCongr e.symm).surjective
    exact ⟨⟨n, g.ker, inferInstance⟩,
      ⟨(QuotientGroup.quotientKerEquivOfSurjective g hg).symm.trans MulEquiv.ulift.symm⟩⟩

end ECGroups
