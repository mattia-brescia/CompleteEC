/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.Amalgam.FirstEdge

/-!
# Elementary properties of existentially closed groups

The systems of equations and inequations are handled through the homomorphisms `evalWord i b`. An equation
`u = v` is represented by the word `u * v⁻¹`. The main results are the following.

* `isKappaExistentiallyClosed_aleph0_iff`: for `κ = ℵ₀` the notion of `κ`-existentially closed group is the
  usual one;
* `IsKappaExistentiallyClosed.solvable_of_overgroup`: the overgroups may be taken in any universe;
* `IsKappaExistentiallyClosed.exists_conj`: isomorphisms between small subgroups are induced by conjugations;
* `IsKappaExistentiallyClosed.exists_embedding`: small groups embed in `κ`-existentially closed groups;
* `IsKappaExistentiallyClosed.le_card_of_maximal`: maximal abelian subgroups have at least `κ` elements.
-/

open Cardinal Function

universe u v w

namespace ECGroups

variable {G : Type u} [Group G] {κ κ' : Cardinal.{u}}

section Words

variable {H : Type v} [Group H] {X : Type w}

@[simp] theorem evalWord_inl (i : G →* H) (b : X → H) (g : G) :
    evalWord i b (Monoid.Coprod.inl g) = i g :=
  Monoid.Coprod.lift_apply_inl _ _ g

@[simp] theorem evalWord_inr (i : G →* H) (b : X → H) (w : FreeGroup X) :
    evalWord i b (Monoid.Coprod.inr w) = FreeGroup.lift b w :=
  Monoid.Coprod.lift_apply_inr _ _ w

theorem map_evalWord {V : Type*} [Group V] (f : H →* V) (i : G →* H) (b : X → H)
    (w : Monoid.Coprod G (FreeGroup X)) :
    f (evalWord i b w) = evalWord (f.comp i) (f ∘ b) w := by
  have h : f.comp (evalWord i b) = evalWord (f.comp i) (f ∘ b) := by
    ext <;> simp
  exact DFunLike.congr_fun h w

/-- The word given by the variable `x`. -/
private def wordVar (x : X) : Monoid.Coprod G (FreeGroup X) :=
  Monoid.Coprod.inr (FreeGroup.of x)

@[simp] private theorem evalWord_wordVar (i : G →* H) (b : X → H) (x : X) :
    evalWord i b (wordVar x) = b x := by
  simp [wordVar]

/-- Change of the coefficients along `f` and of the variables along `r`, in a word. -/
private theorem evalWord_map {G' : Type*} [Group G'] {X' : Type*} (i : G' →* H) (b : X' → H)
    (f : G →* G') (r : X → X') (w : Monoid.Coprod G (FreeGroup X)) :
    evalWord i b (Monoid.Coprod.map f (FreeGroup.map r) w) = evalWord (i.comp f) (b ∘ r) w := by
  have h : (evalWord i b).comp (Monoid.Coprod.map f (FreeGroup.map r)) =
      evalWord (i.comp f) (b ∘ r) := by
    ext <;> simp
  exact DFunLike.congr_fun h w

/-- The system obtained from `S` by changing the coefficients along `f` and the variables along `r`. -/
private def EqSystem.map {G' : Type*} [Group G'] {X' : Type*} (S : EqSystem G X) (f : G →* G')
    (r : X → X') : EqSystem G' X' where
  eqs := Monoid.Coprod.map f (FreeGroup.map r) '' S.eqs
  ineqs := Monoid.Coprod.map f (FreeGroup.map r) '' S.ineqs

private theorem EqSystem.isSolution_map {G' : Type*} [Group G'] {X' : Type*} (S : EqSystem G X)
    (f : G →* G') (r : X → X') (i : G' →* H) (b : X' → H) :
    (S.map f r).IsSolution i b ↔ S.IsSolution (i.comp f) (b ∘ r) := by
  simp [EqSystem.IsSolution, EqSystem.map, evalWord_map]

/-- Injective homomorphisms preserve and reflect the solutions of a system. -/
private theorem EqSystem.isSolution_comp {V : Type*} [Group V] (S : EqSystem G X) {f : H →* V}
    (hf : Injective f) (i : G →* H) (b : X → H) :
    S.IsSolution (f.comp i) (f ∘ b) ↔ S.IsSolution i b := by
  simp [EqSystem.IsSolution, ← map_evalWord, map_eq_one_iff f hf]

/-- A system which is solvable in an overgroup of `G`, in any universe, is solvable in an overgroup of `G`
which is a quotient of `G ∗ F(X)`. -/
private theorem EqSystem.SolvableIn.exists_quotient {S : EqSystem G X} {i : G →* H} (hi : Injective i)
    (hS : S.SolvableIn i) :
    ∃ (K : Type (max u w)) (_ : Group K) (j : G →* K), Injective j ∧ S.SolvableIn j := by
  obtain ⟨b, hb⟩ := hS
  let f := QuotientGroup.kerLift (evalWord i b)
  have hf : Injective f := QuotientGroup.kerLift_injective _
  let j : G →* _ ⧸ (evalWord i b).ker := (QuotientGroup.mk' _).comp Monoid.Coprod.inl
  let c : X → _ ⧸ (evalWord i b).ker := fun x => QuotientGroup.mk' _ (wordVar x)
  have hj : f.comp j = i := by ext g; simp [f, j]
  have hc : f ∘ c = b := by ext x; simp [f, c]
  refine ⟨_, inferInstance, j, ?_, c, ?_⟩
  · refine Injective.of_comp (f := f) ?_
    rw [← MonoidHom.coe_comp, hj]
    exact hi
  · rw [← S.isSolution_comp hf, hj, hc]
    exact hb

end Words

/-- A convenient form of the definition: a family of fewer than `κ` equations and a family of fewer than
`κ` inequations, in fewer than `κ` variables. -/
theorem IsKappaExistentiallyClosed.exists_solution (hG : IsKappaExistentiallyClosed κ G)
    {X I J : Type u} (hX : #X < κ) (hI : #I < κ) (hJ : #J < κ)
    (e : I → Monoid.Coprod G (FreeGroup X)) (n : J → Monoid.Coprod G (FreeGroup X))
    {H : Type u} [Group H] (i : G →* H) (hi : Injective i) (b : X → H)
    (he : ∀ k, evalWord i b (e k) = 1) (hn : ∀ k, evalWord i b (n k) ≠ 1) :
    ∃ a : X → G, (∀ k, evalWord (MonoidHom.id G) a (e k) = 1) ∧
      ∀ k, evalWord (MonoidHom.id G) a (n k) ≠ 1 := by
  obtain ⟨a, ha⟩ := hG X ⟨Set.range e, Set.range n⟩ hX (mk_range_le.trans_lt hI)
    (mk_range_le.trans_lt hJ) H i hi ⟨b, Set.forall_mem_range.2 he, Set.forall_mem_range.2 hn⟩
  exact ⟨a, fun k => ha.1 _ ⟨k, rfl⟩, fun k => ha.2 _ ⟨k, rfl⟩⟩

theorem IsKappaExistentiallyClosed.mono (hG : IsKappaExistentiallyClosed κ G) (h : κ' ≤ κ) :
    IsKappaExistentiallyClosed κ' G := fun X S hX he hn =>
  hG X S (hX.trans_le h) (he.trans_le h) (hn.trans_le h)

/-- For `κ = ℵ₀` the notion of `κ`-existentially closed group is the usual one. -/
theorem isKappaExistentiallyClosed_aleph0_iff :
    IsKappaExistentiallyClosed ℵ₀ G ↔ IsExistentiallyClosed G := by
  constructor
  · intro hG n S he hn H _ i hi ⟨b, hb⟩
    obtain ⟨a, ha⟩ := hG (ULift.{u} (Fin n)) (S.map (MonoidHom.id G) ULift.up)
      (mk_lt_aleph0 _) (he.image _).mk_lt_aleph0 (hn.image _).mk_lt_aleph0 H i hi
      ⟨b ∘ ULift.down, (S.isSolution_map _ _ _ _).2 hb⟩
    exact ⟨_, (S.isSolution_map _ _ _ _).1 ha⟩
  · intro hG X S hX he hn H _ i hi ⟨b, hb⟩
    have := mk_lt_aleph0_iff.1 hX
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X
    obtain ⟨a, ha⟩ := hG n (S.map (MonoidHom.id G) e) ((mk_set_lt_aleph0_iff.1 he).image _)
      ((mk_set_lt_aleph0_iff.1 hn).image _) H i hi
      ⟨b ∘ e.symm, (S.isSolution_map _ _ _ _).2 (by simpa [comp_assoc] using hb)⟩
    exact ⟨_, (S.isSolution_map _ _ _ _).1 ha⟩

theorem IsKappaExistentiallyClosed.isExistentiallyClosed (hκ : ℵ₀ ≤ κ)
    (hG : IsKappaExistentiallyClosed κ G) : IsExistentiallyClosed G :=
  isKappaExistentiallyClosed_aleph0_iff.1 (hG.mono hκ)

/-- Every existentially closed group has trivial center. -/
theorem IsExistentiallyClosed.center_eq_bot (hG : IsExistentiallyClosed G) :
    Subgroup.center G = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  by_contra hg1
  -- the inequation `g x ≠ x g` is solvable in `G ∗ ℤ`
  have hinl : Injective (Monoid.Coprod.inl : G →* Monoid.Coprod G (Multiplicative ℤ)) :=
    Monoid.Coprod.inl_injective
  obtain ⟨a, -, ha⟩ := (isKappaExistentiallyClosed_aleph0_iff.2 hG).exists_solution
    (X := PUnit.{u + 1}) (I := PEmpty.{u + 1}) (J := PUnit.{u + 1}) (mk_lt_aleph0 _) (mk_lt_aleph0 _)
    (mk_lt_aleph0 _) PEmpty.elim
    (fun _ => Monoid.Coprod.inl g * wordVar ⟨⟩ * (wordVar ⟨⟩ * Monoid.Coprod.inl g)⁻¹)
    _ hinl (fun _ => Monoid.Coprod.inr (Multiplicative.ofAdd 1)) (fun k => k.elim) (by
      intro _ h
      simp only [map_mul, map_inv, evalWord_inl, evalWord_wordVar, mul_inv_eq_one] at h
      exact hg1 (hinl ((freeOver_coprod.eq_one_of_commute ⟨g, rfl⟩ h).trans (map_one _).symm)))
  refine ha ⟨⟩ ?_
  simp only [map_mul, map_inv, evalWord_inl, evalWord_wordVar, mul_inv_eq_one, MonoidHom.id_apply]
  exact (Subgroup.mem_center_iff.1 hg _).symm

/-- The definition of `κ`-existentially closed group considers the overgroups of `G` in the universe of `G`.
The systems which are solvable in an overgroup of `G` belonging to any other universe are solvable in `G`
too. -/
theorem IsKappaExistentiallyClosed.solvable_of_overgroup
    (hG : IsKappaExistentiallyClosed κ G) {X : Type u} (S : EqSystem G X) (hX : #X < κ)
    (he : #S.eqs < κ) (hn : #S.ineqs < κ) {H : Type v} [Group H] (i : G →* H) (hi : Injective i)
    (hS : S.SolvableIn i) : S.SolvableIn (MonoidHom.id G) := by
  obtain ⟨K, _, j, hj, hK⟩ := hS.exists_quotient hi
  exact hG X S hX he hn K j hj hK

theorem IsExistentiallyClosed.solvable_of_overgroup (hG : IsExistentiallyClosed G) {n : ℕ}
    (S : EqSystem G (Fin n)) (he : S.eqs.Finite) (hn : S.ineqs.Finite) {H : Type v} [Group H]
    (i : G →* H) (hi : Injective i) (hS : S.SolvableIn i) : S.SolvableIn (MonoidHom.id G) := by
  obtain ⟨K, _, j, hj, hK⟩ := hS.exists_quotient hi
  exact hG n S he hn K j hj hK

/-- The notion is invariant under isomorphisms. -/
theorem IsKappaExistentiallyClosed.of_equiv {G' : Type u} [Group G'] (e : G ≃* G')
    (hG : IsKappaExistentiallyClosed κ G) : IsKappaExistentiallyClosed κ G' := by
  intro X S hX he hn H _ i hi ⟨b, hb⟩
  have h₁ : (i.comp e.toMonoidHom).comp e.symm.toMonoidHom = i := by ext; simp
  have h₂ : e.toMonoidHom.comp ((MonoidHom.id G).comp e.symm.toMonoidHom) = MonoidHom.id G' := by
    ext; simp
  obtain ⟨a, ha⟩ := hG X (S.map e.symm.toMonoidHom id) hX (mk_image_le.trans_lt he)
    (mk_image_le.trans_lt hn) H (i.comp e.toMonoidHom) (hi.comp e.injective)
    ⟨b, (S.isSolution_map _ _ _ _).2 (by rwa [h₁])⟩
  rw [S.isSolution_map, ← S.isSolution_comp (f := e.toMonoidHom) e.injective, h₂] at ha
  exact ⟨_, ha⟩

theorem IsCompleteGroup.of_equiv {G' : Type u} [Group G'] (e : G ≃* G') (hG : IsCompleteGroup G) :
    IsCompleteGroup G' := by
  constructor
  · rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    have h : e.symm x ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff] at hx ⊢
      intro y
      apply e.injective
      simpa using hx (e y)
    rw [hG.1, Subgroup.mem_bot] at h
    simpa using congrArg e h
  · intro f
    obtain ⟨g, hg⟩ := hG.2 ((e.trans f).trans e.symm)
    refine ⟨e g, MulEquiv.ext fun x => ?_⟩
    simpa using congrArg e (DFunLike.congr_fun hg (e.symm x))

/-- An isomorphism between subgroups generated by fewer than `κ` elements is induced by an inner
automorphism, in a `κ`-existentially closed group (HNN extensions). -/
theorem IsKappaExistentiallyClosed.exists_conj (hκ : ℵ₀ ≤ κ) (hG : IsKappaExistentiallyClosed κ G)
    {A B : Subgroup G} (hA : KGen κ A) (e : A ≃* B) :
    ∃ g : G, ∀ a : A, g⁻¹ * (a : G) * g = e a := by
  obtain ⟨Y, hY, rfl⟩ := hA
  -- the equations `x⁻¹ y x = e y`, for `y ∈ Y`, are solvable in the HNN extension associated with `e`
  obtain ⟨a, ha, -⟩ := hG.exists_solution (X := PUnit.{u + 1}) (I := Y) (J := PEmpty.{u + 1})
    ((mk_lt_aleph0 _).trans_le hκ) hY ((mk_lt_aleph0 _).trans_le hκ)
    (fun y => (wordVar ⟨⟩)⁻¹ * Monoid.Coprod.inl (y : G) * wordVar ⟨⟩ *
      (Monoid.Coprod.inl (e ⟨y, Subgroup.subset_closure y.2⟩ : G))⁻¹)
    PEmpty.elim (HNNExtension.of (φ := e)) (HNNExtension.of_injective e)
    (fun _ => HNNExtension.t⁻¹) (fun y => by simp [HNNExtension.equiv_eq_conj]) (fun k => k.elim)
  refine ⟨a ⟨⟩, fun x => ?_⟩
  have h : (MulAut.conj (a ⟨⟩)⁻¹).toMonoidHom.comp (Subgroup.closure Y).subtype =
      B.subtype.comp e.toMonoidHom := by
    refine MonoidHom.eq_of_eqOn_dense Subgroup.closure_closure_coe_preimage fun y hy => ?_
    simpa [mul_inv_eq_one] using ha ⟨y, hy⟩
  simpa using DFunLike.congr_fun h x

theorem IsExistentiallyClosed.exists_conj (hG : IsExistentiallyClosed G) {A B : Subgroup G} (hA : A.FG)
    (e : A ≃* B) : ∃ g : G, ∀ a : A, g⁻¹ * (a : G) * g = e a :=
  (isKappaExistentiallyClosed_aleph0_iff.2 hG).exists_conj le_rfl (kGen_aleph0_iff.2 hA) e

/-- A `κ`-existentially closed group contains a copy of every group with fewer than `κ` elements, if `κ` is
uncountable (or if the group is finite). -/
theorem IsKappaExistentiallyClosed.exists_embedding (hG : IsKappaExistentiallyClosed κ G)
    (hκ : ℵ₀ ≤ κ) (C : Type u) [Group C] (hC : #C < κ) : ∃ j : C →* G, Injective j := by
  -- the multiplication table of `C`, together with `x c ≠ 1` for `c ≠ 1`, is solvable in `G × C`
  obtain ⟨a, ha, ha'⟩ := hG.exists_solution (X := C) (I := C × C) (J := {c : C // c ≠ 1}) hC
    (by simpa using mul_lt_of_lt hκ hC hC) ((mk_subtype_le _).trans_lt hC)
    (fun p => wordVar p.1 * wordVar p.2 * (wordVar (p.1 * p.2))⁻¹) (fun c => wordVar c.1)
    (MonoidHom.inl G C) (fun x y h => congrArg Prod.fst h) (MonoidHom.inr G C) (by simp) (by simp)
  refine ⟨MonoidHom.mk' a fun c d => ?_, (injective_iff_map_eq_one _).2 fun c hc => ?_⟩
  · simpa [mul_inv_eq_one, eq_comm] using ha (c, d)
  · by_contra h
    exact ha' ⟨c, h⟩ (by simpa using hc)

theorem IsKappaExistentiallyClosed.containsAllFG (hκ : ℵ₀ < κ) (hG : IsKappaExistentiallyClosed κ G) :
    ContainsAllFG G := by
  intro F _ hF
  obtain ⟨S, _, f, hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.1 hF
  have : Countable F := hf.countable
  obtain ⟨j, hj⟩ := hG.exists_embedding hκ.le (ULift.{u} F) (mk_le_aleph0.trans_lt hκ)
  let e : F ≃* ULift.{u} F := MulEquiv.ulift.symm
  exact ⟨j.comp e.toMonoidHom, hj.comp e.injective⟩

/-- An existentially closed group is infinite. -/
theorem IsExistentiallyClosed.infinite (hG : IsExistentiallyClosed G) : Infinite G := by
  by_contra h
  have hfin : Finite G := not_infinite_iff_finite.1 h
  -- the inequations `x ≠ g`, for `g ∈ G`, are solvable in `G × ℤ`
  obtain ⟨a, -, ha⟩ := (isKappaExistentiallyClosed_aleph0_iff.2 hG).exists_solution
    (X := PUnit.{u + 1}) (I := PEmpty.{u + 1}) (J := G) (mk_lt_aleph0 _) (mk_lt_aleph0 _)
    (mk_lt_aleph0 _) PEmpty.elim (fun g => wordVar ⟨⟩ * (Monoid.Coprod.inl g)⁻¹)
    (MonoidHom.inl G (Multiplicative ℤ)) (fun x y h => congrArg Prod.fst h)
    (fun _ => (1, Multiplicative.ofAdd 1)) (fun k => k.elim) (by simp [Prod.ext_iff])
  exact ha (a ⟨⟩) (by simp)

/-- An abelian subgroup with fewer than `κ` elements is not a maximal abelian subgroup. -/
theorem IsKappaExistentiallyClosed.le_card_of_maximal (hκ : ℵ₀ ≤ κ) (hG : IsKappaExistentiallyClosed κ G)
    {A : Subgroup G} (hA : Maximal (fun A : Subgroup G => IsMulCommutative A) A) : κ ≤ #A := by
  by_contra! hlt
  -- the system `x g = g x`, `x ≠ g`, for `g ∈ A`, is solvable in `G × ℤ`
  obtain ⟨a, ha, ha'⟩ := hG.exists_solution (X := PUnit.{u + 1}) (I := A) (J := A)
    ((mk_lt_aleph0 _).trans_le hκ) hlt hlt
    (fun g => wordVar ⟨⟩ * Monoid.Coprod.inl (g : G) * (Monoid.Coprod.inl (g : G) * wordVar ⟨⟩)⁻¹)
    (fun g => wordVar ⟨⟩ * (Monoid.Coprod.inl (g : G))⁻¹)
    (MonoidHom.inl G (Multiplicative ℤ)) (fun x y h => congrArg Prod.fst h)
    (fun _ => (1, Multiplicative.ofAdd 1)) (by simp [Prod.ext_iff]) (by simp [Prod.ext_iff])
  have hx : ∀ g ∈ A, a ⟨⟩ * g = g * a ⟨⟩ := fun g hg => by
    simpa only [map_mul, map_inv, evalWord_inl, evalWord_wordVar, mul_inv_eq_one, MonoidHom.id_apply]
      using ha ⟨g, hg⟩
  have := hA.prop
  have hc : IsMulCommutative (Subgroup.closure (insert (a ⟨⟩) (A : Set G))) := by
    refine Subgroup.isMulCommutative_closure ?_
    rintro y (rfl | hy) z (rfl | hz) _
    · rfl
    · exact hx z hz
    · exact (hx y hy).symm
    · exact setLike_mul_comm hy hz
  have hle : A ≤ Subgroup.closure (insert (a ⟨⟩) (A : Set G)) := fun g hg =>
    Subgroup.subset_closure (Set.mem_insert_of_mem _ hg)
  exact ha' ⟨a ⟨⟩, hA.le_of_ge hc hle (Subgroup.subset_closure (Set.mem_insert _ _))⟩ (by simp)

end ECGroups
