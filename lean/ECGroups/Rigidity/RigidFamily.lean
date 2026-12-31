/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.Free.Tower
import ECGroups.Rigidity.GenericEscape
import ECGroups.SetTheory.Transfinite

/-!
# Lemma 4.6 of the paper: the five subgroups

Let `h : ι → H` be an enumeration of `H`, where `ι` is a well-ordered set. By transfinite recursion we
construct elements `x i`, `y i` of `H` such that the subgroups `⟨x i, y i : i ∈ ι⟩` and
`⟨h i * x i, y i : i ∈ ι⟩` are free on the given generators and contain no conjugate of the subgroups `B j`
(`exists_family`). The five subgroups are

* `D₁ = ⟨x i⟩`, `D₂ = ⟨y i⟩`, `D₃ = ⟨h i * x i⟩`, `D₄ = ⟨x i * y i⟩`, `D₅ = ⟨[x i, y j] : i < j⟩`.

Let `f` be an automorphism of `H` which preserves them. As `f` preserves `D₁`, `D₂` and `D₄`, it permutes the
pairs `(x i, y i)` (`exists_of_mul_mem`). As it preserves `D₅`, the permutation is increasing
(`exists_strictMono`), hence `f` fixes all the elements `x i` and `y i`. As it preserves `D₃`, it is the
identity (`eq_one_of_map_eq`). The commutators are those of Mathlib: `[a, b] = a * b * a⁻¹ * b⁻¹`.
-/

open Cardinal Function

open scoped commutatorElement

universe u v

namespace ECGroups

variable {U : Type u} [Group U] {H G : Subgroup U} {χ : Cardinal.{u}}

namespace RigidFamily

/-! ### Homomorphisms defined on a free group -/

private theorem map_lift {α V W : Type*} [Group V] [Group W] (φ : V →* W) (f : α → V) (a : FreeGroup α) :
    φ (FreeGroup.lift f a) = FreeGroup.lift (φ ∘ f) a :=
  FreeGroup.lift_unique (φ.comp (FreeGroup.lift f)) (by simp)

private theorem lift_map {α β V : Type*} [Group V] (f : α → β) (g : β → V) (a : FreeGroup α) :
    FreeGroup.lift g (FreeGroup.map f a) = FreeGroup.lift (g ∘ f) a :=
  FreeGroup.lift_unique ((FreeGroup.lift g).comp (FreeGroup.map f)) (by simp)

private theorem lift_const_one {α V : Type*} [Group V] (a : FreeGroup α) :
    FreeGroup.lift (fun _ => (1 : V)) a = 1 :=
  (FreeGroup.lift_unique (1 : FreeGroup α →* V) (by simp)).symm

private theorem mem_closure_range_iff {V : Type*} [Group V] {ι : Type*} {x : ι → V} {v : V} :
    v ∈ Subgroup.closure (Set.range x) ↔ ∃ a : FreeGroup ι, FreeGroup.lift x a = v := by
  rw [← FreeGroup.range_lift_eq_closure, MonoidHom.mem_range]

/-! ### Words in two copies of an alphabet -/

section Words

variable {ι : Type v}

/-- The word obtained from a word in the letters `i` by the substitution `i ↦ (inl i) (inr i)`. -/
private def expand : List (ι × Bool) → List ((ι ⊕ ι) × Bool)
  | [] => []
  | (i, true) :: L => (.inl i, true) :: (.inr i, true) :: expand L
  | (i, false) :: L => (.inr i, false) :: (.inl i, false) :: expand L

private theorem mk_expand (L : List (ι × Bool)) :
    FreeGroup.mk (expand L) =
      FreeGroup.lift (fun i => FreeGroup.of (Sum.inl i) * FreeGroup.of (Sum.inr i)) (.mk L) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [FreeGroup.lift_mk] at ih ⊢
    rw [List.map_cons, List.prod_cons, ← ih]
    obtain ⟨i, _ | _⟩ := a <;> simp [expand, FreeGroup.of, FreeGroup.invRev]

/-- The substitution `i ↦ (inl i) (inr i)` transforms reduced words into reduced words. -/
private theorem isReduced_expand : ∀ {L : List (ι × Bool)}, FreeGroup.IsReduced L →
    FreeGroup.IsReduced (expand L)
  | [], _ => by simp [expand]
  | [(i, true)], _ => by simp [expand]
  | [(i, false)], _ => by simp [expand]
  | (i, b) :: (j, c) :: L, h => by
    have h' := FreeGroup.isReduced_cons_cons.1 h
    have ih := isReduced_expand h'.2
    cases b <;> cases c <;> simp_all [expand]

/-- If `L` is a reduced word, then the copy of `L` in the letters `inl i`, followed by the copy of `L` in the
letters `inr i`, is a reduced word. -/
private theorem isReduced_map_append {L : List (ι × Bool)} (hL : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (L.map (fun a => ((Sum.inl a.1 : ι ⊕ ι), a.2)) ++
      L.map fun a => ((Sum.inr a.1 : ι ⊕ ι), a.2)) := by
  unfold FreeGroup.IsReduced at hL ⊢
  rw [List.isChain_append, List.isChain_map, List.isChain_map]
  refine ⟨by simpa using hL, by simpa using hL, ?_⟩
  simp only [List.getLast?_map, List.head?_map, Option.mem_def, Option.map_eq_some_iff]
  rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ h
  simp at h

/-- In the free group with generators `x i`, `y i`, if the product of an element `a ≠ 1` of `⟨x i⟩` and of an
element `b` of `⟨y i⟩` belongs to `⟨x i * y i⟩`, then `a = x i` and `b = y i` for some `i`. -/
private theorem exists_of_mul_mem {a b w : FreeGroup ι} (ha : a ≠ 1)
    (h : FreeGroup.map Sum.inl a * FreeGroup.map Sum.inr b =
      FreeGroup.lift (fun i => FreeGroup.of (Sum.inl i) * FreeGroup.of (Sum.inr i)) w) :
    ∃ i, a = .of i ∧ b = .of i := by
  classical
  -- apply the retractions which kill the generators `y i`, respectively `x i`
  have haw : a = w := by
    simpa [lift_map, map_lift, Function.comp_def, FreeGroup.lift_of_apply, lift_const_one] using
      congrArg (FreeGroup.lift (Sum.elim FreeGroup.of fun _ => 1)) h
  have hbw : b = w := by
    simpa [lift_map, map_lift, Function.comp_def, FreeGroup.lift_of_apply, lift_const_one] using
      congrArg (FreeGroup.lift (Sum.elim (fun _ => 1) FreeGroup.of)) h
  subst haw hbw
  -- compare the reduced words
  have hred := FreeGroup.isReduced_toWord (x := b)
  rw [← FreeGroup.mk_toWord (x := b), ← mk_expand, FreeGroup.map.mk, FreeGroup.map.mk,
    FreeGroup.mul_mk] at h
  have hw := FreeGroup.reduce.sound h
  rw [(isReduced_map_append hred).reduce_eq, (isReduced_expand hred).reduce_eq] at hw
  rcases hL : b.toWord with _ | ⟨⟨i, _ | _⟩, _ | ⟨⟨j, c⟩, L⟩⟩
  · exact absurd (FreeGroup.toWord_eq_nil_iff.1 hL) ha
  · simp [hL, expand] at hw
  · simp [hL, expand] at hw
  · have : b = .of i := FreeGroup.toWord_injective (by simpa using hL)
    exact ⟨i, this, this⟩
  · simp [hL, expand] at hw

/-- The subgroup generated by the commutators `[x i, y j]` with `i < j`. -/
private def commSubgroup {V : Type*} [Group V] [LT ι] (x y : ι → V) : Subgroup V :=
  Subgroup.closure {c | ∃ i j, i < j ∧ ⁅x i, y j⁆ = c}

private theorem map_commSubgroup {V W : Type*} [Group V] [Group W] [LT ι] (x y : ι → V) (φ : V →* W) :
    (commSubgroup x y).map φ = commSubgroup (φ ∘ x) (φ ∘ y) := by
  rw [commSubgroup, commSubgroup, MonoidHom.map_closure]
  congr 1
  ext c
  constructor
  · rintro ⟨_, ⟨i, j, h, rfl⟩, rfl⟩
    exact ⟨i, j, h, (map_commutatorElement φ _ _).symm⟩
  · rintro ⟨i, j, h, rfl⟩
    exact ⟨_, ⟨i, j, h, rfl⟩, map_commutatorElement φ _ _⟩

/-- In the free group with generators `x i`, `y i`, the commutators `[x i, y j]` with `j ≤ i` do not belong to
the subgroup generated by the commutators `[x i, y j]` with `i < j`. -/
private theorem lt_of_commutator_mem [LinearOrder ι] {i j : ι}
    (h : ⁅(FreeGroup.of (Sum.inl i) : FreeGroup (ι ⊕ ι)), FreeGroup.of (Sum.inr j)⁆ ∈
      commSubgroup (fun i => (FreeGroup.of (Sum.inl i) : FreeGroup (ι ⊕ ι)))
        fun j => FreeGroup.of (Sum.inr j)) : i < j := by
  by_contra hij
  -- a homomorphism to a non-abelian group which is trivial on the generators other than `x i`, `y j`
  let φ : FreeGroup (ι ⊕ ι) →* Equiv.Perm (Fin 3) := FreeGroup.lift
    (Sum.elim (update (fun _ => 1) i (Equiv.swap 0 1)) (update (fun _ => 1) j (Equiv.swap 1 2)))
  have hker : commSubgroup (fun i => (FreeGroup.of (Sum.inl i) : FreeGroup (ι ⊕ ι)))
      (fun j => FreeGroup.of (Sum.inr j)) ≤ φ.ker := by
    rw [commSubgroup, Subgroup.closure_le]
    rintro _ ⟨k, l, hkl, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement]
    rcases eq_or_ne k i with rfl | hk
    · have hl : l ≠ j := by rintro rfl; exact hij hkl
      simp [φ, hl]
    · simp [φ, hk]
  have h1 := hker h
  rw [MonoidHom.mem_ker, map_commutatorElement] at h1
  simp only [φ, FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr, update_self] at h1
  exact absurd h1 (by decide)

end Words

/-! ### Automorphisms which preserve the five subgroups -/

section Rigidity

variable {V : Type*} [Group V] {ι : Type v} {x y : ι → V}

private theorem lift_sumElim_map_inl (x y : ι → V) (a : FreeGroup ι) :
    FreeGroup.lift (Sum.elim x y) (FreeGroup.map Sum.inl a) = FreeGroup.lift x a := by
  rw [lift_map, Sum.elim_comp_inl]

private theorem lift_sumElim_map_inr (x y : ι → V) (a : FreeGroup ι) :
    FreeGroup.lift (Sum.elim x y) (FreeGroup.map Sum.inr a) = FreeGroup.lift y a := by
  rw [lift_map, Sum.elim_comp_inr]

/-- Let `x i`, `y i` be free generators of a subgroup of `V`. An injective endomorphism of `V` which maps
each of the subgroups `⟨x i⟩`, `⟨y i⟩`, `⟨x i * y i⟩` and `⟨[x i, y j] : i < j⟩` to itself is given on the
generators by a strictly increasing map of the set of indices. -/
private theorem exists_strictMono [LinearOrder ι]
    (hP : Injective (FreeGroup.lift (Sum.elim x y))) {f : V →* V} (hf : Injective f)
    (h₁ : ∀ i, f (x i) ∈ Subgroup.closure (Set.range x))
    (h₂ : ∀ i, f (y i) ∈ Subgroup.closure (Set.range y))
    (h₄ : ∀ i, f (x i * y i) ∈ Subgroup.closure (Set.range fun i => x i * y i))
    (h₅ : ∀ i j, i < j → f ⁅x i, y j⁆ ∈ commSubgroup x y) :
    ∃ π : ι → ι, StrictMono π ∧ ∀ i, f (x i) = x (π i) ∧ f (y i) = y (π i) := by
  have hπ : ∀ i, ∃ j, f (x i) = x j ∧ f (y i) = y j := by
    intro i
    obtain ⟨a, ha⟩ := mem_closure_range_iff.1 (h₁ i)
    obtain ⟨b, hb⟩ := mem_closure_range_iff.1 (h₂ i)
    obtain ⟨w, hw⟩ := mem_closure_range_iff.1 (h₄ i)
    have ha1 : a ≠ 1 := by
      rintro rfl
      have h1 : x i = 1 := hf (by rw [← ha, map_one, map_one])
      have h2 : FreeGroup.of (Sum.inl i : ι ⊕ ι) = 1 := hP (by simpa using h1)
      exact FreeGroup.of_ne_one _ h2
    obtain ⟨j, rfl, rfl⟩ := exists_of_mul_mem (a := a) (b := b) (w := w) ha1 (hP (by
      rw [map_mul, lift_sumElim_map_inl, lift_sumElim_map_inr, ha, hb, map_lift]
      simpa [Function.comp_def] using hw.symm))
    exact ⟨j, by simpa using ha.symm, by simpa using hb.symm⟩
  choose π hπx hπy using hπ
  refine ⟨π, fun i j hij => ?_, fun i => ⟨hπx i, hπy i⟩⟩
  have h := h₅ i j hij
  rw [map_commutatorElement, hπx, hπy] at h
  refine lt_of_commutator_mem ?_
  rw [← Subgroup.mem_map_iff_mem hP, map_commSubgroup, map_commutatorElement]
  simpa [Function.comp_def] using h

/-- If `u i`, `y i` are free generators of a subgroup of `V`, then the subgroup `⟨u i⟩` intersects trivially
its conjugates by the elements `y i`. -/
private theorem eq_one_of_conj_mem [Nontrivial ι] {u : ι → V}
    (hQ : Injective (FreeGroup.lift (Sum.elim u y))) (i₀ : ι) {d : V}
    (hd : d ∈ Subgroup.closure (Set.range u))
    (hd' : y i₀ * d * (y i₀)⁻¹ ∈ Subgroup.closure (Set.range u)) : d = 1 := by
  obtain ⟨a, rfl⟩ := mem_closure_range_iff.1 hd
  obtain ⟨b, hb⟩ := mem_closure_range_iff.1 hd'
  have h : FreeGroup.of (Sum.inr i₀) * FreeGroup.map Sum.inl a * (FreeGroup.of (Sum.inr i₀))⁻¹ =
      FreeGroup.map (Sum.inl : ι → ι ⊕ ι) b := hQ (by
    rw [map_mul, map_mul, map_inv, lift_sumElim_map_inl, lift_sumElim_map_inl, hb]
    simp)
  -- there is a homomorphism which fixes all the generators `u i` and has an arbitrary value `v` at `y i₀`
  have hv : ∀ v : FreeGroup ι, v * a * v⁻¹ = b := by
    intro v
    simpa [lift_map, Function.comp_def, FreeGroup.lift_of_apply] using
      congrArg (FreeGroup.lift (Sum.elim FreeGroup.of fun _ => v)) h
  have hab : a = b := by simpa using hv 1
  have ha : a ∈ Subgroup.center (FreeGroup ι) := by
    rw [Subgroup.mem_center_iff]
    intro v
    have := hv v
    rwa [← hab, mul_inv_eq_iff_eq_mul] at this
  rw [FreeGroup.center_eq_bot_of_nontrivial, Subgroup.mem_bot] at ha
  rw [ha, map_one]

/-- Let `x i`, `y i` be free generators of a subgroup of `V`, and let also `h i * x i`, `y i` be free
generators of a subgroup of `V`, where every element of `V` is equal to some `h i`. If an automorphism of `V`
preserves the five subgroups `⟨x i⟩`, `⟨y i⟩`, `⟨h i * x i⟩`, `⟨x i * y i⟩` and `⟨[x i, y j] : i < j⟩`, then
it is the identity. -/
private theorem eq_one_of_map_eq [LinearOrder ι] [WellFoundedLT ι] [Nontrivial ι] {h : ι → V}
    (hh : Surjective h) (hP : Injective (FreeGroup.lift (Sum.elim x y)))
    (hQ : Injective (FreeGroup.lift (Sum.elim (fun i => h i * x i) y))) {f : MulAut V}
    (h₁ : (Subgroup.closure (Set.range x)).map f.toMonoidHom = Subgroup.closure (Set.range x))
    (h₂ : (Subgroup.closure (Set.range y)).map f.toMonoidHom = Subgroup.closure (Set.range y))
    (h₃ : (Subgroup.closure (Set.range fun i => h i * x i)).map f.toMonoidHom =
      Subgroup.closure (Set.range fun i => h i * x i))
    (h₄ : (Subgroup.closure (Set.range fun i => x i * y i)).map f.toMonoidHom =
      Subgroup.closure (Set.range fun i => x i * y i))
    (h₅ : (commSubgroup x y).map f.toMonoidHom = commSubgroup x y) : f = 1 := by
  have hmem : ∀ {D : Subgroup V}, D.map f.toMonoidHom = D → ∀ {d}, d ∈ D → f d ∈ D := fun hD d hd =>
    hD.le (Subgroup.mem_map_of_mem f.toMonoidHom hd)
  have hmem' : ∀ {D : Subgroup V}, D.map f.toMonoidHom = D → ∀ {d}, d ∈ D → f.symm d ∈ D := by
    intro D hD d hd
    obtain ⟨e, he, rfl⟩ := hD.ge hd
    simpa using he
  have hx : ∀ i, x i ∈ Subgroup.closure (Set.range x) := fun i => Subgroup.subset_closure ⟨i, rfl⟩
  have hy : ∀ i, y i ∈ Subgroup.closure (Set.range y) := fun i => Subgroup.subset_closure ⟨i, rfl⟩
  have hu : ∀ i, h i * x i ∈ Subgroup.closure (Set.range fun i => h i * x i) :=
    fun i => Subgroup.subset_closure ⟨i, rfl⟩
  have hxy : ∀ i, x i * y i ∈ Subgroup.closure (Set.range fun i => x i * y i) :=
    fun i => Subgroup.subset_closure ⟨i, rfl⟩
  have hc : ∀ i j, i < j → ⁅x i, y j⁆ ∈ commSubgroup x y :=
    fun i j hij => Subgroup.subset_closure ⟨i, j, hij, rfl⟩
  obtain ⟨π, hπ, hfπ⟩ := exists_strictMono hP (f := f.toMonoidHom) f.injective
    (fun i => hmem h₁ (hx i)) (fun i => hmem h₂ (hy i)) (fun i => hmem h₄ (hxy i))
    fun i j hij => hmem h₅ (hc i j hij)
  obtain ⟨ρ, hρ, hfρ⟩ := exists_strictMono hP (f := f.symm.toMonoidHom) f.symm.injective
    (fun i => hmem' h₁ (hx i)) (fun i => hmem' h₂ (hy i)) (fun i => hmem' h₄ (hxy i))
    fun i j hij => hmem' h₅ (hc i j hij)
  have hxinj : Injective x := by
    have := hP.comp (FreeGroup.of_injective.comp Sum.inl_injective)
    simpa [Function.comp_def] using this
  -- `π` is a strictly increasing permutation of a well-ordered set
  have hπ1 : ∀ i, π i = i := by
    intro i
    have h1 : ρ (π i) = i := by
      apply hxinj
      rw [← (hfρ (π i)).1, ← (hfπ i).1]
      simp
    refine le_antisymm ?_ hπ.le_apply
    calc π i ≤ ρ (π i) := hρ.le_apply
      _ = i := h1
  have hfx : ∀ i, f (x i) = x i := fun i => by
    have := (hfπ i).1
    rwa [hπ1] at this
  have hfy : ∀ i, f (y i) = y i := fun i => by
    have := (hfπ i).2
    rwa [hπ1] at this
  have hk : ∀ k, f k * k⁻¹ ∈ Subgroup.closure (Set.range fun i => h i * x i) := by
    intro k
    obtain ⟨i, rfl⟩ := hh k
    have := mul_mem (hmem h₃ (hu i)) (inv_mem (hu i))
    simpa [hfx, mul_assoc] using this
  obtain ⟨i₀⟩ : Nonempty ι := inferInstance
  ext k
  refine mul_inv_eq_one.1 (eq_one_of_conj_mem hQ i₀ (hk k) ?_)
  have := hk (y i₀ * k)
  simpa [hfy, mul_assoc] using this

end Rigidity

/-! ### Towers of pairs of free elements -/

section Tower

variable {ι : Type v} [LinearOrder ι] {K : ι → Subgroup U} {x y : ι → U}

/-- Suppose that two elements `x i` and `y i` are chosen at each stage `i`, the first one free over a subgroup
`K i` which contains all the elements chosen before, the second one free over `⟨K i, x i⟩`. This is a tower in
the sense of `IsFreeTower`, with respect to the lexicographic order on the pairs (stage, element). -/
private theorem isFreeTower_pairs (hK : Monotone K) (hxK : ∀ i j, i < j → x i ∈ K j)
    (hyK : ∀ i j, i < j → y i ∈ K j) (hx : ∀ i, FreeOver (K i) (x i))
    (hy : ∀ i, FreeOver (K i ⊔ Subgroup.zpowers (x i)) (y i)) :
    IsFreeTower (ι := ι ×ₗ Bool)
      (fun p => bif (ofLex p).2 then K (ofLex p).1 ⊔ Subgroup.zpowers (x (ofLex p).1) else K (ofLex p).1)
      (fun p => bif (ofLex p).2 then y (ofLex p).1 else x (ofLex p).1) where
  mono := by
    rintro ⟨i, b⟩ ⟨j, c⟩ hpq
    have h1 : K j ≤ bif c then K j ⊔ Subgroup.zpowers (x j) else K j := by
      cases c
      exacts [le_rfl, le_sup_left]
    rcases Prod.Lex.le_iff.1 hpq with h | ⟨h, hb⟩
    · refine le_trans ?_ h1
      cases b
      exacts [hK (le_of_lt h), sup_le (hK (le_of_lt h)) (Subgroup.zpowers_le.2 (hxK i j h))]
    · obtain rfl : i = j := h
      cases b
      · exact h1
      · obtain rfl : c = true := top_le_iff.1 hb
        exact le_rfl
  mem := by
    rintro ⟨i, b⟩ ⟨j, c⟩ hpq
    rcases Prod.Lex.lt_iff.1 hpq with h | ⟨h, hb⟩
    · have h1 : K j ≤ bif c then K j ⊔ Subgroup.zpowers (x j) else K j := by
        cases c
        exacts [le_rfl, le_sup_left]
      refine h1 ?_
      cases b
      exacts [hxK i j h, hyK i j h]
    · obtain rfl : i = j := h
      obtain ⟨rfl, rfl⟩ := Bool.lt_iff.1 hb
      exact Subgroup.mem_sup_right (Subgroup.mem_zpowers (x i))
  free := by
    rintro ⟨i, _ | _⟩
    exacts [hx i, hy i]

/-- In the situation of `isFreeTower_pairs`, the elements `x i` and `y i` are free generators. -/
private theorem injective_lift_pairs (hK : Monotone K) (hxK : ∀ i j, i < j → x i ∈ K j)
    (hyK : ∀ i j, i < j → y i ∈ K j) (hx : ∀ i, FreeOver (K i) (x i))
    (hy : ∀ i, FreeOver (K i ⊔ Subgroup.zpowers (x i)) (y i)) :
    Injective (FreeGroup.lift (Sum.elim x y)) := by
  have hinj : Injective
      (Sum.elim (fun i => toLex (i, false)) fun i => toLex (i, true) : ι ⊕ ι → ι ×ₗ Bool) := by
    rintro (i | i) (j | j) h <;> simp_all
  have := (isFreeTower_pairs hK hxK hyK hx hy).injective_lift.comp (FreeGroup.map_injective hinj)
  convert this using 1
  ext a
  rw [Function.comp_apply, lift_map]
  congr 2
  ext (i | i) <;> rfl

/-- In the situation of `isFreeTower_pairs`, if an element of the subgroup generated by all the `x j`, `y j`
belongs to `K i`, then it belongs to the subgroup generated by the `x j`, `y j` with `j < i`. -/
private theorem mem_closure_pairs (hK : Monotone K) (hxK : ∀ i j, i < j → x i ∈ K j)
    (hyK : ∀ i j, i < j → y i ∈ K j) (hx : ∀ i, FreeOver (K i) (x i))
    (hy : ∀ i, FreeOver (K i ⊔ Subgroup.zpowers (x i)) (y i)) {i : ι} {a : U}
    (ha : a ∈ Subgroup.closure (Set.range (Sum.elim x y))) (haK : a ∈ K i) :
    a ∈ Subgroup.closure (x '' Set.Iio i ∪ y '' Set.Iio i) := by
  have hT := isFreeTower_pairs hK hxK hyK hx hy
  have h := (hT.closure_inf (toLex (i, false))).le ⟨?_, haK⟩
  · refine Subgroup.closure_mono ?_ h
    rintro _ ⟨⟨j, b⟩, hj, rfl⟩
    have hj' : j < i := by
      rcases Prod.Lex.lt_iff.1 hj with h | ⟨-, hb⟩
      · exact h
      · exact absurd hb (by simp)
    cases b
    exacts [Or.inl ⟨j, hj', rfl⟩, Or.inr ⟨j, hj', rfl⟩]
  · refine Subgroup.closure_mono ?_ ha
    rintro _ ⟨j | j, rfl⟩
    exacts [⟨toLex (j, false), rfl⟩, ⟨toLex (j, true), rfl⟩]

end Tower

/-! ### The transfinite construction -/

section Construction

/-- If the subgroup `B` has more elements than the set `S`, then no conjugate of `B` is contained in `S`. -/
private theorem exists_conj_notMem {B : Subgroup U} (hB : #B = χ) {S : Set U} (hS : #S < χ) (g : U) :
    ∃ b ∈ B, g⁻¹ * b * g ∉ S := by
  by_contra! hcon
  refine absurd hS (not_lt.2 ?_)
  rw [← hB]
  exact mk_le_of_injective (f := fun b : B => (⟨g⁻¹ * b * g, hcon b b.2⟩ : S)) fun a b hab => by
    simpa using hab

/-- If `H` has the `χ`-free extension property, then there are free elements over every subgroup of `H` with
fewer than `χ` elements. -/
private theorem exists_freeOver (hχ : ℵ₀ < χ) (hH : FreeExtensionProperty χ H) {K : Subgroup U} (hK : K ≤ H)
    (hKc : #K < χ) : ∃ c : H, FreeOver K (c : U) := by
  have h : #{c : U | c ∈ H ∧ FreeOver K c} ≠ 0 := by
    rw [hH.mk_freeOver hK hKc]
    exact (aleph0_pos.trans hχ).ne'
  obtain ⟨c, hc, hcK⟩ := mk_ne_zero_iff.1 h
  exact ⟨⟨c, hc⟩, hcK⟩

private theorem mk_union_range_lt (hχ : ℵ₀ < χ) {A T : Type u} (hT : #T < χ) {S : Set A} (hS : #S < χ)
    (f : T → A) : #(S ∪ Set.range f : Set A) < χ :=
  (mk_union_le _ _).trans_lt (add_lt_of_lt hχ.le hS (mk_range_le.trans_lt hT))

private theorem mk_sup_zpowers_lt (hχ : ℵ₀ < χ) {K : Subgroup U} (hK : #K < χ) (z : U) :
    #(K ⊔ Subgroup.zpowers z : Subgroup U) < χ :=
  (mk_sup_zpowers_le K z).trans_lt (max_lt hχ hK)

variable {ι : Type u} [LinearOrder ι] {J : Type u}

/-- The subgroup generated by the components of the triples `r j`, for `j < i`, and by the elements `h j`, for
`j ≤ i`. -/
private def stage (h : ι → H) (i : ι) (r : Set.Iio i → H × H × H) : Subgroup U :=
  Subgroup.closure (Set.range (fun j => ((r j).1 : U)) ∪ Set.range (fun j => ((r j).2.1 : U)) ∪
    Set.range (fun j => ((r j).2.2 : U)) ∪ Set.range fun j : Set.Iic i => (h j : U))

/-- The requirements on the triple `a = (x, y, w)` chosen at the stage `i`, where `r` is the sequence of the
triples `(x k, y k, w k)` chosen at the stages `k < i`. The element `x` is free over the subgroup generated by
`stage h i r` and `w`; the element `y` is free over the subgroup generated by `stage h i r`, `w` and `x`. If
the pair `(j, g)` is assigned to the stage `i`, that is if `e (j, g) = i`, then there is `b ∈ B j` such that
`b ^ g` belongs neither to `⟨x k, y k : k < i⟩` nor to `⟨h k * x k, y k : k < i⟩`, and `w = b ^ g` if
`b ^ g ∈ H`. -/
private structure Step (h : ι → H) (B : J → Subgroup U) (e : J × G → ι) (i : ι) (r : Set.Iio i → H × H × H)
    (a : H × H × H) : Prop where
  free_x : FreeOver (stage h i r ⊔ Subgroup.zpowers (a.2.2 : U)) a.1
  free_y : FreeOver (stage h i r ⊔ Subgroup.zpowers (a.2.2 : U) ⊔ Subgroup.zpowers (a.1 : U)) a.2.1
  avoid : ∀ p : J × G, e p = i → ∃ b ∈ B p.1,
    (p.2 : U)⁻¹ * b * p.2 ∉ Subgroup.closure
      (Set.range (fun j => ((r j).1 : U)) ∪ Set.range fun j => ((r j).2.1 : U)) ∧
    (p.2 : U)⁻¹ * b * p.2 ∉ Subgroup.closure
      (Set.range (fun j : Set.Iio i => (h j * (r j).1 : U)) ∪ Set.range fun j => ((r j).2.1 : U)) ∧
    ((p.2 : U)⁻¹ * b * p.2 ∈ H → (a.2.2 : U) = (p.2 : U)⁻¹ * b * p.2)

private theorem exists_step (hχ : ℵ₀ < χ) (hH : FreeExtensionProperty χ H) (hι : ∀ i : ι, #(Set.Iic i) < χ)
    (h : ι → H) {B : J → Subgroup U} (hB : ∀ j, #(B j) = χ) {e : J × G → ι} (he : Injective e) (i : ι)
    (r : Set.Iio i → H × H × H) : ∃ a, Step h B e i r a := by
  have hi : #(Set.Iio i) < χ := (mk_le_mk_of_subset Set.Iio_subset_Iic_self).trans_lt (hι i)
  have h2 : ∀ f g : Set.Iio i → U, #(Set.range f ∪ Set.range g : Set U) < χ := fun f g =>
    mk_union_range_lt hχ hi (mk_range_le.trans_lt hi) g
  -- the choice of `w`
  obtain ⟨w, hw⟩ : ∃ w : H, ∀ p : J × G, e p = i → ∃ b ∈ B p.1,
      (p.2 : U)⁻¹ * b * p.2 ∉ Subgroup.closure
        (Set.range (fun j => ((r j).1 : U)) ∪ Set.range fun j => ((r j).2.1 : U)) ∧
      (p.2 : U)⁻¹ * b * p.2 ∉ Subgroup.closure
        (Set.range (fun j : Set.Iio i => (h j * (r j).1 : U)) ∪ Set.range fun j => ((r j).2.1 : U)) ∧
      ((p.2 : U)⁻¹ * b * p.2 ∈ H → (w : U) = (p.2 : U)⁻¹ * b * p.2) := by
    by_cases hp : ∃ p, e p = i
    · obtain ⟨p, hp⟩ := hp
      obtain ⟨b, hb, hbS⟩ := exists_conj_notMem (hB p.1) ((mk_union_le _ _).trans_lt (add_lt_of_lt hχ.le
        (mk_closure_lt hχ (h2 (fun j => ((r j).1 : U)) fun j => ((r j).2.1 : U)))
        (mk_closure_lt hχ (h2 (fun j : Set.Iio i => (h j * (r j).1 : U)) fun j => ((r j).2.1 : U)))))
        (p.2 : U)
      rw [Set.mem_union, not_or] at hbS
      by_cases hbH : (p.2 : U)⁻¹ * b * p.2 ∈ H
      · refine ⟨⟨_, hbH⟩, fun p' hp' => ?_⟩
        obtain rfl := he (hp'.trans hp.symm)
        exact ⟨b, hb, hbS.1, hbS.2, fun _ => rfl⟩
      · refine ⟨1, fun p' hp' => ?_⟩
        obtain rfl := he (hp'.trans hp.symm)
        exact ⟨b, hb, hbS.1, hbS.2, fun hbH' => absurd hbH' hbH⟩
    · exact ⟨1, fun p hp' => absurd ⟨p, hp'⟩ hp⟩
  -- the choice of `x` and `y`
  have hK : stage h i r ⊔ Subgroup.zpowers (w : U) ≤ H := by
    refine sup_le ((Subgroup.closure_le _).2 ?_) (Subgroup.zpowers_le.2 w.2)
    rintro _ (((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    exacts [(r j).1.2, (r j).2.1.2, (r j).2.2.2, (h j).2]
  have hKc : #(stage h i r ⊔ Subgroup.zpowers (w : U) : Subgroup U) < χ :=
    mk_sup_zpowers_lt hχ (mk_closure_lt hχ (mk_union_range_lt hχ (hι i)
      (mk_union_range_lt hχ hi (h2 _ _) _) _)) _
  obtain ⟨x, hx⟩ := exists_freeOver hχ hH hK hKc
  obtain ⟨y, hy⟩ := exists_freeOver hχ hH (sup_le hK (Subgroup.zpowers_le.2 x.2))
    (mk_sup_zpowers_lt hχ hKc x)
  exact ⟨(x, y, w), hx, hy, hw⟩

/-- There is a sequence of triples `(x i, y i, w i)` which satisfies the requirements at every stage. -/
private theorem exists_seq [WellFoundedLT ι] (hχ : ℵ₀ < χ) (hH : FreeExtensionProperty χ H)
    (hι : ∀ i : ι, #(Set.Iic i) < χ) (h : ι → H) {B : J → Subgroup U} (hB : ∀ j, #(B j) = χ)
    {e : J × G → ι} (he : Injective e) :
    ∃ s : ι → H × H × H, ∀ i, Step h B e i (fun j => s j) (s i) := by
  refine exists_transfinite_seq (fun i s => Step h B e i (fun j => s j) (s i)) ?_ ?_
  · intro i s t hst hs
    have h1 : (fun j : Set.Iio i => s j) = fun j : Set.Iio i => t j := funext fun j => hst j (le_of_lt j.2)
    rwa [h1, hst i le_rfl] at hs
  · intro i s _
    obtain ⟨a, ha⟩ := exists_step hχ hH hι h hB he i fun j => s j
    refine ⟨a, ?_⟩
    have h1 : (fun j : Set.Iio i => update s i a j) = fun j : Set.Iio i => s j :=
      funext fun j => update_of_ne (ne_of_lt j.2) _ _
    rwa [h1, update_self]

/-- The properties of a sequence of triples `(x i, y i, w i)` which satisfies all the requirements. -/
private theorem seq_spec {h : ι → H} {B : J → Subgroup U} {e : J × G → ι} {s : ι → H × H × H}
    (hs : ∀ i, Step h B e i (fun j => s j) (s i)) :
    Injective (FreeGroup.lift (Sum.elim (fun i => ((s i).1 : U)) fun i => ((s i).2.1 : U))) ∧
    Injective (FreeGroup.lift (Sum.elim (fun i => (h i * (s i).1 : U)) fun i => ((s i).2.1 : U))) ∧
    ∀ p : J × G, ∃ b ∈ B p.1,
      (p.2 : U)⁻¹ * b * p.2 ∉ Subgroup.closure
        (Set.range (Sum.elim (fun i => ((s i).1 : U)) fun i => ((s i).2.1 : U))) ∧
      (p.2 : U)⁻¹ * b * p.2 ∉ Subgroup.closure
        (Set.range (Sum.elim (fun i => (h i * (s i).1 : U)) fun i => ((s i).2.1 : U))) := by
  let K : ι → Subgroup U := fun i => stage h i (fun j => s j) ⊔ Subgroup.zpowers ((s i).2.2 : U)
  have hxK : ∀ j i, j < i → ((s j).1 : U) ∈ K i := fun j i hji =>
    Subgroup.mem_sup_left (Subgroup.subset_closure (.inl (.inl (.inl ⟨⟨j, hji⟩, rfl⟩))))
  have hyK : ∀ j i, j < i → ((s j).2.1 : U) ∈ K i := fun j i hji =>
    Subgroup.mem_sup_left (Subgroup.subset_closure (.inl (.inl (.inr ⟨⟨j, hji⟩, rfl⟩))))
  have hwK : ∀ j i, j < i → ((s j).2.2 : U) ∈ K i := fun j i hji =>
    Subgroup.mem_sup_left (Subgroup.subset_closure (.inl (.inr ⟨⟨j, hji⟩, rfl⟩)))
  have hhK : ∀ j i, j ≤ i → (h j : U) ∈ K i := fun j i hji =>
    Subgroup.mem_sup_left (Subgroup.subset_closure (.inr ⟨⟨j, hji⟩, rfl⟩))
  have hK : Monotone K := by
    intro i k hik
    rcases hik.eq_or_lt with rfl | hlt
    · exact le_rfl
    · refine sup_le ((Subgroup.closure_le _).2 ?_) (Subgroup.zpowers_le.2 (hwK i k hlt))
      rintro _ (((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
      exacts [hxK _ _ (j.2.trans hlt), hyK _ _ (j.2.trans hlt), hwK _ _ (j.2.trans hlt),
        hhK _ _ (le_trans j.2 hik)]
  have hx : ∀ i, FreeOver (K i) ((s i).1 : U) := fun i => (hs i).free_x
  have hy : ∀ i, FreeOver (K i ⊔ Subgroup.zpowers ((s i).1 : U)) ((s i).2.1 : U) := fun i => (hs i).free_y
  -- the elements `u i = h i * x i`
  have huK : ∀ j i, j < i → (h j * (s j).1 : U) ∈ K i := fun j i hji =>
    mul_mem (hhK j i hji.le) (hxK j i hji)
  have hu : ∀ i, FreeOver (K i) (h i * (s i).1 : U) := fun i => (hx i).mul_left (hhK i i le_rfl)
  have hy' : ∀ i, FreeOver (K i ⊔ Subgroup.zpowers (h i * (s i).1 : U)) ((s i).2.1 : U) := fun i => by
    rw [sup_zpowers_mul_left (hhK i i le_rfl)]
    exact hy i
  refine ⟨injective_lift_pairs hK hxK hyK hx hy, injective_lift_pairs hK huK hyK hu hy', fun p => ?_⟩
  obtain ⟨b, hb, hb1, hb2, hbw⟩ := (hs (e p)).avoid p rfl
  have hbK : (p.2 : U)⁻¹ * b * p.2 ∈ H → (p.2 : U)⁻¹ * b * p.2 ∈ K (e p) := fun hbH => by
    rw [← hbw hbH]
    exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  refine ⟨b, hb, fun hP => hb1 ?_, fun hQ => hb2 ?_⟩
  · have hbH : (p.2 : U)⁻¹ * b * p.2 ∈ H := by
      refine (Subgroup.closure_le H).2 ?_ hP
      rintro _ ⟨i | i, rfl⟩
      exacts [(s i).1.2, (s i).2.1.2]
    have := mem_closure_pairs hK hxK hyK hx hy hP (hbK hbH)
    rwa [Set.image_eq_range, Set.image_eq_range] at this
  · have hbH : (p.2 : U)⁻¹ * b * p.2 ∈ H := by
      refine (Subgroup.closure_le H).2 ?_ hQ
      rintro _ ⟨i | i, rfl⟩
      exacts [mul_mem (h i).2 (s i).1.2, (s i).2.1.2]
    have := mem_closure_pairs hK huK hyK hu hy' hQ (hbK hbH)
    rwa [Set.image_eq_range, Set.image_eq_range] at this

/-- There are an enumeration `h` of `H`, indexed by a well-ordered set, and elements `x i`, `y i` of `H` such
that the subgroups `⟨x i, y i⟩` and `⟨h i * x i, y i⟩` are free on the given generators and contain no
conjugate in `G` of the subgroups `B j`. -/
private theorem exists_family (hχ : ℵ₀ < χ) (hG : #G = χ) (hH : FreeExtensionProperty χ H)
    (hJ : #J ≤ χ) {B : J → Subgroup U} (hB : ∀ j, #(B j) = χ) :
    ∃ (ι : Type u) (_ : LinearOrder ι) (_ : WellFoundedLT ι) (_ : Nontrivial ι) (h x y : ι → H),
      Surjective h ∧ Injective (FreeGroup.lift (Sum.elim x y)) ∧
      Injective (FreeGroup.lift (Sum.elim (fun i => h i * x i) y)) ∧
      ∀ j, ∀ g ∈ G, ∃ b ∈ B j,
        g⁻¹ * b * g ∉ (Subgroup.closure (Set.range (Sum.elim x y))).map H.subtype ∧
        g⁻¹ * b * g ∉ (Subgroup.closure (Set.range (Sum.elim (fun i => h i * x i) y))).map H.subtype := by
  have hcard : #χ.ord.ToType = χ := mk_ord_toType χ
  have hι : ∀ i : χ.ord.ToType, #(Set.Iic i) < χ := fun i => by
    have := mk_Iic_lt i (by rw [hcard, Ordinal.type_toType]) (hcard.symm ▸ hχ.le)
    rwa [hcard] at this
  obtain ⟨h⟩ : Nonempty (χ.ord.ToType ≃ H) := Cardinal.eq.1 (hcard.trans hH.card_eq.symm)
  obtain ⟨e⟩ : Nonempty (J × G ↪ χ.ord.ToType) := by
    rw [← Cardinal.le_def, hcard, mk_prod, lift_id, lift_id]
    exact mul_le_of_le hχ.le hJ hG.le
  obtain ⟨s, hs⟩ := exists_seq hχ hH hι h hB e.injective
  obtain ⟨hP, hQ, havoid⟩ := seq_spec hs
  -- transfer from `U` to `H`
  have hcoe : ∀ f g : χ.ord.ToType → H, H.subtype ∘ Sum.elim f g =
      Sum.elim (fun i => (f i : U)) fun i => (g i : U) := by
    intro f g
    ext (i | i) <;> rfl
  have hinj : ∀ f g : χ.ord.ToType → H,
      Injective (FreeGroup.lift (Sum.elim (fun i => (f i : U)) fun i => (g i : U))) →
      Injective (FreeGroup.lift (Sum.elim f g)) := by
    intro f g hfg a b hab
    refine hfg ?_
    rw [← hcoe, ← map_lift, ← map_lift, hab]
  have hmap : ∀ f g : χ.ord.ToType → H, (Subgroup.closure (Set.range (Sum.elim f g))).map H.subtype =
      Subgroup.closure (Set.range (Sum.elim (fun i => (f i : U)) fun i => (g i : U))) := by
    intro f g
    rw [MonoidHom.map_closure, ← Set.range_comp, hcoe]
  refine ⟨χ.ord.ToType, inferInstance, inferInstance, ?_, h, fun i => (s i).1, fun i => (s i).2.1,
    h.surjective, hinj _ _ hP, hinj _ _ hQ, fun j g hg => ?_⟩
  · rw [← one_lt_iff_nontrivial, hcard]
    exact one_lt_aleph0.trans hχ
  · obtain ⟨b, hb, hb1, hb2⟩ := havoid (j, ⟨g, hg⟩)
    refine ⟨b, hb, ?_, ?_⟩
    · rw [hmap]
      exact hb1
    · rw [hmap]
      exact hb2

end Construction

end RigidFamily

/-! ### The five subgroups -/

/-- Lemma 4.6: let `H` and `G` be groups of cardinality `χ`, where `H` has the `χ`-free extension property,
and let `(B j)` be a family of at most `χ` subgroups of cardinality `χ`. Then there are five free subgroups
`D₁, …, D₅` of `H` which contain no conjugate in `G` of the subgroups `B j` and such that the identity is the
only automorphism `f` of `H` with `f(D i) = D i` for `i = 1, …, 5`. -/
theorem rigid_family (hχ : ℵ₀ < χ) (hG : #G = χ) (hH : FreeExtensionProperty χ H)
    {J : Type u} (hJ : #J ≤ χ) (B : J → Subgroup U) (hBc : ∀ j, #(B j) = χ) :
    ∃ D : Fin 5 → Subgroup H, (∀ i, IsFreeGroup (D i)) ∧
      (∀ i j, ∀ g ∈ G, ¬ ∀ b ∈ B j, g⁻¹ * b * g ∈ (D i).map H.subtype) ∧
      ∀ f : MulAut H, (∀ i, (D i).map f.toMonoidHom = D i) → f = 1 := by
  obtain ⟨ι, _, _, _, h, x, y, hh, hP, hQ, havoid⟩ :=
    RigidFamily.exists_family hχ hG hH hJ hBc
  let D : Fin 5 → Subgroup H := ![Subgroup.closure (Set.range x), Subgroup.closure (Set.range y),
    Subgroup.closure (Set.range fun i => h i * x i), Subgroup.closure (Set.range fun i => x i * y i),
    RigidFamily.commSubgroup x y]
  -- each of the subgroups `D i` is contained in `⟨x i, y i⟩` or in `⟨h i * x i, y i⟩`
  have hD : ∀ i, D i ≤ Subgroup.closure (Set.range (Sum.elim x y)) ∨
      D i ≤ Subgroup.closure (Set.range (Sum.elim (fun i => h i * x i) y)) := by
    have hx : ∀ i, x i ∈ Subgroup.closure (Set.range (Sum.elim x y)) := fun i =>
      Subgroup.subset_closure ⟨.inl i, rfl⟩
    have hy : ∀ i, y i ∈ Subgroup.closure (Set.range (Sum.elim x y)) := fun i =>
      Subgroup.subset_closure ⟨.inr i, rfl⟩
    intro i
    fin_cases i
    · refine .inl ((Subgroup.closure_le _).2 ?_)
      rintro _ ⟨i, rfl⟩
      exact hx i
    · refine .inl ((Subgroup.closure_le _).2 ?_)
      rintro _ ⟨i, rfl⟩
      exact hy i
    · refine .inr ((Subgroup.closure_le _).2 ?_)
      rintro _ ⟨i, rfl⟩
      exact Subgroup.subset_closure ⟨.inl i, rfl⟩
    · refine .inl ((Subgroup.closure_le _).2 ?_)
      rintro _ ⟨i, rfl⟩
      exact mul_mem (hx i) (hy i)
    · refine .inl ((Subgroup.closure_le _).2 ?_)
      rintro _ ⟨i, j, -, rfl⟩
      exact mul_mem (mul_mem (mul_mem (hx i) (hy j)) (inv_mem (hx i))) (inv_mem (hy j))
  refine ⟨D, fun i => ?_, fun i j g hg hcon => ?_, fun f hf => ?_⟩
  · have := isFreeGroup_of_injective_lift hP
    have := isFreeGroup_of_injective_lift hQ
    exact (hD i).elim isFreeGroup_of_le isFreeGroup_of_le
  · obtain ⟨b, hb, hb1, hb2⟩ := havoid j g hg
    exact (hD i).elim (fun hle => hb1 (Subgroup.map_mono hle (hcon b hb)))
      fun hle => hb2 (Subgroup.map_mono hle (hcon b hb))
  · exact RigidFamily.eq_one_of_map_eq hh hP hQ (hf 0) (hf 1) (hf 2) (hf 3) (hf 4)

end ECGroups
