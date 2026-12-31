/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.EC.Basic
import ECGroups.SetTheory.Transfinite

/-!
# Automorphisms of `κ`-existentially closed groups of cardinality `κ`

We prove a theorem of B. Kaya, M. Kuzucuoğlu, P. Longobardi and M. Maj (*Limit groups and automorphisms of
`κ`-existentially closed groups*, J. Algebra 666 (2025), 840–849), which is quoted in the introduction of the
paper: if `κ` is regular and `G` is a `κ`-existentially closed group of cardinality `κ`, then
`|Aut G| = 2 ^ κ`. In particular `G` is not complete.

The automorphisms are limits of inner automorphisms. Let `(g i)`, for `i < κ`, be an enumeration of `G`. For
every function `t : κ → {0, 1}` we construct by transfinite recursion inner automorphisms `φ i` and elements
`a i` of `G` such that, whenever `k ≤ i`, the automorphisms `φ i` and `φ k` coincide at the three elements
`g k`, `(φ k)⁻¹ (g k)` and `a k`. Then `φ i x` and `(φ i)⁻¹ x` are eventually constant, for every `x ∈ G`, and
the limit of the family `(φ i)` is an automorphism of `G`.

At the stage `i` there are fewer than `κ` conditions on `φ i`. Finitely many of them are always satisfied by
an inner automorphism of `G`, for instance by some `φ k` with `k < i`. Hence all of them are satisfied by an
inner automorphism of an overgroup of `G`, namely of a reduced power, and therefore by an inner automorphism
of `G`. By the same argument there are two solutions which differ at some element `a i`, and we choose one of
them according to the value `t i`. Thus different functions `t` give different automorphisms.
-/

open Cardinal Filter Function

universe u v w

namespace ECGroups

variable {G : Type u} [Group G] {κ : Cardinal.{u}}

/-! ### Conditions on inner automorphisms -/

/-- Suppose that for every finite `t ⊆ K` there is `w ∈ G` such that `w (x k) w⁻¹ = y k` for all `k ∈ t`. Then
there is an element `v` of an overgroup of `G` such that `v (x k) v⁻¹ = y k` for all `k ∈ K`. The overgroup is
a reduced power of `G`: its elements are given by the functions from the set of the finite subsets of `K` to
`G`, where two functions are identified if they coincide at all the sufficiently large subsets. -/
private theorem exists_overgroup {K : Type u} {x y : K → G}
    (h : ∀ t : Finset K, ∃ w : G, ∀ k ∈ t, w * x k * w⁻¹ = y k) :
    ∃ (H : Type u) (_ : Group H) (i : G →* H) (v : H), Injective i ∧
      ∀ k, v * i (x k) * v⁻¹ = i (y k) := by
  choose w hw using h
  let c : Con (Finset K → G) :=
    { r := fun f g => f =ᶠ[atTop] g
      iseqv := ⟨.refl _, .symm, .trans⟩
      mul' := .mul }
  refine ⟨c.Quotient, inferInstance, c.mk'.comp (Pi.constMonoidHom _ G), c.mk' w, fun p q h => ?_,
    fun k => ?_⟩
  · obtain ⟨t, ht⟩ := (c.eq.1 h).exists
    exact ht
  · exact c.eq.2 ((eventually_ge_atTop {k}).mono fun t ht => hw t k (ht (Finset.mem_singleton_self k)))

/-- Let `(x k, y k)`, for `k ∈ K`, be fewer than `κ` pairs of elements of a `κ`-existentially closed group
`G`. Suppose that for every finite `t ⊆ K` there is an inner automorphism of `G` which maps `x k` to `y k` for
all `k ∈ t`. Then there are two inner automorphisms of `G` which map `x k` to `y k` for all `k ∈ K`, and which
are different at some element `a`. -/
private theorem exists_two_conj (hκ : ℵ₀ ≤ κ) (hG : IsKappaExistentiallyClosed κ G) {K : Type u}
    (hK : #K < κ) {x y : K → G} (h : ∀ t : Finset K, ∃ w : G, ∀ k ∈ t, w * x k * w⁻¹ = y k) :
    ∃ (u : Bool → G) (a : G), (∀ b k, u b * x k * (u b)⁻¹ = y k) ∧
      Injective fun b => u b * a * (u b)⁻¹ := by
  obtain ⟨H, _, i, v, hi, hv⟩ := exists_overgroup h
  -- the variables `X 0` and `X 1` stand for the two elements `u b`, the variable `X 2` stands for `a`; there
  -- is the solution `X j = (v, s j)` in the direct product of `H` and the symmetric group of degree 3
  let V := ULift.{u} (Fin 3)
  have hV : #V < κ := (mk_lt_aleph0 V).trans_le hκ
  let X : V → Monoid.Coprod G (FreeGroup V) := fun j => Monoid.Coprod.inr (FreeGroup.of j)
  let s : V → Equiv.Perm V := fun j => Equiv.swap j (j + 1)
  have hs : s ⟨0⟩ * s ⟨2⟩ * (s ⟨0⟩)⁻¹ * (s ⟨1⟩ * s ⟨2⟩ * (s ⟨1⟩)⁻¹)⁻¹ ≠ 1 := by decide
  obtain ⟨c, hc, hc'⟩ := hG.exists_solution (X := V) (I := K × V) (J := PUnit.{u + 1}) hV
    (by simpa using mul_lt_of_lt hκ hK hV) ((mk_lt_aleph0 _).trans_le hκ)
    (fun k => X k.2 * Monoid.Coprod.inl (x k.1) * (X k.2)⁻¹ * (Monoid.Coprod.inl (y k.1))⁻¹)
    (fun _ => X ⟨0⟩ * X ⟨2⟩ * (X ⟨0⟩)⁻¹ * (X ⟨1⟩ * X ⟨2⟩ * (X ⟨1⟩)⁻¹)⁻¹)
    ((MonoidHom.inl H (Equiv.Perm V)).comp i) (fun p q hpq => hi (congrArg Prod.fst hpq))
    (fun j => (v, s j)) (fun k => by simp [X, Prod.ext_iff, hv])
    (fun _ h => hs (by simpa [X] using congrArg Prod.snd h))
  refine ⟨fun b => c (cond b ⟨1⟩ ⟨0⟩), c ⟨2⟩, fun b k => ?_, Bool.injective_iff.2 fun e => hc' ⟨⟩ ?_⟩
  · simpa [X, mul_inv_eq_one] using hc (k, cond b ⟨1⟩ ⟨0⟩)
  · simp only [X, map_mul, map_inv, evalWord_inr, FreeGroup.lift_apply_of, mul_inv_eq_one]
    exact e

/-! ### Trees of sequences -/

/-- In the situation of `exists_transfinite_seq`, suppose that for every partial sequence satisfying the
requirements there is a family `(a b)`, for `b ∈ B`, such that the sequence can be continued by each `a b`,
and `a b`, `a c` are in the relation `D` whenever `b ≠ c`. Then there are sequences `S t`, for `t : ι → B`,
which satisfy all the requirements, such that the terms of `S t` and `S t'` at some stage are in the relation
`D` whenever `t ≠ t'`. -/
private theorem exists_transfinite_tree {ι : Type v} [LinearOrder ι] [WellFoundedLT ι] {A : Type w}
    [Nonempty A] {B : Type*} (I : ι → (ι → A) → Prop)
    (hloc : ∀ i s t, (∀ j ≤ i, s j = t j) → I i s → I i t) (D : A → A → Prop)
    (hstep : ∀ i s, (∀ j < i, I j s) →
      ∃ a : B → A, (∀ b, I i (update s i (a b))) ∧ Pairwise fun b c => D (a b) (a c)) :
    ∃ S : (ι → B) → ι → A, (∀ t i, I i (S t)) ∧ Pairwise fun t t' => ∃ i, D (S t i) (S t' i) := by
  classical
  choose! a ha hD using hstep
  -- the restriction `p i s` of the sequence `s` to the indices `j < i`
  let p : ι → (ι → A) → ι → A := fun i s j => if j < i then s j else Classical.arbitrary A
  have hp : ∀ i s, (∀ j < i, I j s) → ∀ j < i, I j (p i s) := fun i s hs j hj =>
    hloc j s _ (fun k hk => (ite_eq_left (hk.trans_lt hj)).symm) (hs j hj)
  -- all the sequences are constructed at the same time; `σ i t` depends only on the values `t j` with `j ≤ i`
  obtain ⟨σ, hσ⟩ := exists_transfinite_seq (A := (ι → B) → A)
    (fun i σ => (∀ t, I i fun j => σ j t) ∧ ∀ t t', (∀ j < i, t j = t' j) →
      (t i = t' i → σ i t = σ i t') ∧ (t i ≠ t' i → D (σ i t) (σ i t')))
    (fun i σ τ h hσ => ⟨fun t => hloc i _ _ (fun j hj => congrFun (h j hj) t) (hσ.1 t),
      h i le_rfl ▸ hσ.2⟩)
    (fun i σ hσ => by
      have h₁ : ∀ t, ∀ j < i, I j (p i fun j => σ j t) := fun t => hp i _ fun j hj => (hσ j hj).1 t
      refine ⟨fun t => a i (p i fun j => σ j t) (t i), fun t => ?_, fun t t' h => ?_⟩
      · refine hloc i _ _ (fun j hj => ?_) (ha i _ (h₁ t) (t i))
        rcases hj.eq_or_lt with rfl | hj
        · simp
        · simp [p, hj, hj.ne]
      · have h₂ : (p i fun j => σ j t) = p i fun j => σ j t' := funext fun j => by
          by_cases hj : j < i
          · simp only [p, hj, ite_true]
            exact ((hσ j hj).2 t t' fun k hk => h k (hk.trans hj)).1 (h j hj)
          · simp [p, hj]
        simp only [update_self, h₂]
        exact ⟨fun hi => by rw [hi], fun hi => hD i _ (h₁ t') hi⟩)
  refine ⟨fun t i => σ i t, fun t i => (hσ i).1 t, fun t t' h => ?_⟩
  obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {i | t i ≠ t' i} (ne_iff.1 h)
  exact ⟨i, ((hσ i).2 t t' fun j hj => not_not.1 fun h => hmin j h hj).2 hi⟩

/-! ### Limits of inner automorphisms -/

/-- Let `(φ i)` be a family of automorphisms of `G` such that, for every `x ∈ G`, both `φ i x` and `(φ i)⁻¹ x`
are eventually constant. Then the limit of the family is an automorphism of `G`. -/
private theorem exists_limit {ι : Type*} {l : Filter ι} [l.NeBot] {φ : ι → MulAut G}
    (h : ∀ x, ∃ y, ∀ᶠ i in l, φ i x = y) (h' : ∀ y, ∃ x, ∀ᶠ i in l, φ i x = y) :
    ∃ f : MulAut G, ∀ x, ∀ᶠ i in l, φ i x = f x := by
  choose f hf using h
  refine ⟨MulEquiv.ofBijective (MonoidHom.mk' f fun x y => ?_) ⟨fun x y hxy => ?_, fun y => ?_⟩, hf⟩
  · obtain ⟨i, hx, hy, hxy⟩ := ((hf x).and ((hf y).and (hf (x * y)))).exists
    rw [← hx, ← hy, ← hxy, map_mul]
  · obtain ⟨i, hx, hy⟩ := ((hf x).and (hf y)).exists
    exact (φ i).injective (hx.trans (hxy.trans hy.symm))
  · obtain ⟨x, hx⟩ := h' y
    obtain ⟨i, hi, hi'⟩ := ((hf x).and hx).exists
    exact ⟨x, hi.symm.trans hi'⟩

section Construction

variable {ι : Type u} [LinearOrder ι]

/-- The terms of the sequences are pairs `p = (w, a)` of elements of `G`. If `p` is the term at the stage `k`,
these are the elements at which the limit automorphism has to coincide with the conjugation by `w`. Because of
the first two, the limit is defined at `g k` and has `g k` among its values; the third one distinguishes the
limits of different sequences. -/
private def points (g : ι → G) (k : ι) (p : G × G) : Fin 3 → G :=
  ![g k, (MulAut.conj p.1).symm (g k), p.2]

/-- The requirement on the sequence `s` at the stage `i`: if `k ≤ i`, the conjugations by the first components
of `s i` and of `s k` coincide at the elements `points g k (s k)`. -/
private def Coherent (g : ι → G) (i : ι) (s : ι → G × G) : Prop :=
  ∀ k ≤ i, ∀ n, MulAut.conj (s i).1 (points g k (s k) n) = MulAut.conj (s k).1 (points g k (s k) n)

/-- The limit of the inner automorphisms given by a sequence which satisfies all the requirements. -/
private theorem exists_mulAut {g : ι → G} (hg : Surjective g) {s : ι → G × G}
    (hs : ∀ i, Coherent g i s) : ∃ f : MulAut G, ∀ k, f (s k).2 = MulAut.conj (s k).1 (s k).2 := by
  have : Nonempty ι := ⟨(hg 1).choose⟩
  have h : ∀ k n, ∀ᶠ i in atTop, MulAut.conj (s i).1 (points g k (s k) n) =
      MulAut.conj (s k).1 (points g k (s k) n) := fun k n =>
    (eventually_ge_atTop k).mono fun i hi => hs i k hi n
  obtain ⟨f, hf⟩ := exists_limit (hg.forall.2 fun k => ⟨_, h k 0⟩)
    (hg.forall.2 fun k => ⟨_, (h k 1).mono fun i hi => hi.trans (MulEquiv.apply_symm_apply _ _)⟩)
  refine ⟨f, fun k => ?_⟩
  obtain ⟨i, hi, hi'⟩ := ((hf (s k).2).and (h k 2)).exists
  exact hi.symm.trans hi'

/-- Every partial sequence which satisfies the requirements can be continued by two terms `(u b, a)`, where
the conjugations by the two elements `u b` are different at `a`. -/
private theorem exists_coherent_update (hκ : ℵ₀ ≤ κ) (hG : IsKappaExistentiallyClosed κ G) (g : ι → G)
    {i : ι} (hi : #(Set.Iio i) < κ) {s : ι → G × G} (hs : ∀ j < i, Coherent g j s) :
    ∃ (u : Bool → G) (a : G), (∀ b, Coherent g i (update s i (u b, a))) ∧
      Injective fun b => MulAut.conj (u b) a := by
  obtain ⟨u, a, hu, ha⟩ := exists_two_conj hκ hG (K := Set.Iio i × Fin 3)
    (x := fun k => points g k.1 (s k.1) k.2)
    (y := fun k => MulAut.conj (s k.1).1 (points g k.1 (s k.1) k.2))
    (by simpa using mul_lt_of_lt hκ hi ((natCast_lt_aleph0 (n := 3)).trans_le hκ))
    (fun t => by
      -- finitely many conditions are satisfied by the term of `s` with the largest index
      rcases t.eq_empty_or_nonempty with rfl | ht
      · exact ⟨1, by simp⟩
      · obtain ⟨j, -, hj⟩ := t.exists_max_image Prod.fst ht
        exact ⟨(s j.1).1, fun k hk => hs j.1 j.1.2 k.1 (hj k hk) k.2⟩)
  refine ⟨u, a, fun b k hk n => ?_, ha⟩
  rcases hk.eq_or_lt with rfl | hk
  · rfl
  · rw [update_self, update_of_ne hk.ne]
    exact hu b (⟨k, hk⟩, n)

end Construction

/-! ### The number of automorphisms -/

/-- A `κ`-existentially closed group of cardinality `κ` has at least `2 ^ κ` automorphisms. The regularity of
`κ` is not needed in the proof; it follows from the hypotheses, by Proposition 2.2. -/
private theorem two_power_le_mk_mulAut (hκ : ℵ₀ ≤ κ) (hG : IsKappaExistentiallyClosed κ G)
    (hGc : #G = κ) : 2 ^ κ ≤ #(MulAut G) := by
  let ι := κ.ord.ToType
  have hι : ∀ i : ι, #(Set.Iio i) < κ := fun i => by simpa [ι] using mk_Iio_lt i (by simp [ι])
  obtain ⟨g⟩ : Nonempty (ι ≃ G) := Cardinal.eq.1 (by simp [ι, hGc])
  obtain ⟨S, hS, hD⟩ := exists_transfinite_tree (B := Bool) (Coherent g)
    (fun i s t h hs k hk => by rw [← h i le_rfl, ← h k hk]; exact hs k hk)
    (fun p q => p.2 = q.2 ∧ MulAut.conj p.1 p.2 ≠ MulAut.conj q.1 q.2)
    (fun i s hs => by
      obtain ⟨u, a, hu, ha⟩ := exists_coherent_update hκ hG g (hι i) hs
      exact ⟨fun b => (u b, a), hu, fun b c hbc => ⟨rfl, ha.ne hbc⟩⟩)
  choose F hF using fun t => exists_mulAut g.surjective (hS t)
  have hinj : Injective F := fun t t' h => by
    by_contra hne
    obtain ⟨i, h1, h2⟩ := hD hne
    exact h2 (by rw [← hF, ← hF, h, h1])
  calc 2 ^ κ = #(ι → Bool) := by simp [ι]
    _ ≤ #(MulAut G) := mk_le_of_injective hinj

/-- **Theorem** (Kaya, Kuzucuoğlu, Longobardi, Maj). Let `κ` be a regular cardinal and let `G` be a
`κ`-existentially closed group of cardinality `κ`. Then `|Aut G| = 2 ^ κ`. -/
theorem IsKappaExistentiallyClosed.mk_mulAut {κ : Cardinal.{u}} (hκ : κ.IsRegular) {G : Type u} [Group G]
    (hG : IsKappaExistentiallyClosed κ G) (hGc : #G = κ) : #(MulAut G) = 2 ^ κ := by
  refine le_antisymm ?_ (two_power_le_mk_mulAut hκ.aleph0_le hG hGc)
  have : Infinite G := infinite_iff.2 (hκ.aleph0_le.trans_eq hGc.symm)
  rw [← hGc, ← mk_perm_eq_two_power]
  exact mk_le_of_injective MulEquiv.toEquiv_injective

/-- Let `κ` be a regular cardinal. A `κ`-existentially closed group of cardinality `κ` is not complete. -/
theorem IsKappaExistentiallyClosed.not_isCompleteGroup {κ : Cardinal.{u}} (hκ : κ.IsRegular) {G : Type u}
    [Group G] (hG : IsKappaExistentiallyClosed κ G) (hGc : #G = κ) : ¬ IsCompleteGroup G := fun h => by
  -- otherwise the homomorphism `G → Aut G` would be surjective
  have hle : #(MulAut G) ≤ κ := (mk_le_of_surjective (f := MulAut.conj) h.2).trans_eq hGc
  rw [hG.mk_mulAut hκ hGc] at hle
  exact (cantor κ).not_ge hle

end ECGroups
