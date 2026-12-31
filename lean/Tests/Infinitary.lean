/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups
import Mathlib.ModelTheory.Ultraproducts

/-!
# The infinitary language `L_{∞ω}` and the relation `≡_{∞ω}`

In the paper `M ≡_{∞ω} G` means that the groups `M` and `G` satisfy the same sentences of the infinitary
language `L_{∞ω}`, in which arbitrary conjunctions and disjunctions are allowed but quantification is
finitary. In the library this relation is `InfEquiv`, and the free variables of the formulas are numbered.
This file compares it with the usual definition, and then with isomorphism and with elementary equivalence.

* `LiteralInfEquiv` is the usual definition. The formulas are built from the equations between terms by means
  of negations, of conjunctions and disjunctions of arbitrary families, and of quantifications over one of the
  variables `x₀, x₁, x₂, …`, and each of them has only finitely many free variables. The relation obtained in
  this way is the one of the library (`literalInfEquiv_iff_infEquiv`).
* The relation does not change if one allows more variables (`LiteralFormula.trueIn_iff_of_infEquiv`), or if
  one omits the symbols of the unit and of the inverse (`infEquiv_iff_onlyProducts`). It does not depend on
  the size of the families of formulas, provided that families as large as the groups are allowed
  (`LiteralInfEquiv.of_max`).
* Isomorphic groups are equivalent, and equivalent groups are elementarily equivalent; neither implication can
  be reversed (`infEquiv_freeGroup_not_mulEquiv`, `exists_elementarilyEquivalent_not_infEquiv`).
* A group equivalent to a finitely generated group is isomorphic to it (`infEquiv_iff_of_fg`); in particular
  `ℤ` and `ℤ × ℤ` are not equivalent. All the free groups of infinite rank are equivalent.

Notation. In `InfEquiv.{u, v, w} G H` and in `LiteralInfEquiv.{u, v, w} G H` the groups `G` and `H` belong to
the universes `Type u` and `Type v`, and the conjunctions and disjunctions are indexed by the types in
`Type w`. The homomorphisms from `G` to `H` are the elements of `G →* H`, and the isomorphisms are those of
`G ≃* H`. The infinite cyclic group `ℤ`, in multiplicative notation, is `Multiplicative ℤ`. The condition
`[DecidableEq V]` on the set `V` of the variables is no restriction: in classical logic all sets satisfy it.
-/

open Cardinal Function FirstOrder

universe u v w w' x

namespace ECGroups.Tests

variable {G : Type u} [Group G] {H : Type v} [Group H] {V : Type x}

/-! ### The usual definition -/

/-- The terms of the language of groups, with variables in the set `V`: the variables, the unit `1`, the
products `s t` and the inverses `t⁻¹`. -/
inductive LiteralTerm (V : Type x) : Type x
  | var (x : V) : LiteralTerm V
  | one : LiteralTerm V
  | mul (s t : LiteralTerm V) : LiteralTerm V
  | inv (t : LiteralTerm V) : LiteralTerm V

/-- The set of the variables which occur in a term. -/
def LiteralTerm.vars : LiteralTerm V → Set V
  | .var x => {x}
  | .one => ∅
  | .mul s t => s.vars ∪ t.vars
  | .inv t => t.vars

/-- The value of a term in the group `G`, when every variable `x` takes the value `a x`. -/
def LiteralTerm.value (a : V → G) : LiteralTerm V → G
  | .var x => a x
  | .one => 1
  | .mul s t => s.value a * t.value a
  | .inv t => (t.value a)⁻¹

/-- The formulas built from the equations `s = t` between terms by means of negations `¬ φ`, of conjunctions
`⋀ᵢ φᵢ` and disjunctions `⋁ᵢ φᵢ` of arbitrary families of formulas, and of quantifications `∀ x φ` and `∃ x φ`
over one variable. The families are indexed by the types `ι` in `Type w`. -/
inductive LiteralFormula (V : Type x) : Type (max x (w + 1))
  | eq (s t : LiteralTerm V) : LiteralFormula V
  | not (φ : LiteralFormula V) : LiteralFormula V
  | and {ι : Type w} (φ : ι → LiteralFormula V) : LiteralFormula V
  | or {ι : Type w} (φ : ι → LiteralFormula V) : LiteralFormula V
  | all (x : V) (φ : LiteralFormula V) : LiteralFormula V
  | ex (x : V) (φ : LiteralFormula V) : LiteralFormula V

namespace LiteralFormula

/-- The set of the free variables of a formula. -/
def freeVars : LiteralFormula.{w} V → Set V
  | .eq s t => s.vars ∪ t.vars
  | .not φ => φ.freeVars
  | .and φ => ⋃ i, (φ i).freeVars
  | .or φ => ⋃ i, (φ i).freeVars
  | .all x φ => φ.freeVars \ {x}
  | .ex x φ => φ.freeVars \ {x}

/-- The formula `φ` belongs to `L_{∞ω}`: all the conjunctions and disjunctions which occur in it have only
finitely many free variables. Then the same is true for `φ` and for all the formulas from which it is built,
because an equation contains only finitely many variables. -/
def FiniteFreeVars : LiteralFormula.{w} V → Prop
  | .eq _ _ => True
  | .not φ => φ.FiniteFreeVars
  | .and φ => (⋃ i, (φ i).freeVars).Finite ∧ ∀ i, (φ i).FiniteFreeVars
  | .or φ => (⋃ i, (φ i).freeVars).Finite ∧ ∀ i, (φ i).FiniteFreeVars
  | .all _ φ => φ.FiniteFreeVars
  | .ex _ φ => φ.FiniteFreeVars

/-- The formula `φ` is a sentence of `L_{∞ω}`, that is, a formula of `L_{∞ω}` without free variables. The
first condition follows from the second one, by `isSentence_iff`. -/
def IsSentence (φ : LiteralFormula.{w} V) : Prop :=
  φ.FiniteFreeVars ∧ φ.freeVars = ∅

/-- The formula `φ` is true in the group `G` when every variable `x` takes the value `a x`. Here
`update a x g` gives the value `g` to the variable `x`, and the same values as `a` to the other ones. -/
def Holds [DecidableEq V] : LiteralFormula.{w} V → (V → G) → Prop
  | .eq s t, a => s.value a = t.value a
  | .not φ, a => ¬ φ.Holds a
  | .and φ, a => ∀ i, (φ i).Holds a
  | .or φ, a => ∃ i, (φ i).Holds a
  | .all x φ, a => ∀ g : G, φ.Holds (update a x g)
  | .ex x φ, a => ∃ g : G, φ.Holds (update a x g)

/-- `G ⊨ φ`: the formula `φ` is true in the group `G`, for all the values of the variables. If `φ` has no free
variables, then these values do not matter, by `trueIn_iff_holds`. -/
def TrueIn [DecidableEq V] (φ : LiteralFormula.{w} V) (G : Type u) [Group G] : Prop :=
  ∀ a : V → G, φ.Holds a

end LiteralFormula

/-- `G ≡_{∞ω} H`, according to the usual definition: the same sentences of `L_{∞ω}`, in the variables
`x₀, x₁, x₂, …`, are true in the group `G` and in the group `H`. Here `G` is in `Type u`, `H` is in `Type v`,
and the conjunctions and disjunctions are those of the families of formulas indexed by the types in `Type w`.
If `w` is not less than `u` and `v`, larger families give the same relation, by `LiteralInfEquiv.of_max`. -/
def LiteralInfEquiv (G : Type u) [Group G] (H : Type v) [Group H] : Prop :=
  ∀ φ : LiteralFormula.{w} ℕ, φ.IsSentence → (φ.TrueIn G ↔ φ.TrueIn H)

/-! ### The condition on the number of the free variables -/

/-- If a formula has only finitely many free variables, then the same is true for all the formulas from which
it is built, because every quantifier binds only one variable. -/
theorem LiteralFormula.finiteFreeVars_of_finite (φ : LiteralFormula.{w} V) :
    φ.freeVars.Finite → φ.FiniteFreeVars := by
  induction φ with
  | eq s t => exact fun _ => trivial
  | not φ ih => exact ih
  | and φ ih => exact fun h => ⟨h, fun i => ih i (h.subset (Set.subset_iUnion (fun i => (φ i).freeVars) i))⟩
  | or φ ih => exact fun h => ⟨h, fun i => ih i (h.subset (Set.subset_iUnion (fun i => (φ i).freeVars) i))⟩
  | all x φ ih => exact fun h => ih (h.of_sdiff (Set.finite_singleton x))
  | ex x φ ih => exact fun h => ih (h.of_sdiff (Set.finite_singleton x))

/-- The sentences of `L_{∞ω}` are the formulas without free variables: it is not necessary to require that the
conjunctions and disjunctions which occur in them have only finitely many free variables. -/
theorem LiteralFormula.isSentence_iff (φ : LiteralFormula.{w} V) : φ.IsSentence ↔ φ.freeVars = ∅ :=
  ⟨fun h => h.2, fun h => ⟨φ.finiteFreeVars_of_finite (h ▸ Set.finite_empty), h⟩⟩

/-! ### Truth depends only on the values of the free variables -/

private theorem LiteralTerm.value_congr {a b : V → G} :
    ∀ t : LiteralTerm V, (∀ x ∈ t.vars, a x = b x) → t.value a = t.value b
  | .var x, h => h x rfl
  | .one, _ => rfl
  | .mul s t, h =>
    congrArg₂ (· * ·) (s.value_congr fun x hx => h x (.inl hx)) (t.value_congr fun x hx => h x (.inr hx))
  | .inv t, h => congrArg (·⁻¹) (t.value_congr h)

namespace LiteralFormula

variable [DecidableEq V]

/-- The truth of a formula depends only on the values of its free variables. -/
theorem holds_congr (φ : LiteralFormula.{w} V) {a b : V → G} (h : ∀ x ∈ φ.freeVars, a x = b x) :
    φ.Holds a ↔ φ.Holds b := by
  have hupd : ∀ {S : Set V} {x : V} {a b : V → G}, (∀ y ∈ S \ {x}, a y = b y) →
      ∀ g, ∀ y ∈ S, update a x g y = update b x g y := fun {S x a b} h g y hy => by
    by_cases hyx : y = x
    · rw [hyx, update_self, update_self]
    · rw [update_of_ne hyx, update_of_ne hyx, h y ⟨hy, hyx⟩]
  induction φ generalizing a b with
  | eq s t =>
    simp only [Holds, s.value_congr fun x hx => h x (.inl hx), t.value_congr fun x hx => h x (.inr hx)]
  | not φ ih => exact not_congr (ih h)
  | and φ ih => exact forall_congr' fun i => ih i fun x hx => h x (Set.mem_iUnion.2 ⟨i, hx⟩)
  | or φ ih => exact exists_congr fun i => ih i fun x hx => h x (Set.mem_iUnion.2 ⟨i, hx⟩)
  | all x φ ih => exact forall_congr' fun g => ih (hupd h g)
  | ex x φ ih => exact exists_congr fun g => ih (hupd h g)

/-- A formula without free variables is true in `G` if and only if it is true when the variables take the
values given by `a`, whatever `a` is. -/
theorem trueIn_iff_holds (φ : LiteralFormula.{w} V) (hφ : φ.freeVars = ∅) (a : V → G) :
    φ.TrueIn G ↔ φ.Holds a :=
  ⟨fun h => h a, fun h b => (φ.holds_congr (by simp [hφ])).1 h⟩

end LiteralFormula

/-! ### From the formulas with named variables to those of the library -/

/-- The term of the library obtained by replacing every variable `x` by the variable with the number `ρ x`. -/
private def LiteralTerm.toLib {n : ℕ} (ρ : V → Fin n) : LiteralTerm V → groupLanguage.Term (Fin n)
  | .var x => .var (ρ x)
  | .one => .func GroupFunc.one Fin.elim0
  | .mul s t => .func GroupFunc.mul ![s.toLib ρ, t.toLib ρ]
  | .inv t => .func GroupFunc.inv ![t.toLib ρ]

private theorem LiteralTerm.realize_toLib {n : ℕ} (ρ : V → Fin n) (c : Fin n → G) :
    ∀ t : LiteralTerm V, (t.toLib ρ).realize c = t.value (c ∘ ρ)
  | .var _ | .one => rfl
  | .mul s t => congrArg₂ (· * ·) (realize_toLib ρ c s) (realize_toLib ρ c t)
  | .inv t => congrArg (·⁻¹) (realize_toLib ρ c t)

namespace LiteralFormula

variable [DecidableEq V]

/-- The formula of the library obtained by replacing every free variable `x` by the variable with the number
`ρ x`. -/
private def toLib : LiteralFormula.{w} V → ∀ {n : ℕ}, (V → Fin n) → InfFormula.{0, 0, w} groupLanguage n
  | .eq s t, _, ρ => .equal (s.toLib ρ) (t.toLib ρ)
  | .not φ, _, ρ => .neg (φ.toLib ρ)
  | .and φ, _, ρ => .conj fun i => (φ i).toLib ρ
  | .or φ, _, ρ => .disj fun i => (φ i).toLib ρ
  | .all x φ, n, ρ => .all (φ.toLib (update (Fin.castSucc ∘ ρ) x (Fin.last n)))
  | .ex x φ, n, ρ => .ex (φ.toLib (update (Fin.castSucc ∘ ρ) x (Fin.last n)))

private theorem realize_toLib (φ : LiteralFormula.{w} V) {n : ℕ} (ρ : V → Fin n) (c : Fin n → G) :
    (φ.toLib ρ).Realize c ↔ φ.Holds (c ∘ ρ) := by
  have hupd : ∀ {n : ℕ} (ρ : V → Fin n) (c : Fin n → G) (x : V) (g : G),
      (Fin.snoc c g : Fin (n + 1) → G) ∘ update (Fin.castSucc ∘ ρ) x (Fin.last n) = update (c ∘ ρ) x g :=
    fun ρ c x g => by rw [comp_update, ← comp_assoc, Fin.snoc_comp_castSucc, Fin.snoc_last]
  induction φ generalizing n with
  | eq s t => simp only [toLib, InfFormula.Realize, Holds, LiteralTerm.realize_toLib]
  | not φ ih => exact not_congr (ih ρ c)
  | and φ ih => exact forall_congr' fun i => ih i ρ c
  | or φ ih => exact exists_congr fun i => ih i ρ c
  | all x φ ih => exact forall_congr' fun g => (ih _ _).trans (by rw [hupd])
  | ex x φ ih => exact exists_congr fun g => (ih _ _).trans (by rw [hupd])

/-- If `G ≡_{∞ω} H` in the sense of the library, then the same formulas without free variables are true in `G`
and in `H`. The variables belong to an arbitrary set `V`. -/
theorem trueIn_iff_of_infEquiv (h : InfEquiv.{u, v, w} G H) (φ : LiteralFormula.{w} V)
    (hφ : φ.freeVars = ∅) : φ.TrueIn G ↔ φ.TrueIn H := by
  simpa only [InfFormula.Realize, realize_toLib, ← trueIn_iff_holds φ hφ, forall_const] using
    h (.all (φ.toLib fun _ => Fin.last 0))

end LiteralFormula

/-! ### From the formulas of the library to those with named variables

The variable with the number `i` is called `xᵢ`. The equations are translated in such a way that the symbols
of the unit and of the inverse do not occur in the result. -/

/-- No symbol of the language of groups, except that of the product, occurs in the term. -/
def LiteralTerm.OnlyProducts : LiteralTerm V → Prop
  | .var _ => True
  | .one => False
  | .mul s t => s.OnlyProducts ∧ t.OnlyProducts
  | .inv _ => False

/-- No symbol of the language of groups, except that of the product, occurs in the formula. -/
def LiteralFormula.OnlyProducts : LiteralFormula.{w} V → Prop
  | .eq s t => s.OnlyProducts ∧ t.OnlyProducts
  | .not φ => φ.OnlyProducts
  | .and φ => ∀ i, (φ i).OnlyProducts
  | .or φ => ∀ i, (φ i).OnlyProducts
  | .all _ φ => φ.OnlyProducts
  | .ex _ φ => φ.OnlyProducts

/-- The formula `xⱼ w = xₙ`, where `w` is a word in `x₀, …, xₙ₋₁` and in their inverses, written with the
symbol of the product and with the bound variables `xₘ, xₘ₊₁, …`. For example, `xⱼ x₀ x₁⁻¹ = xₙ` becomes
`∃ xₘ (xⱼ x₀ = xₘ ∧ ∃ xₘ₊₁ (xₘ₊₁ x₁ = xₘ ∧ xₘ₊₁ = xₙ))`. -/
private def wordFormula {n : ℕ} : List (Fin n × Bool) → ℕ → ℕ → LiteralFormula.{w} ℕ
  | [], _, j => .eq (.var j) (.var n)
  | (i, b) :: L, m, j => .ex m (.and fun c : ULift.{w} Bool => cond c.down (wordFormula L (m + 1) m)
      (.eq (.mul (.var (cond b j m)) (.var i)) (.var (cond b m j))))

private theorem holds_wordFormula {n : ℕ} : ∀ (L : List (Fin n × Bool)) {m j : ℕ} (a : ℕ → G), n < m →
    j < m → ((wordFormula.{w} L m j).Holds a ↔ a j * FreeGroup.lift (fun i : Fin n => a i) (.mk L) = a n)
  | [], _, _, _, _, _ => by simp [wordFormula, LiteralFormula.Holds, LiteralTerm.value]
  | (i, b) :: L, m, j, a, hn, hj => by
    have ha : ∀ g l, l < m → update a m g l = a l := fun g l hl => update_of_ne hl.ne _ _
    have hL : ∀ g, (fun i : Fin n => update a m g i) = fun i : Fin n => a i := fun g =>
      funext fun i => ha g i (i.2.trans hn)
    simp only [wordFormula, LiteralFormula.Holds, ULift.forall, Bool.forall_bool, Bool.cond_true,
      Bool.cond_false, holds_wordFormula L _ (hn.trans m.lt_succ_self) m.lt_succ_self, hL, ha _ n hn]
    cases b <;>
      simp [LiteralTerm.value, FreeGroup.lift_mk, ha _ j hj, ha _ i (i.2.trans hn),
        ← eq_mul_inv_iff_mul_eq, mul_assoc]

/-- The formula with named variables which corresponds to a formula of the library. An equation `s = t`
between two terms in `x₀, …, xₙ₋₁` is written in the form `∃ xₙ (xₙ s t⁻¹ = xₙ)`. -/
private def toLiteral : ∀ {n : ℕ}, InfFormula.{0, 0, w} groupLanguage n → LiteralFormula.{w} ℕ
  | n, .equal s t => .ex n (wordFormula
      (groupLanguage.toFreeGroup s * (groupLanguage.toFreeGroup t)⁻¹).toWord (n + 1) n)
  | _, .rel R _ => R.elim
  | _, .neg φ => .not (toLiteral φ)
  | _, .conj φ => .and fun i => toLiteral (φ i)
  | _, .disj φ => .or fun i => toLiteral (φ i)
  | n, .all φ => .all n (toLiteral φ)
  | n, .ex φ => .ex n (toLiteral φ)

private theorem holds_toLiteral {n : ℕ} (φ : InfFormula.{0, 0, w} groupLanguage n) (a : ℕ → G) :
    (toLiteral φ).Holds a ↔ φ.Realize fun i : Fin n => a i := by
  have hsnoc : ∀ (n : ℕ) (a : ℕ → G) (g : G), (fun i : Fin (n + 1) => update a n g i) =
      (Fin.snoc (fun i : Fin n => a i) g : Fin (n + 1) → G) := fun n a g => by
    funext i
    refine Fin.lastCases (by simp) (fun i => ?_) i
    simp [update_of_ne i.2.ne]
  induction φ generalizing a with
  | @equal n s t =>
    have hn : ∀ g, (fun i : Fin n => update a n g i) = fun i : Fin n => a i := fun g =>
      funext fun i => update_of_ne i.2.ne _ _
    simp only [toLiteral, LiteralFormula.Holds, InfFormula.Realize, groupLanguage.realize_eq_lift,
      holds_wordFormula _ _ n.lt_succ_self n.lt_succ_self, FreeGroup.mk_toWord, hn]
    simp [mul_inv_eq_one]
  | rel R => exact R.elim
  | neg φ ih => exact not_congr (ih a)
  | conj φ ih => exact forall_congr' fun i => ih i a
  | disj φ ih => exact exists_congr fun i => ih i a
  | all φ ih => exact forall_congr' fun g => (ih _).trans (by rw [hsnoc])
  | ex φ ih => exact exists_congr fun g => (ih _).trans (by rw [hsnoc])

/-- The formula `φ` belongs to `L_{∞ω}`, its free variables are among `x₀, …, xₙ₋₁`, and no symbol of the
language of groups, except that of the product, occurs in it. -/
private def IsGood (n : ℕ) (φ : LiteralFormula.{w} ℕ) : Prop :=
  φ.freeVars ⊆ Set.Iio n ∧ φ.FiniteFreeVars ∧ φ.OnlyProducts

private theorem isGood_and_or {n : ℕ} {ι : Type w} {φ : ι → LiteralFormula.{w} ℕ}
    (h : ∀ i, IsGood n (φ i)) : IsGood n (.and φ) ∧ IsGood n (.or φ) := by
  have h1 := Set.iUnion_subset fun i => (h i).1
  have h2 := And.intro ((Set.finite_Iio n).subset h1) fun i => (h i).2.1
  exact ⟨⟨h1, h2, fun i => (h i).2.2⟩, h1, h2, fun i => (h i).2.2⟩

private theorem isGood_all_ex {n : ℕ} {φ : LiteralFormula.{w} ℕ} (h : IsGood (n + 1) φ) :
    IsGood n (.all n φ) ∧ IsGood n (.ex n φ) := by
  have h1 : φ.freeVars \ {n} ⊆ Set.Iio n := fun k hk => (Nat.lt_succ_iff.1 (h.1 hk.1)).lt_of_ne hk.2
  exact ⟨⟨h1, h.2⟩, h1, h.2⟩

private theorem isGood_wordFormula {n : ℕ} : ∀ (L : List (Fin n × Bool)) {m j : ℕ}, n < m → j < m →
    IsGood m (wordFormula.{w} L m j)
  | [], _, _, hn, hj => ⟨by rintro _ (rfl | rfl) <;> assumption, trivial, trivial, trivial⟩
  | (i, b) :: L, m, j, hn, hj => by
    refine (isGood_all_ex (isGood_and_or ?_).1).2
    rintro ⟨_ | _⟩
    · refine ⟨?_, trivial, ⟨trivial, trivial⟩, trivial⟩
      have hi := i.2
      cases b <;> rintro _ ((rfl | rfl) | rfl) <;> exact Set.mem_Iio.2 (by omega)
    · exact isGood_wordFormula L (hn.trans m.lt_succ_self) m.lt_succ_self

private theorem isGood_toLiteral {n : ℕ} (φ : InfFormula.{0, 0, w} groupLanguage n) :
    IsGood n (toLiteral φ) := by
  induction φ with
  | @equal n s t => exact (isGood_all_ex (isGood_wordFormula _ n.lt_succ_self n.lt_succ_self)).2
  | rel R => exact R.elim
  | neg φ ih => exact ih
  | conj φ ih => exact (isGood_and_or ih).1
  | disj φ ih => exact (isGood_and_or ih).2
  | all φ ih => exact (isGood_all_ex ih).1
  | ex φ ih => exact (isGood_all_ex ih).2

/-! ### The relation of the library is the usual one -/

/-- The symbols of the unit and of the inverse are superfluous: `G ≡_{∞ω} H` if and only if `G` and `H`
satisfy the same sentences of `L_{∞ω}` in which no symbol of the language of groups, except that of the
product, occurs. -/
theorem infEquiv_iff_onlyProducts : InfEquiv.{u, v, w} G H ↔
    ∀ φ : LiteralFormula.{w} ℕ, φ.IsSentence → φ.OnlyProducts → (φ.TrueIn G ↔ φ.TrueIn H) := by
  refine ⟨fun h φ hφ _ => φ.trueIn_iff_of_infEquiv h hφ.2, fun h φ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := isGood_toLiteral φ
  have h0 : (toLiteral φ).freeVars = ∅ := Set.eq_empty_of_subset h1 (by simp)
  have := h _ ⟨h2, h0⟩ h3
  rw [LiteralFormula.trueIn_iff_holds _ h0 1, LiteralFormula.trueIn_iff_holds _ h0 1, holds_toLiteral,
    holds_toLiteral] at this
  convert this using 2

/-- The relation `InfEquiv` of the library is the usual relation `≡_{∞ω}`. On both sides the conjunctions and
disjunctions are indexed by the types in `Type w`; the universe `w` is arbitrary, and it is not related to the
universes `u` and `v` of the groups `G` and `H`. -/
theorem literalInfEquiv_iff_infEquiv : LiteralInfEquiv.{u, v, w} G H ↔ InfEquiv.{u, v, w} G H :=
  ⟨fun h => infEquiv_iff_onlyProducts.2 fun φ hφ _ => h φ hφ, fun h φ hφ =>
    φ.trueIn_iff_of_infEquiv h hφ.2⟩

/-- Families of formulas larger than the groups are superfluous. If `G` is in `Type u` and `H` is in
`Type v`, the relation defined by the families indexed by the types in `Type (max u v w)` implies the relation
defined by the families indexed by the types in any other universe `Type w'`. -/
theorem LiteralInfEquiv.of_max (h : LiteralInfEquiv.{u, v, max u v w} G H) :
    LiteralInfEquiv.{u, v, w'} G H :=
  literalInfEquiv_iff_infEquiv.2 (InfEquiv.of_max.{u, v, w} (literalInfEquiv_iff_infEquiv.1 h))

/-- The relation `≡_{∞ω}` is reflexive. -/
theorem infEquiv_refl (G : Type u) [Group G] : InfEquiv.{u, u, w} G G := fun _ => Iff.rfl

/-- The relation `≡_{∞ω}` is transitive. (It is also symmetric, by the theorem `InfEquiv.symm` of the
library.) -/
theorem infEquiv_trans {K : Type x} [Group K] (h : InfEquiv.{u, v, w} G H) (h' : InfEquiv.{v, x, w} H K) :
    InfEquiv.{u, x, w} G K := fun φ => (h φ).trans (h' φ)

/-! ### Isomorphic groups and free groups -/

/-- A sufficient condition for `G ≡_{∞ω} H`: there is a nonempty set `Φ` of embeddings of `G` in `H` such
that, for all `f ∈ Φ`, `a₁, …, aₙ ∈ G` and `y ∈ H`, some `f' ∈ Φ` coincides with `f` on `a₁, …, aₙ` and has
`y` in its image. -/
theorem infEquiv_of_embeddings (Φ : Set (G →* H)) (hΦ : Φ.Nonempty) (hinj : ∀ f ∈ Φ, Injective f)
    (h : ∀ f ∈ Φ, ∀ (n : ℕ) (a : Fin n → G) (y : H), ∃ f' ∈ Φ, f' ∘ a = f ∘ a ∧ ∃ x, f' x = y) :
    InfEquiv.{u, v, w} G H := by
  have hR : IsBackAndForth fun n (a : Fin n → G) (b : Fin n → H) => ∃ f ∈ Φ, f ∘ a = b := by
    refine ⟨?_, ?_, ?_⟩
    · rintro n a _ ⟨f, hf, rfl⟩
      exact SameType.of_injective a (hinj f hf)
    · rintro n a _ ⟨f, hf, rfl⟩ x
      exact ⟨f x, f, hf, Fin.comp_snoc ..⟩
    · rintro n a _ ⟨f, hf, rfl⟩ y
      obtain ⟨f', hf', hff', x, rfl⟩ := h f hf n a y
      exact ⟨x, f', hf', by rw [Fin.comp_snoc, hff']⟩
  obtain ⟨f, hf⟩ := hΦ
  exact fun φ => hR.realize_iff φ _ _ ⟨f, hf, Subsingleton.elim _ _⟩

/-- Isomorphic groups satisfy the same sentences of `L_{∞ω}`. -/
theorem infEquiv_of_mulEquiv (e : G ≃* H) : InfEquiv.{u, v, w} G H :=
  infEquiv_of_embeddings {e.toMonoidHom} (Set.singleton_nonempty _) (by rintro _ rfl; exact e.injective)
    (by rintro _ rfl n a y; exact ⟨_, rfl, rfl, e.symm y, e.apply_symm_apply y⟩)

/-- The image of `z` under the homomorphism `F(X) → F(Y)` induced by a map `f : X → Y` depends only on the
restriction of `f` to a finite subset of `X`. -/
private theorem exists_finset_map_eq {X : Type u} (z : FreeGroup X) : ∃ S : Finset X,
    ∀ {Y : Type v} {f g : X → Y}, (∀ s ∈ S, f s = g s) → FreeGroup.map f z = FreeGroup.map g z := by
  classical
  obtain ⟨L, rfl⟩ := Quot.exists_rep z
  refine ⟨(L.map Prod.fst).toFinset, fun h => congrArg FreeGroup.mk (List.map_congr_left fun p hp => ?_)⟩
  rw [h p.1 (List.mem_toFinset.2 (List.mem_map_of_mem hp))]

/-- An injective sequence `f` in `Y` can be changed outside a finite set `S` of indices in such a way that it
remains injective and its image contains a given finite subset `T` of `Y`: there is a bijection of `ℕ` onto
the countable set `f(ℕ) ∪ T` which coincides with `f` on `S`. -/
private theorem exists_injective_subset_range {Y : Type v} {f : ℕ → Y} (hf : Injective f) (S : Finset ℕ)
    (T : Finset Y) : ∃ g : ℕ → Y, Injective g ∧ (∀ s ∈ S, g s = f s) ∧ ∀ t ∈ T, ∃ i, g i = t := by
  have hinf := ((Set.infinite_range_of_injective hf).mono (Set.subset_union_left (t := T))).to_subtype
  have hcount := ((Set.countable_range f).union T.countable_toSet).to_subtype
  obtain ⟨g, hg⟩ := extend_function_of_lt (s := (S : Set ℕ)) (β := ↥(Set.range f ∪ T))
    ⟨fun s => ⟨f s, .inl ⟨s, rfl⟩⟩, fun s t h => Subtype.ext (hf (congrArg Subtype.val h))⟩
    (by simp) nonempty_equiv_of_countable
  exact ⟨_, Subtype.val_injective.comp g.injective, fun s hs => congrArg Subtype.val (hg ⟨s, hs⟩),
    fun t ht => ⟨g.symm ⟨t, .inr ht⟩, by simp⟩⟩

private theorem infEquiv_freeGroup_nat (Y : Type v) [Infinite Y] :
    InfEquiv.{0, v, w} (FreeGroup ℕ) (FreeGroup Y) := by
  refine infEquiv_of_embeddings {φ | ∃ g : ℕ → Y, Injective g ∧ FreeGroup.map g = φ}
    ⟨_, _, (Infinite.natEmbedding Y).injective, rfl⟩ ?_ ?_
  · rintro _ ⟨g, hg, rfl⟩
    exact FreeGroup.map_injective hg
  · rintro _ ⟨g, hg, rfl⟩ n a y
    choose S hS using fun i => exists_finset_map_eq.{0, v} (a i)
    obtain ⟨T, hT⟩ := exists_finset_map_eq.{v, v} y
    obtain ⟨g', hg', hgg', hgT⟩ := exists_injective_subset_range hg (Finset.univ.biUnion S) T
    refine ⟨_, ⟨g', hg', rfl⟩, funext fun i => hS i fun s hs =>
      hgg' s (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hs⟩), FreeGroup.map (invFun g') y, ?_⟩
    rw [FreeGroup.map.comp]
    exact (hT (g := id) fun t ht => invFun_eq (hgT t ht)).trans (FreeGroup.map.id y)

/-- The free groups of infinite rank satisfy the same sentences of `L_{∞ω}`. -/
theorem infEquiv_freeGroup (X : Type u) (Y : Type v) [Infinite X] [Infinite Y] :
    InfEquiv.{u, v, w} (FreeGroup X) (FreeGroup Y) :=
  infEquiv_trans (infEquiv_freeGroup_nat X).symm (infEquiv_freeGroup_nat Y)

/-- The relation `≡_{∞ω}` is weaker than isomorphism: the free groups on the set `ℕ` and on the set of the
subsets of `ℕ` satisfy the same sentences of `L_{∞ω}`, but they are not isomorphic. -/
theorem infEquiv_freeGroup_not_mulEquiv : InfEquiv.{0, 0, w} (FreeGroup ℕ) (FreeGroup (Set ℕ)) ∧
    ¬ Nonempty (FreeGroup ℕ ≃* FreeGroup (Set ℕ)) := by
  refine ⟨infEquiv_freeGroup _ _, fun ⟨e⟩ => ?_⟩
  have h := mk_congr e.toEquiv
  rw [mk_freeGroup, mk_freeGroup, mk_set, mk_nat, max_self, max_eq_left (cantor _).le] at h
  exact (cantor _).ne h

/-! ### Torsion groups and finitely generated groups -/

/-- The term `x₀ⁿ⁺¹`, that is, the product `x₀ ⋯ x₀` with `n + 1` factors. -/
def powTerm : ℕ → LiteralTerm ℕ
  | 0 => .var 0
  | n + 1 => .mul (powTerm n) (.var 0)

/-- The formula `∀ x₀ ⋁ₙ x₀ⁿ⁺¹ = 1`, where `n` ranges over the natural numbers. -/
def torsionSentence : LiteralFormula.{w} ℕ :=
  .all 0 (.or fun n : ULift.{w} ℕ => .eq (powTerm n.down) .one)

/-- An example of a sentence of `L_{∞ω}`: the formula `∀ x₀ ⋁ₙ x₀ⁿ⁺¹ = 1` is a sentence, and it is true in
`G` if and only if `G` is a torsion group, that is, every element of `G` has finite order. -/
theorem trueIn_torsionSentence (G : Type u) [Group G] :
    torsionSentence.{w}.IsSentence ∧ (torsionSentence.{w}.TrueIn G ↔ ∀ g : G, IsOfFinOrder g) := by
  have hvars : ∀ n, (powTerm n).vars = {0} := fun n => by
    induction n <;> simp_all [powTerm, LiteralTerm.vars]
  have hvalue : ∀ (n : ℕ) (a : ℕ → G), (powTerm n).value a = a 0 ^ (n + 1) := fun n a => by
    induction n <;> simp_all [powTerm, LiteralTerm.value, pow_succ]
  have h0 : torsionSentence.{w}.freeVars = ∅ := by
    simp [torsionSentence, LiteralFormula.freeVars, hvars, LiteralTerm.vars]
  refine ⟨⟨⟨?_, fun _ => trivial⟩, h0⟩, ?_⟩
  · simp [LiteralFormula.freeVars, hvars, LiteralTerm.vars]
  · rw [LiteralFormula.trueIn_iff_holds _ h0 1]
    refine forall_congr' fun g => ULift.exists.trans ?_
    simp only [LiteralFormula.Holds, hvalue, update_self, isOfFinOrder_iff_pow_eq_one]
    exact ⟨fun ⟨n, hn⟩ => ⟨n + 1, n.succ_pos, hn⟩, fun ⟨n, hpos, hn⟩ =>
      ⟨n - 1, by rwa [Nat.sub_add_cancel hpos]⟩⟩

/-- If `G ≡_{∞ω} H` and `G` is a torsion group, then `H` is a torsion group. -/
theorem torsion_of_infEquiv (h : InfEquiv.{u, v, w} G H) (hG : ∀ g : G, IsOfFinOrder g) :
    ∀ y : H, IsOfFinOrder y :=
  (trueIn_torsionSentence H).2.1 ((literalInfEquiv_iff_infEquiv.2 h _ (trueIn_torsionSentence G).1).1
    ((trueIn_torsionSentence G).2.2 hG))

/-- The formula `∀ xₙ ⋁_w xₙ = w(x₀, …, xₙ₋₁)`, where `w` ranges over the free group of rank `n`. It says that
`x₀, …, xₙ₋₁` generate the group. -/
private noncomputable def generatingFormula (n : ℕ) : InfFormula.{0, 0, w} groupLanguage n :=
  .all (.disj fun w : ULift.{w} (FreeGroup (Fin n)) => .equal (.var (Fin.last n))
    (surjInv groupLanguage.toFreeGroup_surjective (FreeGroup.map Fin.castSucc w.down)))

private theorem realize_generatingFormula {n : ℕ} (a : Fin n → G) :
    (generatingFormula.{w} n).Realize a ↔ Surjective (FreeGroup.lift a) := by
  refine forall_congr' fun y => ULift.exists.trans (exists_congr fun w => ?_)
  simp only [InfFormula.Realize, groupLanguage.realize_eq_lift,
    surjInv_eq groupLanguage.toFreeGroup_surjective, SameType.lift_snoc_map]
  simp [groupLanguage.toFreeGroup, eq_comm]

/-- If `G` is finitely generated, then `G ≡_{∞ω} H` if and only if `G` and `H` are isomorphic. -/
theorem infEquiv_iff_of_fg [Group.FG G] : InfEquiv.{u, v, w} G H ↔ Nonempty (G ≃* H) := by
  refine ⟨fun h => ?_, fun ⟨e⟩ => infEquiv_of_mulEquiv e⟩
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.1 ‹Group.FG G›
  obtain ⟨n, a, rfl⟩ := hfin.fin_embedding
  have ha := FreeGroup.lift_surjective_iff_closure_range_eq_top.2 hS
  -- `φ` says that `x₀, …, xₙ₋₁` satisfy the same equations as the generators of `G`, and generate the group
  let φ : InfFormula.{0, 0, w} groupLanguage n :=
    .conj fun i : ULift Bool => cond i.down (.sameType a) (generatingFormula n)
  have hφ : φ.Realize a := by
    rintro ⟨_ | _⟩
    exacts [(realize_generatingFormula _).2 ha, (InfFormula.realize_sameType _ _).2 fun _ => Iff.rfl]
  obtain ⟨b, hb⟩ := (InfFormula.realize_exClosure φ).1 ((h _).1 ((InfFormula.realize_exClosure φ).2 ⟨a, hφ⟩))
  have hab : (FreeGroup.lift a).ker = (FreeGroup.lift b).ker :=
    Subgroup.ext ((InfFormula.realize_sameType _ _).1 (hb ⟨true⟩))
  exact ⟨((QuotientGroup.quotientKerEquivOfSurjective _ ha).symm.trans
    (QuotientGroup.quotientMulEquivOfEq hab)).trans (QuotientGroup.quotientKerEquivOfSurjective _
      ((realize_generatingFormula _).1 (hb ⟨false⟩)))⟩

/-- If `G ≡_{∞ω} H` and `G` is finitely generated, then `H` is finitely generated. -/
theorem fg_of_infEquiv [Group.FG G] (h : InfEquiv.{u, v, w} G H) : Group.FG H :=
  (infEquiv_iff_of_fg.1 h).elim fun e => Group.fg_of_surjective (f := e.toMonoidHom) e.surjective

/-- The groups `ℤ` and `ℤ × ℤ` do not satisfy the same sentences of `L_{∞ω}`. -/
theorem not_infEquiv_int_prod_int :
    ¬ InfEquiv.{0, 0, w} (Multiplicative ℤ) (Multiplicative ℤ × Multiplicative ℤ) := fun h => by
  obtain ⟨e⟩ := infEquiv_iff_of_fg.1 h
  exact not_isCyclic_prod_of_infinite_nontrivial _ _ (isCyclic_of_surjective e e.surjective)

/-! ### Elementary equivalence -/

/-- The formula of `L_{∞ω}` which corresponds to a first-order formula. -/
private def ofFirstOrder : ∀ {n : ℕ}, groupLanguage.BoundedFormula Empty n →
    InfFormula.{0, 0, w} groupLanguage n
  | _, .falsum => .disj (ι := PEmpty) PEmpty.elim
  | _, .equal s t => .equal (s.relabel (Sum.elim Empty.elim id)) (t.relabel (Sum.elim Empty.elim id))
  | _, .rel R _ => R.elim
  | _, .imp φ ψ => .disj fun b : ULift Bool => cond b.down (ofFirstOrder ψ) (.neg (ofFirstOrder φ))
  | _, .all φ => .all (ofFirstOrder φ)

private theorem realize_ofFirstOrder {n : ℕ} (φ : groupLanguage.BoundedFormula Empty n) (a : Fin n → G) :
    (ofFirstOrder.{w} φ).Realize a ↔ φ.Realize Empty.elim a := by
  have ha : ∀ {n : ℕ} (a : Fin n → G), a ∘ Sum.elim Empty.elim id = Sum.elim Empty.elim a := fun a =>
    funext (Sum.forall.2 ⟨fun i => i.elim, fun _ => rfl⟩)
  induction φ with
  | falsum => simp [ofFirstOrder, InfFormula.Realize, Language.BoundedFormula.Realize]
  | equal s t =>
    simp only [ofFirstOrder, InfFormula.Realize, Language.Term.realize_relabel, ha,
      Language.BoundedFormula.Realize]
  | rel R => exact R.elim
  | imp φ ψ ih₁ ih₂ =>
    simp only [ofFirstOrder, InfFormula.Realize, ULift.exists, Bool.exists_bool, Bool.cond_true,
      Bool.cond_false, Language.BoundedFormula.Realize, ih₁, ih₂, imp_iff_not_or]
  | all φ ih => exact forall_congr' fun x => ih _

/-- If `G ≡_{∞ω} H`, then `G` and `H` are elementarily equivalent, that is, they satisfy the same first-order
sentences in the language of groups. -/
theorem elementarilyEquivalent_of_infEquiv (h : InfEquiv.{u, v, w} G H) :
    groupLanguage.ElementarilyEquivalent G H := by
  refine Language.elementarilyEquivalent_iff.2 fun φ => ?_
  have h1 := h (ofFirstOrder φ)
  rw [realize_ofFirstOrder, realize_ofFirstOrder] at h1
  simp only [Language.Sentence.Realize, Language.Formula.Realize]
  convert h1 using 2

open Filter in
/-- The relation `≡_{∞ω}` is stronger than elementary equivalence: some group `H` satisfies the same
first-order sentences as `ℤ`, but not the same sentences of `L_{∞ω}`. In the proof `H` is an ultrapower of
`ℤ`. -/
theorem exists_elementarilyEquivalent_not_infEquiv :
    ∃ (H : Type) (_ : Group H), groupLanguage.ElementarilyEquivalent (Multiplicative ℤ) H ∧
      ¬ InfEquiv.{0, 0, w} (Multiplicative ℤ) H := by
  let U : Ultrafilter ℕ := hyperfilter ℕ
  -- the ultrapower as a structure in the sense of model theory, and as a group
  let e : (U : Filter ℕ).Product (fun _ => Multiplicative ℤ) ≃[groupLanguage]
      (U : Filter ℕ).Germ (Multiplicative ℤ) :=
    { toEquiv := Equiv.refl _
      map_fun' := fun {n} f x => by
        obtain ⟨x, rfl⟩ : ∃ y : Fin n → ℕ → Multiplicative ℤ, x = fun i => (y i : (U : Filter ℕ).Product _) :=
          ⟨fun i => (x i).out, funext fun i => (Quotient.out_eq _).symm⟩
        exact (Language.Ultraproduct.funMap_cast f x).trans (by cases f <;> rfl)
      map_rel' := fun r => r.elim }
  refine ⟨(U : Filter ℕ).Germ (Multiplicative ℤ), inferInstance, ?_, fun h => ?_⟩
  · refine .trans (Language.elementarilyEquivalent_iff.2 fun φ => ?_)
      (Language.StrongHomClass.elementarilyEquivalent e)
    rw [Language.Ultraproduct.sentence_realize, eventually_const]
  · -- if the class of `f` generates `H`, then the classes of the sequences `1` and `k` are powers of it
    obtain ⟨e⟩ := infEquiv_iff_of_fg.1 h
    obtain ⟨g, hg⟩ := (isCyclic_of_surjective e e.surjective).exists_generator
    induction g using Germ.inductionOn with | h f =>
    obtain ⟨m, hm⟩ := hg (fun _ => Multiplicative.ofAdd 1 : ℕ → Multiplicative ℤ)
    obtain ⟨n, hn⟩ := hg (fun k => Multiplicative.ofAdd (k : ℤ) : ℕ → Multiplicative ℤ)
    refine notMem_hyperfilter_of_finite (Set.Subsingleton.finite ?_)
      (inter_mem (Quotient.exact hm) (Quotient.exact hn) : _ ∈ U)
    rintro k ⟨h1, h2⟩ l ⟨h3, h4⟩
    replace h1 : m * (f k).toAdd = 1 := by simpa using congrArg Multiplicative.toAdd h1
    replace h2 : n * (f k).toAdd = k := by simpa using congrArg Multiplicative.toAdd h2
    replace h3 : m * (f l).toAdd = 1 := by simpa using congrArg Multiplicative.toAdd h3
    replace h4 : n * (f l).toAdd = l := by simpa using congrArg Multiplicative.toAdd h4
    exact Int.ofNat_inj.1 (by linear_combination n * ((f l).toAdd * h1 - (f k).toAdd * h3) - h2 + h4)

end ECGroups.Tests
