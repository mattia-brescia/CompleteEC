/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import Mathlib.Tactic
import Mathlib.GroupTheory.PushoutI
import Mathlib.GroupTheory.HNNExtension
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.End
import Mathlib.ModelTheory.Semantics
import Mathlib.Order.IsNormal
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Cofinality.Club
import Mathlib.SetTheory.Cardinal.Cofinality.Enum
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.CountableCover
import Mathlib.SetTheory.Cardinal.Embedding
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Enum
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.SetTheory.Ordinal.FixedPoint
import Mathlib.SetTheory.Ordinal.FundamentalSequence
import Mathlib.SetTheory.Ordinal.Principal

/-!
# The statements

This file contains the statements of all the numbered results of

> M. Brescia, *Complete existentially closed groups at successor cardinals* (arXiv:2612.00501),

and of the assertions which the paper makes without a number, with all the definitions on which they depend. (The
theorems of other authors which the paper only mentions are not included, nor are the facts on groups acting on
trees recalled at the end of Section 2, which the proofs in Lean do not use: see the last section of
`docs/STATEMENTS.md`.) It imports only Mathlib, so that it can be read and judged without reading the library. The
proofs of the results are `sorry` on purpose: the library `ECGroups` proves theorems with the same names, and
`lake comparator` checks that the statements and the definitions coincide.

The file is written by `scripts/generate.py`, which copies the statements of the library.
`docs/STATEMENTS.md` compares them with those of the paper.
-/


open Cardinal Function

universe u v w

namespace ECGroups

/-! ### Systems of equations and inequations, existentially closed groups -/

/-- A system of equations and inequations in the variables `X`, with coefficients in `G`. A member `w`
of the free product `G ∗ F(X)` in `eqs` stands for the equation `w = 1`; a member `w` of `ineqs` stands
for the inequation `w ≠ 1`. -/
structure EqSystem (G : Type u) [Group G] (X : Type w) where
  /-- The equations `w = 1`. -/
  eqs : Set (Monoid.Coprod G (FreeGroup X))
  /-- The inequations `w ≠ 1`. -/
  ineqs : Set (Monoid.Coprod G (FreeGroup X))

section Systems

variable {G : Type u} [Group G] {H : Type v} [Group H] {X : Type w}

/-- The value in `H` of a word `w ∈ G ∗ F(X)`, when the coefficients are mapped to `H` by `i` and the
variables take the values `b`. -/
def evalWord (i : G →* H) (b : X → H) : Monoid.Coprod G (FreeGroup X) →* H :=
  Monoid.Coprod.lift i (FreeGroup.lift b)

/-- The assignment `b` is a solution of the system `S` in `H`, where `G` is mapped to `H` by `i`. -/
def EqSystem.IsSolution (S : EqSystem G X) (i : G →* H) (b : X → H) : Prop :=
  (∀ w ∈ S.eqs, evalWord i b w = 1) ∧ ∀ w ∈ S.ineqs, evalWord i b w ≠ 1

/-- The system `S` has a solution in `H`, where `G` is mapped to `H` by `i`. -/
def EqSystem.SolvableIn (S : EqSystem G X) (i : G →* H) : Prop :=
  ∃ b : X → H, S.IsSolution i b

end Systems

/-- `G` is `κ`-existentially closed: every system of fewer than `κ` equations and inequations, in fewer
than `κ` variables and with coefficients in `G`, which is solvable in an overgroup of `G`, is solvable
in `G`. (The overgroups in the universe of `G` are sufficient: the systems which are solvable in an overgroup
belonging to any other universe are solvable in `G` too, by `def_kappa_ec_universe`.) -/
def IsKappaExistentiallyClosed (κ : Cardinal.{u}) (G : Type u) [Group G] : Prop :=
  ∀ (X : Type u) (S : EqSystem G X), #X < κ → #S.eqs < κ → #S.ineqs < κ →
    ∀ (H : Type u) [Group H] (i : G →* H), Injective i →
      S.SolvableIn i → S.SolvableIn (MonoidHom.id G)

/-- `G` is existentially closed: every finite system of equations and inequations with coefficients in
`G` which is solvable in an overgroup of `G` is solvable in `G`. (For the universes see `def_ec_universe`.) -/
def IsExistentiallyClosed (G : Type u) [Group G] : Prop :=
  ∀ (n : ℕ) (S : EqSystem G (Fin n)), S.eqs.Finite → S.ineqs.Finite →
    ∀ (H : Type u) [Group H] (i : G →* H), Injective i →
      S.SolvableIn i → S.SolvableIn (MonoidHom.id G)

/-- `M` contains an isomorphic copy of every finitely generated group. (Every finitely generated group
is isomorphic to one in `Type`, being countable: see `def_containsAllFG_universe`.) -/
def ContainsAllFG (M : Type u) [Group M] : Prop :=
  ∀ (F : Type) [Group F] [Group.FG F], ∃ j : F →* M, Injective j

/-! ### Complete groups -/

/-- The automorphism `f` is inner. -/
def IsInner {G : Type u} [Group G] (f : MulAut G) : Prop :=
  ∃ g : G, MulAut.conj g = f

/-- `G` is complete: its center is trivial and all its automorphisms are inner. -/
def IsCompleteGroup (G : Type u) [Group G] : Prop :=
  Subgroup.center G = ⊥ ∧ ∀ f : MulAut G, IsInner f

/-- There is a complete `κ`-existentially closed group of cardinality `μ`. -/
def ExistsCompleteKappaEC (κ μ : Cardinal.{u}) : Prop :=
  ∃ (N : Type u) (_ : Group N), IsCompleteGroup N ∧ IsKappaExistentiallyClosed κ N ∧ #N = μ

section Subgroups

variable {U : Type u} [Group U]

/-! ### Smallness, the relations `≤ₛₘ` and `≤ₜᵣ` -/

/-- The set `X` is small in `G`: it is contained in a finitely generated subgroup of `G`. -/
def IsSmallIn (X : Set U) (G : Subgroup U) : Prop :=
  ∃ Q : Subgroup U, Q ≤ G ∧ Q.FG ∧ X ⊆ Q

/-- `G ≤ₛₘ H`: `G ≤ H` and every subset of `G` which is small in `H` is already small in `G`. -/
def SmLE (G H : Subgroup U) : Prop :=
  G ≤ H ∧ ∀ X : Set U, X ⊆ G → IsSmallIn X H → IsSmallIn X G

/-- `B ≤ₜᵣ H`: `B ≤ H` and every `x ∈ H` such that `B ^ x ≤ B` belongs to `B`. -/
def TrLE (B H : Subgroup U) : Prop :=
  B ≤ H ∧ ∀ x ∈ H, (∀ b ∈ B, x⁻¹ * b * x ∈ B) → x ∈ B

@[inherit_doc] infix:50 " ≤ₛₘ " => SmLE

@[inherit_doc] infix:50 " ≤ₜᵣ " => TrLE

/-! ### Amalgamated free products and centralizer extensions -/

/-- The family consisting of the two subgroups `G` (for `true`) and `L` (for `false`). -/
def side (G L : Subgroup U) (b : Bool) : Subgroup U := cond b G L

theorem le_side {G L K : Subgroup U} (hG : K ≤ G) (hL : K ≤ L) : ∀ b, K ≤ side G L b
  | true => hG
  | false => hL

/-- The canonical homomorphism to `U` from the free product with amalgamation (`Monoid.PushoutI`) of the
inclusions `K → G` and `K → L`. -/
def amalgamHom {G L K : Subgroup U} (hG : K ≤ G) (hL : K ≤ L) :
    Monoid.PushoutI (fun b : Bool => Subgroup.inclusion (le_side hG hL b)) →* U :=
  Monoid.PushoutI.lift (fun b => (side G L b).subtype) K.subtype fun _ => rfl

/-- `⟨G, L⟩ = G *_K L`: the subgroup `K` is contained in `G` and `L`, and the canonical homomorphism from
the amalgamated product of `G` and `L` over `K` is an isomorphism onto the subgroup `G ⊔ L` of `U`. -/
structure IsAmalgam (G L K : Subgroup U) : Prop where
  le_left : K ≤ G
  le_right : K ≤ L
  injective : Injective (amalgamHom le_left le_right)

/-- `⟨G, z⟩ = G *_A (A × ⟨z⟩)`, where `z` has infinite order: the subgroup `G ⊔ ⟨z⟩` of `U` is a
centralizer extension of `G` over `A`. -/
structure IsCentralizerExtension (G A : Subgroup U) (z : U) : Prop where
  /-- `z` centralizes `A`. -/
  comm : ∀ a ∈ A, z * a = a * z
  /-- `z` has infinite order and `A ∩ ⟨z⟩ = 1`, so that `⟨A, z⟩ = A × ⟨z⟩`. -/
  eq_zero_of_zpow_mem : ∀ n : ℤ, z ^ n ∈ A → n = 0
  isAmalgam : IsAmalgam G (A ⊔ Subgroup.zpowers z) A

/-! ### Free elements, the free extension property -/

/-- `c` is free over `K`: it has infinite order and `⟨K, c⟩ = K ∗ ⟨c⟩`. In other words, the canonical
homomorphism from the free product of `K` and an infinite cyclic group is injective. -/
def FreeOver (K : Subgroup U) (c : U) : Prop :=
  Injective (Monoid.Coprod.lift K.subtype (zpowersHom U c))

/-- The group `H` has cardinality `χ` and the `χ`-free extension property: for every `X ⊆ H` with
`|X| < χ` there are `χ` elements `c ∈ H` which are free over `⟨X⟩`. -/
structure FreeExtensionProperty (χ : Cardinal.{u}) (H : Subgroup U) : Prop where
  card_eq : #H = χ
  card_freeOver : ∀ X : Set U, X ⊆ H → #X < χ →
    #{c : U | c ∈ H ∧ FreeOver (Subgroup.closure X) c} = χ

/-- The group `A` is free of rank `χ`. -/
def IsFreeOfRank (A : Type u) [Group A] (χ : Cardinal.{u}) : Prop :=
  ∃ X : Type u, #X = χ ∧ Nonempty (FreeGroupBasis X A)

/-- The image in `U` of a subgroup of the subgroup `H` under an automorphism `f` of `H`. -/
def autImage {H : Subgroup U} (f : MulAut H) (A : Subgroup H) : Subgroup U :=
  (A.map f.toMonoidHom).map H.subtype

/-! ### Chains -/

/-- `(G α)_{α < δ}` is a continuous increasing chain of subgroups of `U`. The values of `G` at the
ordinals `α ≥ δ` are irrelevant. -/
structure IsContinuousChain (δ : Ordinal.{u}) (G : Ordinal.{u} → Subgroup U) : Prop where
  mono : ∀ α β, α ≤ β → β < δ → G α ≤ G β
  continuous : ∀ γ < δ, Order.IsSuccLimit γ → ∀ x ∈ G γ, ∃ α < γ, x ∈ G α

/-- The union of the chain `(G α)_{α < δ}`, as the subgroup generated by its members. -/
def chainUnion (δ : Ordinal.{u}) (G : Ordinal.{u} → Subgroup U) : Subgroup U :=
  ⨆ α : Set.Iio δ, G α

end Subgroups

/-! ### The infinitary language `L_{∞ω}` -/

open FirstOrder

/-- The function symbols of the language of groups. -/
inductive GroupFunc : ℕ → Type
  | one : GroupFunc 0
  | inv : GroupFunc 1
  | mul : GroupFunc 2

/-- The first-order language of groups, with symbols for the unit, the inverse and the product. -/
def groupLanguage : Language.{0, 0} := ⟨GroupFunc, fun _ => Empty⟩

/-- Every group is a structure for the language of groups. -/
instance groupStructure (G : Type u) [Group G] : groupLanguage.Structure G where
  funMap
    | .one, _ => 1
    | .inv, v => (v 0)⁻¹
    | .mul, v => v 0 * v 1
  RelMap r _ := r.elim

/-- The formulas of the infinitary language `L_{∞ω}` associated with `L`, with free variables among
`x₀, …, xₙ₋₁`: conjunctions and disjunctions of arbitrary families, indexed by types in `Type w`, are
allowed; the quantifiers bind one variable at a time. -/
inductive InfFormula (L : Language.{u, v}) : ℕ → Type (max u v (w + 1))
  | equal {n : ℕ} (t₁ t₂ : L.Term (Fin n)) : InfFormula L n
  | rel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (Fin n)) : InfFormula L n
  | neg {n : ℕ} (φ : InfFormula L n) : InfFormula L n
  | conj {n : ℕ} {ι : Type w} (φ : ι → InfFormula L n) : InfFormula L n
  | disj {n : ℕ} {ι : Type w} (φ : ι → InfFormula L n) : InfFormula L n
  | all {n : ℕ} (φ : InfFormula L (n + 1)) : InfFormula L n
  | ex {n : ℕ} (φ : InfFormula L (n + 1)) : InfFormula L n

/-- Truth of a formula of `L_{∞ω}` in the structure `M`, when the free variables take the values `v`. -/
def InfFormula.Realize {L : Language.{u, v}} {M : Type*} [L.Structure M] :
    ∀ {n : ℕ}, InfFormula.{u, v, w} L n → (Fin n → M) → Prop
  | _, .equal t₁ t₂, v => t₁.realize v = t₂.realize v
  | _, .rel R ts, v => Language.Structure.RelMap R fun i => (ts i).realize v
  | _, .neg φ, v => ¬ φ.Realize v
  | _, .conj φ, v => ∀ i, (φ i).Realize v
  | _, .disj φ, v => ∃ i, (φ i).Realize v
  | _, .all φ, v => ∀ x : M, φ.Realize (Fin.snoc v x : Fin (_ + 1) → M)
  | _, .ex φ, v => ∃ x : M, φ.Realize (Fin.snoc v x : Fin (_ + 1) → M)

/-- `G ≡_{∞ω} H`: the groups `G` and `H` satisfy the same sentences of `L_{∞ω}` in the language of
groups. The conjunctions and disjunctions are indexed by types in `Type w`. If `w` is not less than `u` and
`v`, the relation does not depend on `w`, and it implies the relation for the other values of `w`
(`def_infEquiv_universe`). The results of the paper which contain it are proved for every `w`, except the one
on countable subgroups, in which `w` is not less than `u` and `v`. -/
def InfEquiv (G : Type u) [Group G] (H : Type v) [Group H] : Prop :=
  ∀ φ : InfFormula.{0, 0, w} groupLanguage 0, φ.Realize (Fin.elim0 : Fin 0 → G) ↔
    φ.Realize (Fin.elim0 : Fin 0 → H)

section Universes

/-!
### The universes in the definitions

The definitions of existentially closed and of `κ`-existentially closed group consider the overgroups in the
universe of the group; "every finitely generated group" means every finitely generated group in `Type`; the
conjunctions and the disjunctions of `L_{∞ω}` are indexed by the types of one universe. The following theorems
show that nothing is lost in this way.
-/

open Cardinal Function

universe w'

/-- If `G` is existentially closed, the finite systems which are solvable in an overgroup of `G` belonging to
any universe are solvable in `G`. -/
theorem def_ec_universe {G : Type u} [Group G] (hG : IsExistentiallyClosed G) {n : ℕ}
    (S : EqSystem G (Fin n)) (he : S.eqs.Finite) (hn : S.ineqs.Finite) {H : Type v} [Group H] (i : G →* H)
    (hi : Injective i) (hS : S.SolvableIn i) : S.SolvableIn (MonoidHom.id G) := by
  sorry

/-- If `G` is `κ`-existentially closed, the systems of fewer than `κ` equations and inequations, in fewer than
`κ` variables, which are solvable in an overgroup of `G` belonging to any universe are solvable in `G`. -/
theorem def_kappa_ec_universe {G : Type u} [Group G] {κ : Cardinal.{u}}
    (hG : IsKappaExistentiallyClosed κ G) {X : Type u} (S : EqSystem G X) (hX : #X < κ) (he : #S.eqs < κ)
    (hn : #S.ineqs < κ) {H : Type v} [Group H] (i : G →* H) (hi : Injective i) (hS : S.SolvableIn i) :
    S.SolvableIn (MonoidHom.id G) := by
  sorry

/-- If `M` contains a copy of every finitely generated group in `Type`, it contains a copy of every finitely
generated group belonging to any universe, and conversely. -/
theorem def_containsAllFG_universe (M : Type u) [Group M] :
    ContainsAllFG M ↔ ∀ (F : Type v) [Group F] [Group.FG F], ∃ j : F →* M, Injective j := by
  sorry

/-- If `G` and `H` satisfy the same sentences of `L_{∞ω}`, where the conjunctions and the disjunctions may be
indexed by the elements of `G` and of `H`, then they satisfy the same sentences whose conjunctions and
disjunctions are indexed by the types of any universe. -/
theorem def_infEquiv_universe {G : Type u} [Group G] {H : Type v} [Group H]
    (h : InfEquiv.{u, v, max u v w} G H) : InfEquiv.{u, v, w'} G H := by
  sorry

end Universes

section Section2

/-!
### Section 2 of the paper

Proposition 2.2, two remarks on existentially closed groups, and the elementary properties of the relations
`≤ₛₘ` and `≤ₜᵣ`.
-/

open Cardinal Function Order

/-- Every `κ`-existentially closed group is existentially closed. -/
theorem sec2_isExistentiallyClosed (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (G : Type u) [Group G]
    (hG : IsKappaExistentiallyClosed κ G) : IsExistentiallyClosed G := by
  sorry

/-- Every existentially closed group has trivial center. -/
theorem sec2_center_eq_bot (G : Type u) [Group G] (hG : IsExistentiallyClosed G) : Subgroup.center G = ⊥ := by
  sorry

/-- **Proposition 2.2** (`prop:necessity`). Let `κ` be an infinite cardinal and let `G` be a `κ`-existentially
closed group of infinite cardinality `λ`. Then `λ ^< κ = λ`. -/
theorem prop_necessity (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (G : Type u) [Group G] [Infinite G]
    (hG : IsKappaExistentiallyClosed κ G) : #G ^< κ = #G := by
  sorry

variable {U : Type u} [Group U] {G H P B : Subgroup U}

/-- The relation `≤ₛₘ` is transitive. -/
theorem SmLE.trans (h₁ : G ≤ₛₘ H) (h₂ : H ≤ₛₘ P) : G ≤ₛₘ P := by
  sorry

/-- If `G ≤ₛₘ F i` for every member of a nonempty directed family of subgroups (for instance, of a chain),
then `G ≤ₛₘ ⋃ F i`: every finitely generated subgroup of the union is contained in some `F i`. -/
theorem SmLE.iSup {ι : Type*} [Nonempty ι] {F : ι → Subgroup U} (hF : Directed (· ≤ ·) F)
    (h : ∀ i, G ≤ₛₘ F i) : G ≤ₛₘ ⨆ i, F i := by
  sorry

/-- If `G ≤ₛₘ F α` for every member of an increasing chain `(F α)_{α < δ}`, with `δ ≠ 0`, then
`G ≤ₛₘ ⋃ F α`. -/
theorem SmLE.chainUnion {δ : Ordinal.{u}} (hδ : δ ≠ 0) {F : Ordinal.{u} → Subgroup U}
    (hF : ∀ α β, α ≤ β → β < δ → F α ≤ F β) (h : ∀ α < δ, G ≤ₛₘ F α) :
    G ≤ₛₘ chainUnion δ F := by
  sorry

/-- If `G` is a retract of `H`, then `G ≤ₛₘ H`. -/
theorem SmLE.of_retract (hGH : G ≤ H) (r : H →* H) (hr : ∀ x, (r x : U) ∈ G)
    (hr' : ∀ x : H, (x : U) ∈ G → r x = x) : G ≤ₛₘ H := by
  sorry

/-- If `B ≤ₜᵣ H`, then `N_H(B) = B`. -/
theorem TrLE.normalizer_eq (h : B ≤ₜᵣ H) : H ⊓ Subgroup.normalizer (B : Set U) = B := by
  sorry

/-- If `B ≤ₜᵣ H`, then `C_H(B) = Z(B)`. -/
theorem TrLE.centralizer_eq (h : B ≤ₜᵣ H) :
    H ⊓ Subgroup.centralizer (B : Set U) = B ⊓ Subgroup.centralizer (B : Set U) := by
  sorry

end Section2

section Section3

/-!
### Section 3 of the paper: preservation under amalgamated products

In the statements on amalgamated products, `G`, `L` and `K` are subgroups of a group `U` with
`⟨G, L⟩ = G *_K L`.
-/

open Cardinal Function Monoid Order

section

variable {U : Type u} [Group U] {G L K A : Subgroup U} {z : U}

/-- **Lemma 3.1** (`lem:first-edge`). Let `P = G *_K L` and let `X ⊆ G`. If `x ∈ P \ G` and `x⁻¹ X x ⊆ G`,
then `X ⊆ g⁻¹ K g` for some `g ∈ G`. -/
theorem lem_first_edge (h : IsAmalgam G L K) (X : Set U) (hX : X ⊆ G) (x : U) (hx : x ∈ G ⊔ L)
    (hxG : x ∉ G) (hconj : ∀ y ∈ X, x⁻¹ * y * x ∈ G) :
    ∃ g ∈ G, ∀ y ∈ X, ∃ k ∈ K, y = g⁻¹ * k * g := by
  sorry

/-- **Lemma 3.2** (`lem:abelian-amalgam`). Let `τ` be an infinite cardinal and let `P = G *_K L`. If every
abelian subgroup of `G` and of `L` has cardinality at most `τ`, then every abelian subgroup of `P` has
cardinality at most `τ`. -/
theorem lem_abelian_amalgam (τ : Cardinal.{u}) (hτ : ℵ₀ ≤ τ) (h : IsAmalgam G L K)
    (hG : ∀ D : Subgroup U, D ≤ G → IsMulCommutative D → #D ≤ τ)
    (hL : ∀ D : Subgroup U, D ≤ L → IsMulCommutative D → #D ≤ τ) :
    ∀ D : Subgroup U, D ≤ G ⊔ L → IsMulCommutative D → #D ≤ τ := by
  sorry

/-- **Proposition 3.3** (`prop:finite-amalgam`). Let `P = G *_K L`, where `K` and `L` are finitely generated.
Then (i) `G ≤ₛₘ P`; (ii) if `B ≤ G` is uncountable, `x ∈ P` and `B ^ x ≤ G`, then `x ∈ G`; (iii) if `C ⊆ G` is
non-small in `G`, then `C_P(C) ⊆ G`; (iv) if every abelian subgroup of `G` is countable, then every abelian
subgroup of `P` is countable. -/
theorem prop_finite_amalgam (h : IsAmalgam G L K) (hK : K.FG) (hL : L.FG) :
    G ≤ₛₘ G ⊔ L ∧
    (∀ B : Subgroup U, B ≤ G → ¬ Countable B → ∀ x ∈ G ⊔ L, (∀ b ∈ B, x⁻¹ * b * x ∈ G) → x ∈ G) ∧
    (∀ C : Set U, C ⊆ G → ¬ IsSmallIn C G → ∀ x ∈ G ⊔ L, (∀ c ∈ C, x * c = c * x) → x ∈ G) ∧
    ((∀ D : Subgroup U, D ≤ G → IsMulCommutative D → Countable D) →
      ∀ D : Subgroup U, D ≤ G ⊔ L → IsMulCommutative D → Countable D) := by
  sorry

/-- **Proposition 3.4** (`prop:small-amalgam`). Let `P = G *_K L`. If `B ≤ G` has cardinality greater than
`|K|`, every `x ∈ P` such that `B ^ x ≤ G` belongs to `G`. In particular: (i) if `B ≤ₜᵣ G`, then `B ≤ₜᵣ P`;
(ii) if `C_G(B) ⊆ R ≤ G`, then `C_P(B) ⊆ R`. -/
theorem prop_small_amalgam (h : IsAmalgam G L K) (B : Subgroup U) (hB : B ≤ G) (hcard : #K < #B) :
    (∀ x ∈ G ⊔ L, (∀ b ∈ B, x⁻¹ * b * x ∈ G) → x ∈ G) ∧
    (B ≤ₜᵣ G → B ≤ₜᵣ G ⊔ L) ∧
    ∀ R : Subgroup U, R ≤ G → G ⊓ Subgroup.centralizer B ≤ R →
      (G ⊔ L) ⊓ Subgroup.centralizer B ≤ R := by
  sorry

/-- The equality `G *_A (A × ⟨z⟩) = ⟨G, z | [z, a] = 1 for all a ∈ A⟩`, which precedes Proposition 3.5. If
`A ≤ G`, the subgroup `⟨G, z⟩` of `U` is a centralizer extension of `G` over `A` if and only if the normal
closure of the commutators `[t, a] = t⁻¹ a⁻¹ t a` with `a ∈ A` is the kernel of the homomorphism
`G ∗ ⟨t⟩ → U`, where `⟨t⟩` is an infinite cyclic group, which is the identity on `G` and maps `t` to `z`. -/
theorem centralizerExtension_presentation (hAG : A ≤ G) :
    IsCentralizerExtension G A z ↔
      (Coprod.lift G.subtype (zpowersHom U z)).ker = Subgroup.normalClosure
        {x | ∃ a : G, (a : U) ∈ A ∧
          x = (Coprod.inr (.ofAdd 1))⁻¹ * (Coprod.inl a)⁻¹ * Coprod.inr (.ofAdd 1) * Coprod.inl a} := by
  sorry

/-- **Proposition 3.5** (`prop:centralizer-extension`). Let `A ≤ G` be a free group and let
`P = G *_A (A × ⟨z⟩)` be a centralizer extension of `G` over `A`. Then (i) `G ≤ₛₘ P`; (ii) if `B ≤ G` is not
contained in `g⁻¹ A g` for any `g ∈ G`, then every `x ∈ P` such that `B ^ x ≤ G` belongs to `G`; (iii) if
`C ⊆ G` is abelian and non-small in `G`, then `C_P(C) ⊆ G`; (iv) if every abelian subgroup of `G` is
countable, then every abelian subgroup of `P` is countable. -/
theorem prop_centralizer_extension (h : IsCentralizerExtension G A z) (hA : IsFreeGroup A) :
    G ≤ₛₘ G ⊔ Subgroup.zpowers z ∧
    (∀ B : Subgroup U, B ≤ G → (∀ g ∈ G, ¬ ∀ b ∈ B, ∃ a ∈ A, b = g⁻¹ * a * g) →
      ∀ x ∈ G ⊔ Subgroup.zpowers z, (∀ b ∈ B, x⁻¹ * b * x ∈ G) → x ∈ G) ∧
    (∀ C : Set U, C ⊆ G → (∀ x ∈ C, ∀ y ∈ C, x * y = y * x) → ¬ IsSmallIn C G →
      ∀ x ∈ G ⊔ Subgroup.zpowers z, (∀ c ∈ C, x * c = c * x) → x ∈ G) ∧
    ((∀ D : Subgroup U, D ≤ G → IsMulCommutative D → Countable D) →
      ∀ D : Subgroup U, D ≤ G ⊔ Subgroup.zpowers z → IsMulCommutative D → Countable D) := by
  sorry

/-- **Lemma 3.6** (`lem:limit-abelian`). Let `δ` be a limit ordinal and let `(G α)_{α < δ}` be a continuous
increasing chain. Assume that (i) every abelian subgroup of every `G α` is countable; (ii) if `C ⊆ G α` is
abelian and non-small in `G α`, then `C_{G β}(C) ⊆ G α` for every `β` with `α < β < δ`. Then every abelian
subgroup of the union is countable. -/
theorem lem_limit_abelian (δ : Ordinal.{u}) (hδ : IsSuccLimit δ) (G : Ordinal.{u} → Subgroup U)
    (hG : IsContinuousChain δ G)
    (hab : ∀ α < δ, ∀ D : Subgroup U, D ≤ G α → IsMulCommutative D → Countable D)
    (hcen : ∀ α β, α < β → β < δ → ∀ C : Set U, C ⊆ G α → (∀ x ∈ C, ∀ y ∈ C, x * y = y * x) →
      ¬ IsSmallIn C (G α) → ∀ x ∈ G β, (∀ c ∈ C, x * c = c * x) → x ∈ G α) :
    ∀ D : Subgroup U, D ≤ chainUnion δ G → IsMulCommutative D → Countable D := by
  sorry

end

/-- **Lemma 3.7** (`lem:ec-extension`). Let `χ > ℵ₀` and let `G` be a group of cardinality `χ` whose abelian
subgroups are countable. Let `(H i)` and `(B j)` be families of subgroups of `G` of cardinality
`χ`. Assume that `H i ≤ₜᵣ G` for every `i` and that `C_G(B j) ⊆ R j ≤ G` for every `j`. Then there is an
existentially closed group `E ≥ G` of cardinality `χ`, with `|E \ G| = χ`, such that (i) `G ≤ₛₘ E`;
(ii) `H i ≤ₜᵣ E` for every `i`; (iii) `C_E(B j) ⊆ R j` for every `j`; (iv) every abelian subgroup of `E` is
countable; (v) if `C ⊆ G` is abelian and non-small in `G`, then `C_E(C) = C_G(C)`. Moreover, `E` contains a
subgroup of the form `G ∗ F`, where `F` is a free group of rank `χ`. -/
theorem lem_ec_extension (χ : Cardinal.{u}) (hχ : ℵ₀ < χ) (G : Type u) [Group G] (hG : #G = χ)
    (hab : ∀ D : Subgroup G, IsMulCommutative D → Countable D) {I J : Type u}
    (H : I → Subgroup G) (B R : J → Subgroup G) (hHc : ∀ i, #(H i) = χ) (hBc : ∀ j, #(B j) = χ)
    (hH : ∀ i, H i ≤ₜᵣ ⊤) (hR : ∀ j, Subgroup.centralizer (B j) ≤ R j) :
    ∃ (E : Type u) (_ : Group E) (e : G →* E), Injective e ∧ IsExistentiallyClosed E ∧ #E = χ ∧
      #((e.range : Set E)ᶜ : Set E) = χ ∧
      e.range ≤ₛₘ ⊤ ∧
      (∀ i, (H i).map e ≤ₜᵣ ⊤) ∧
      (∀ j, Subgroup.centralizer ((B j).map e) ≤ (R j).map e) ∧
      (∀ D : Subgroup E, IsMulCommutative D → Countable D) ∧
      (∀ C : Set G, (∀ x ∈ C, ∀ y ∈ C, x * y = y * x) → ¬ IsSmallIn C ⊤ →
        Subgroup.centralizer (e '' C) = (Subgroup.centralizer C).map e) ∧
      ∃ F : Subgroup E, IsFreeOfRank F χ ∧ IsAmalgam e.range F ⊥ := by
  sorry

end Section3

section Section4

/-!
### Section 4 of the paper: separating non-inner automorphisms
-/

open Cardinal Function

/-- The observation after Definition 4.1: if `H` has the `χ`-free extension property and `K ≤ H` has
cardinality less than `χ`, then the elements of `H` which are free over `K` generate `H`. -/
theorem def_FR_remark {U : Type u} [Group U] (χ : Cardinal.{u}) (H K : Subgroup U)
    (hH : FreeExtensionProperty χ H) (hK : K ≤ H) (hKc : #K < χ) :
    Subgroup.closure {c : U | c ∈ H ∧ FreeOver K c} = H := by
  sorry

/-- **Lemma 4.2** (`lem:pair-normal-form`). Let `A` be a group and let `G = A ∗ F(c, d)`. Suppose that
`u ∈ (A ∗ ⟨c⟩) \ A` and `v ∈ (A ∗ ⟨d⟩) \ A` satisfy `u v ∈ A ∗ ⟨c d⟩` and `v u ∈ A ∗ ⟨d c⟩`. Then there exist
`p, q ∈ A` such that `u = p c q` and `v = q⁻¹ d p⁻¹`. -/
theorem lem_pair_normal_form (A : Type u) [Group A]
    (ι : A →* Monoid.Coprod A (FreeGroup (Fin 2))) (hι : ι = Monoid.Coprod.inl)
    (c d : Monoid.Coprod A (FreeGroup (Fin 2)))
    (hc : c = Monoid.Coprod.inr (FreeGroup.of 0)) (hd : d = Monoid.Coprod.inr (FreeGroup.of 1))
    (u v : Monoid.Coprod A (FreeGroup (Fin 2)))
    (hu : u ∈ ι.range ⊔ Subgroup.zpowers c) (huA : u ∉ ι.range)
    (hv : v ∈ ι.range ⊔ Subgroup.zpowers d) (hvA : v ∉ ι.range)
    (huv : u * v ∈ ι.range ⊔ Subgroup.zpowers (c * d))
    (hvu : v * u ∈ ι.range ⊔ Subgroup.zpowers (d * c)) :
    ∃ p q : A, u = ι p * c * ι q ∧ v = (ι q)⁻¹ * d * (ι p)⁻¹ := by
  sorry

section

variable {U : Type u} [Group U]

/-- **Lemma 4.3** (`lem:generic-escape`). Let `χ > ℵ₀` and let `H ≤ G` be such that `H ≤ₜᵣ G` and `H` has the
`χ`-free extension property. Let `f ∈ Aut(H)` be non-inner, let `A ≤ K ≤ H` with `|K| < χ`, and let `g ∈ G`.
Then there is an element `c ∈ H` of infinite order such that `⟨K, c⟩ = K ∗ ⟨c⟩` and
`g⁻¹ f(c) g ∉ A ∗ ⟨c⟩`. -/
theorem lem_generic_escape (χ : Cardinal.{u}) (hχ : ℵ₀ < χ) (H G : Subgroup U) (htr : H ≤ₜᵣ G)
    (hH : FreeExtensionProperty χ H) (f : MulAut H) (hf : ¬ IsInner f) (A K : Subgroup U)
    (hAK : A ≤ K) (hKH : K ≤ H) (hK : #K < χ) (g : U) (hg : g ∈ G) :
    ∃ c : H, FreeOver K (c : U) ∧ g⁻¹ * (f c : U) * g ∉ A ⊔ Subgroup.zpowers (c : U) := by
  sorry

/-- **Lemma 4.4** (`lem:separation`). Let `χ > ℵ₀` and let `H ≤ G` be groups of cardinality `χ`.
Assume that `H ≤ₜᵣ G` and that `H` has the `χ`-free extension property. Let `f ∈ Aut(H)` be non-inner, and let
`(B j)` be a family of at most `χ` subgroups of `G`, each of cardinality `χ`. Then there is a subgroup
`A ≤ H`, free of rank `χ`, such that (i) `C_G(f(A)) ⊆ H`; (ii) `g⁻¹ f(A) g ≰ A` for every `g ∈ G`;
(iii) `g⁻¹ (B j) g ≰ A` for every `j` and every `g ∈ G`. -/
theorem lem_separation (χ : Cardinal.{u}) (hχ : ℵ₀ < χ) (H G : Subgroup U) (hG : #G = χ)
    (htr : H ≤ₜᵣ G) (hH : FreeExtensionProperty χ H) (f : MulAut H) (hf : ¬ IsInner f) {J : Type u}
    (hJ : #J ≤ χ) (B : J → Subgroup U) (_hB : ∀ j, B j ≤ G) (hBc : ∀ j, #(B j) = χ) :
    ∃ A : Subgroup H, IsFreeOfRank A χ ∧
      G ⊓ Subgroup.centralizer (autImage f A) ≤ H ∧
      (∀ g ∈ G, ¬ ∀ a ∈ autImage f A, g⁻¹ * a * g ∈ A.map H.subtype) ∧
      ∀ j, ∀ g ∈ G, ¬ ∀ b ∈ B j, g⁻¹ * b * g ∈ A.map H.subtype := by
  sorry

/-- **Lemma 4.6** (`lem:rigid-family`). Let `χ > ℵ₀` and let `H ≤ G` be groups of cardinality `χ`,
where `H` has the `χ`-free extension property. Let `(B j)` be a family of at most `χ` subgroups of `G`, each
of cardinality `χ`. Then there exist five free subgroups `D₁, …, D₅` of `H` such that `(B j) ^ g ≰ D i` for
all `j`, `g ∈ G` and `i`, and the only automorphism `f` of `H` satisfying `f(D i) = D i` for every `i` is the
identity. -/
theorem lem_rigid_family (χ : Cardinal.{u}) (hχ : ℵ₀ < χ) (H G : Subgroup U) (hG : #G = χ)
    (_hHG : H ≤ G) (hH : FreeExtensionProperty χ H) {J : Type u} (hJ : #J ≤ χ) (B : J → Subgroup U)
    (_hB : ∀ j, B j ≤ G) (hBc : ∀ j, #(B j) = χ) :
    ∃ D : Fin 5 → Subgroup H, (∀ i, IsFreeGroup (D i)) ∧
      (∀ i j, ∀ g ∈ G, ¬ ∀ b ∈ B j, g⁻¹ * b * g ∈ (D i).map H.subtype) ∧
      ∀ f : MulAut H, (∀ i, (D i).map f.toMonoidHom = D i) → f = 1 := by
  sorry

end

/-- **Proposition 4.5** (`prop:automorphism-extension`). Let `χ > ℵ₀` and let `H ≤ G` be groups of
cardinality `χ`. Assume that `H ≤ₜᵣ G` and that `H` has the `χ`-free extension property. Let `f ∈ Aut(H)` be
non-inner, and let `(B j)` be a family of at most `χ` subgroups of `G`, each of cardinality `χ`. Then there
are a free subgroup `A ≤ H` of rank `χ`, an element `z` of infinite order and an extension
`P = G *_A (A × ⟨z⟩)` such that: (i) `G ≤ₛₘ P`; (ii) every abelian subgroup of `P` is countable, provided the
same is true in `G`; (iii) `C_P(f(A)) ⊆ H`; (iv) for every `j`: (a) if `B j ≤ₜᵣ G`, then `B j ≤ₜᵣ P`; (b) if
`C_G(B j) ⊆ R ≤ G`, then `C_P(B j) ⊆ R`; (v) if `C ⊆ G` is abelian and non-small in `G`, then
`C_P(C) = C_G(C)`. -/
theorem prop_automorphism_extension (χ : Cardinal.{u}) (hχ : ℵ₀ < χ) (G : Type u) [Group G]
    (hG : #G = χ) (H : Subgroup G) (htr : H ≤ₜᵣ ⊤) (hH : FreeExtensionProperty χ H) (f : MulAut H)
    (hf : ¬ IsInner f) {J : Type u} (hJ : #J ≤ χ) (B : J → Subgroup G) (hBc : ∀ j, #(B j) = χ) :
    ∃ A : Subgroup H, IsFreeOfRank A χ ∧
      ∃ (P : Type u) (_ : Group P) (e : G →* P) (z : P), Injective e ∧
        IsCentralizerExtension e.range ((A.map H.subtype).map e) z ∧
        e.range ⊔ Subgroup.zpowers z = ⊤ ∧
        e.range ≤ₛₘ ⊤ ∧
        ((∀ D : Subgroup G, IsMulCommutative D → Countable D) →
          ∀ D : Subgroup P, IsMulCommutative D → Countable D) ∧
        Subgroup.centralizer ((autImage f A).map e) ≤ H.map e ∧
        (∀ j, (B j ≤ₜᵣ ⊤ → (B j).map e ≤ₜᵣ ⊤) ∧
          ∀ R : Subgroup G, Subgroup.centralizer (B j) ≤ R →
            Subgroup.centralizer ((B j).map e) ≤ R.map e) ∧
        ∀ C : Set G, (∀ x ∈ C, ∀ y ∈ C, x * y = y * x) → ¬ IsSmallIn C ⊤ →
          Subgroup.centralizer (e '' C) = (Subgroup.centralizer C).map e := by
  sorry

/-- The assertion at the beginning of Section 4, deduced from Proposition 4.5: under the hypotheses of this
proposition, `G` has an extension `P` such that the non-inner automorphism `f` of `H` does not extend to an
automorphism of `P`. -/
theorem exists_extension_not_extends (χ : Cardinal.{u}) (hχ : ℵ₀ < χ) (G : Type u) [Group G] (hG : #G = χ)
    (H : Subgroup G) (htr : H ≤ₜᵣ ⊤) (hH : FreeExtensionProperty χ H) (f : MulAut H) (hf : ¬ IsInner f) :
    ∃ (P : Type u) (_ : Group P) (e : G →* P), Injective e ∧
      ∀ F : MulAut P, ¬ ∀ h : H, F (e h) = e (f h) := by
  sorry

/-- **Proposition 4.7** (`prop:rigid-extension`). Let `χ > ℵ₀` and let `H ≤ G` be groups of
cardinality `χ`, where `H` has the `χ`-free extension property. Let `(B j)` be a family of at most `χ`
subgroups of `G`, each of cardinality `χ`. Then there is a group `E ≥ G` of cardinality `χ` containing five
elements `z₁, …, z₅` such that the only automorphism `f` of `H` satisfying `f(C_H(z i)) = C_H(z i)` for every
`i` is the identity. Moreover: (i) `G ≤ₛₘ E`; (ii) every abelian subgroup of `E` is countable, provided the
same is true in `G`; (iii) if `C ⊆ G` is abelian and non-small in `G`, then `C_E(C) = C_G(C)`; (iv) if
`x ∈ E` and `(B j) ^ x ≤ G` for some `j`, then `x ∈ G`. In particular, if `B j ≤ₜᵣ G`, then `B j ≤ₜᵣ E`, and
if `C_G(B j) ⊆ R ≤ G`, then `C_E(B j) ⊆ R`. -/
theorem prop_rigid_extension (χ : Cardinal.{u}) (hχ : ℵ₀ < χ) (G : Type u) [Group G] (hG : #G = χ)
    (H : Subgroup G) (hH : FreeExtensionProperty χ H) {J : Type u} (hJ : #J ≤ χ)
    (B : J → Subgroup G) (hBc : ∀ j, #(B j) = χ) :
    ∃ (E : Type u) (_ : Group E) (e : G →* E) (z : Fin 5 → E), Injective e ∧ #E = χ ∧
      (∀ f : MulAut H,
        (∀ i, ((Subgroup.centralizer {z i}).comap (e.comp H.subtype)).map f.toMonoidHom =
          (Subgroup.centralizer {z i}).comap (e.comp H.subtype)) → f = 1) ∧
      e.range ≤ₛₘ ⊤ ∧
      ((∀ D : Subgroup G, IsMulCommutative D → Countable D) →
        ∀ D : Subgroup E, IsMulCommutative D → Countable D) ∧
      (∀ C : Set G, (∀ x ∈ C, ∀ y ∈ C, x * y = y * x) → ¬ IsSmallIn C ⊤ →
        Subgroup.centralizer (e '' C) = (Subgroup.centralizer C).map e) ∧
      (∀ x : E, ∀ j, (∀ b ∈ B j, x⁻¹ * e b * x ∈ e.range) → x ∈ e.range) ∧
      ∀ j, (B j ≤ₜᵣ ⊤ → (B j).map e ≤ₜᵣ ⊤) ∧
        ∀ R : Subgroup G, Subgroup.centralizer (B j) ≤ R →
          Subgroup.centralizer ((B j).map e) ≤ R.map e := by
  sorry

/-! ### The five elements determine the automorphisms -/

/-- **The five elements** of the abstract and of the introduction. Let `H ≤ G` be groups of cardinality `χ >
ℵ₀`, where `H` has the `χ`-free extension property. Then there is a group `E ≥ G` of cardinality `χ`
containing five elements `z₁, …, z₅` such that, in every overgroup `W` of `E`, two automorphisms which leave
`H` invariant and coincide on `z₁, …, z₅` coincide on `H`. -/
theorem rigid_extension_determines (χ : Cardinal.{u}) (hχ : ℵ₀ < χ) (G : Type u) [Group G] (hG : #G = χ)
    (H : Subgroup G) (hH : FreeExtensionProperty χ H) :
    ∃ (E : Type u) (_ : Group E) (e : G →* E) (z : Fin 5 → E), Injective e ∧ #E = χ ∧
      ∀ (W : Type v) [Group W] (j : E →* W), Injective j → ∀ F F' : MulAut W,
        (H.map (j.comp e)).map F.toMonoidHom = H.map (j.comp e) →
        (H.map (j.comp e)).map F'.toMonoidHom = H.map (j.comp e) →
        (∀ i, F (j (z i)) = F' (j (z i))) → ∀ h ∈ H, F (j (e h)) = F' (j (e h)) := by
  sorry

end Section4

section Section5

/-!
### Section 5 of the paper: a criterion for completeness

Lemmas 5.1 and 5.2, Proposition 5.3, and the assertions on the assignment of the 5-tuples to the stages of the
construction which precede Proposition 5.3.
-/

open Cardinal Function Order

variable {U : Type u} [Group U]

/-- **Lemma 5.1** (`lem:free-extension-chain`). Let `χ ≥ ℵ₀` be regular, put `λ = χ⁺` and let
`(G α)_{α < λ}` be a continuous increasing chain of groups of cardinality `χ`. Suppose that for every `α < λ`
there is an element `t α ∈ G (α + 1)` of infinite order such that `⟨G α, t α⟩ = G α ∗ ⟨t α⟩`. If `γ < λ` has
cofinality `χ`, then `G γ` has the `χ`-free extension property. -/
theorem lem_free_extension_chain (χ : Cardinal.{u}) (hχ : χ.IsRegular) (G : Ordinal.{u} → Subgroup U)
    (hG : IsContinuousChain (succ χ).ord G) (hcard : ∀ α < (succ χ).ord, #(G α) = χ)
    (ht : ∀ α < (succ χ).ord, ∃ t ∈ G (α + 1), FreeOver (G α) t)
    (γ : Ordinal.{u}) (hγ : γ < (succ χ).ord) (hcof : γ.cof = χ) :
    FreeExtensionProperty χ (G γ) := by
  sorry

/-- **Lemma 5.2** (`lem:bk`). Let `χ ≥ ℵ₀`, put `λ = χ⁺`, let `R` be a set of cardinality at most `λ`, and
let `γ : R → λ` be a map. Then there exists an injective map `s : R → λ` such that `s r > γ r` for every `r`.
(For a finite `χ` this is false.) -/
theorem lem_bk (χ : Cardinal.{u}) (hχ : ℵ₀ ≤ χ) (R : Type u) (hR : #R ≤ succ χ)
    (γ : R → Set.Iio (succ χ).ord) :
    ∃ s : R → Set.Iio (succ χ).ord, Injective s ∧ ∀ r, γ r < s r := by
  sorry

/-! ### The assertions which precede Proposition 5.3 -/

/-- The assignment of the pairs `(γ, w)` to the stages. Let `χ` be infinite, put `λ = χ⁺`, and let
`(X α)_{α < λ}` be an increasing family of sets of cardinality at most `λ`. The pairs `(γ, w)`, where `γ < λ`
and `w` is a 5-tuple of elements of `⋃ X α`, can be assigned to distinct stages, in such a way that the stage
`α` assigned to `(γ, w)` satisfies `α > γ`, and all the entries of `w` belong to `X α`. -/
theorem sec5_exists_stage (χ : Cardinal.{u}) (hχ : ℵ₀ ≤ χ) {T : Type u} (X : Ordinal.{u} → Set T)
    (hX : ∀ β α, β ≤ α → α < (succ χ).ord → X β ⊆ X α) (hcard : ∀ α < (succ χ).ord, #(X α) ≤ succ χ) :
    ∃ s : Set.Iio (succ χ).ord × (Fin 5 → (⋃ α < (succ χ).ord, X α : Set T)) → Set.Iio (succ χ).ord,
      Injective s ∧ ∀ γ w, γ < s (γ, w) ∧ ∀ i, (w i : T) ∈ X (s (γ, w)) := by
  sorry

/-- Let the elements `z₁, …, z₅` be as in Proposition 4.7: the identity is the only automorphism of `H` which
leaves the subgroups `C_H(z i)` invariant. Then for all `w₁, …, w₅` there is at most one automorphism `f` of
`H` such that `f(C_H(z i)) = C_H(w i)` for `i = 1, …, 5`. -/
theorem sec5_automorphism_unique {H : Subgroup U} {z w : Fin 5 → U}
    (hz : ∀ f : MulAut H, (∀ i, ((Subgroup.centralizer {z i}).subgroupOf H).map f.toMonoidHom =
      (Subgroup.centralizer {z i}).subgroupOf H) → f = 1) {f₁ f₂ : MulAut H}
    (h₁ : ∀ i, ((Subgroup.centralizer {z i}).subgroupOf H).map f₁.toMonoidHom =
      (Subgroup.centralizer {w i}).subgroupOf H)
    (h₂ : ∀ i, ((Subgroup.centralizer {z i}).subgroupOf H).map f₂.toMonoidHom =
      (Subgroup.centralizer {w i}).subgroupOf H) : f₁ = f₂ := by
  sorry

/-- Let `F` be an automorphism of a group which leaves a subgroup `H` invariant, and let `f` be its
restriction to `H`. Then `f(C_H(z)) = C_H(F(z))` for every element `z` of the group. In particular `f`
satisfies the conditions of the preceding theorem for `w i = F(z i)`. -/
theorem sec5_restriction {H : Subgroup U} (F : MulAut U) (f : MulAut H) (hf : ∀ x : H, (f x : U) = F x)
    (z : U) : ((Subgroup.centralizer {z}).subgroupOf H).map f.toMonoidHom =
      (Subgroup.centralizer {F z}).subgroupOf H := by
  sorry

/-! ### The criterion -/

/-- **Proposition 5.3** (`prop:completeness-criterion`). Let `χ ≥ ℵ₀` be regular, put `λ = χ⁺` and
`S = {γ < λ : cf(γ) = χ}`, and let `(G α)_{α < λ}` be a continuous increasing chain such that
(i) `|G α| = χ` and `Z(G α) = 1` for every `α < λ`; (ii) `G β ≤ₜᵣ G α` whenever `β < α < λ`; (iii) for every
`γ ∈ S` and every non-inner `f ∈ Aut(G γ)` which extends to an automorphism of `G = ⋃ G α`, there are
`A ≤ G γ` and `z ∈ G \ G γ` such that `[z, A] = 1` and `C_G(f(A)) ⊆ G γ`. Then `G` is complete. -/
theorem prop_completeness_criterion (χ : Cardinal.{u}) (hχ : χ.IsRegular)
    (G : Ordinal.{u} → Subgroup U) (hG : IsContinuousChain (succ χ).ord G)
    (hcard : ∀ α < (succ χ).ord, #(G α) = χ)
    (hcenter : ∀ α < (succ χ).ord, Subgroup.center (G α) = ⊥)
    (htr : ∀ β α, β < α → α < (succ χ).ord → G β ≤ₜᵣ G α)
    (hkill : ∀ γ < (succ χ).ord, γ.cof = χ → ∀ f : MulAut (G γ), ¬ IsInner f →
      (∃ F : MulAut (chainUnion (succ χ).ord G), ∀ (x : G γ) (y : chainUnion (succ χ).ord G),
        (y : U) = x → (F y : U) = f x) →
      ∃ A : Subgroup (G γ), ∃ z ∈ chainUnion (succ χ).ord G, z ∉ G γ ∧
        (∀ a ∈ A, z * a = a * z) ∧
        chainUnion (succ χ).ord G ⊓ Subgroup.centralizer (autImage f A) ≤ G γ) :
    IsCompleteGroup (chainUnion (succ χ).ord G) := by
  sorry

end Section5

section Main

/-!
### The main theorems of the paper and their corollaries
-/

open Cardinal Function Order

universe v' w'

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
  sorry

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
  sorry

/-- In Corollary 1.2 the group `M` is the same for the groups `G` of all universes: if an existentially closed
group `M` satisfies the conclusion for the groups `G` of one universe, it satisfies it for those of every
universe. -/
theorem cor_shelah_type_universe {M : Type u} [Group M] (hM : IsExistentiallyClosed M)
    (h : ∀ (G : Type v) [Group G], IsExistentiallyClosed G → ContainsAllFG G → InfEquiv.{u, v, w} M G)
    (G : Type v') [Group G] (hG : IsExistentiallyClosed G) (hGall : ContainsAllFG G) :
    InfEquiv.{u, v', w'} M G := by
  sorry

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
  sorry

/-- In a `κ`-existentially closed group every maximal abelian subgroup has cardinality at least `κ`: the value
`κ` of Theorem 1.3 is the smallest possible one (Section 7). -/
theorem sec7_le_card_of_maximal (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (G : Type u) [Group G]
    (hG : IsKappaExistentiallyClosed κ G) (A : Subgroup G)
    (hA : Maximal (fun A : Subgroup G => IsMulCommutative A) A) : κ ≤ #A := by
  sorry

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
  sorry

/-- **Corollary 1.5** (`cor:aleph-two`). There is a complete `ℵ₁`-existentially closed group of cardinality
`ℵ₂` if and only if `2 ^ ℵ₀ ≤ ℵ₂`. -/
theorem cor_aleph_two :
    ExistsCompleteKappaEC.{u} ℵ₁ (ℵ_ 2) ↔ (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) ≤ ℵ_ 2 := by
  sorry

end Main

section Introduction

/-!
### The assertions of the introduction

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

/-! ### The equivalence `≡_{∞ω}` -/

/-- As a consequence of Karp's theorem, two groups `G` and `H` such that `G ≡_{∞ω} H` have the same countable
subgroups up to isomorphism. -/
theorem intro_countable_subgroups (G : Type u) [Group G] (H : Type v) [Group H]
    (h : InfEquiv.{u, v, max u v w} G H) (C : Type) [Group C] [Countable C] :
    (∃ j : C →* G, Injective j) ↔ ∃ j : C →* H, Injective j := by
  sorry

/-- The theorem of Macintyre and Fischer: two existentially closed groups `G` and `H` satisfy `G ≡_{∞ω} H` if
and only if they have the same finitely generated subgroups up to isomorphism. -/
theorem intro_infEquiv_iff (G : Type u) [Group G] (H : Type v) [Group H] (hG : IsExistentiallyClosed G)
    (hH : IsExistentiallyClosed H) :
    InfEquiv.{u, v, w} G H ↔ ∀ (F : Type) [Group F] [Group.FG F],
      (∃ j : F →* G, Injective j) ↔ ∃ j : F →* H, Injective j := by
  sorry

/-! ### Two theorems from the literature -/

/-- Let `κ` and `χ` be infinite cardinals. There is a `κ`-existentially closed group of cardinality `χ` if and
only if `χ ^< κ = χ`. -/
theorem intro_exists_iff (κ χ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (hχ : ℵ₀ ≤ χ) :
    (∃ (G : Type u) (_ : Group G), IsKappaExistentiallyClosed κ G ∧ #G = χ) ↔ χ ^< κ = χ := by
  sorry

/-- If `κ` is regular and `G` is a `κ`-existentially closed group of cardinality `κ`, then
`|Aut G| = 2 ^ κ`. -/
theorem intro_mk_mulAut (κ : Cardinal.{u}) (hκ : κ.IsRegular) (G : Type u) [Group G]
    (hG : IsKappaExistentiallyClosed κ G) (hGc : #G = κ) : #(MulAut G) = 2 ^ κ := by
  sorry

/-! ### Groups whose abelian subgroups are countable -/

/-- If every subgroup of uncountable regular cardinality of a group `G` contains a free subgroup of the same
cardinality, then all the abelian subgroups of `G` are countable. -/
theorem intro_countable_of_free (G : Type u) [Group G]
    (h : ∀ S : Subgroup G, ℵ₀ < #S → (#S).IsRegular →
      ∃ F : Subgroup G, F ≤ S ∧ IsFreeGroup F ∧ #F = #S)
    (A : Subgroup G) (hA : IsMulCommutative A) : Countable A := by
  sorry

/-- For every uncountable cardinal `χ` there is an existentially closed group of cardinality `χ` whose abelian
subgroups are all countable. -/
theorem intro_countable_abelian (χ : Cardinal.{u}) (hχ : ℵ₀ < χ) :
    ∃ (E : Type u) (_ : Group E), IsExistentiallyClosed E ∧ #E = χ ∧
      ∀ A : Subgroup E, IsMulCommutative A → Countable A := by
  sorry

/-! ### Complete groups -/

/-- The case `θ = κ` of Theorem 1.3: if `κ` is an uncountable regular cardinal and `(κ⁺) ^< κ = κ⁺`, there is
a complete `κ`-existentially closed group of cardinality `κ⁺`. -/
theorem intro_succ (κ : Cardinal.{u}) (hκ : ℵ₀ < κ) (hreg : κ.IsRegular) (h : (succ κ) ^< κ = succ κ) :
    ExistsCompleteKappaEC κ (succ κ) := by
  sorry

/-- Completeness determines the entire automorphism group, not just its cardinality: a complete group `G` is
isomorphic to `Aut(G)`. -/
theorem intro_mulAut (G : Type u) [Group G] (hG : IsCompleteGroup G) : Nonempty (G ≃* MulAut G) := by
  sorry

/-! ### Cardinal arithmetic -/

/-- The facts of cardinal arithmetic on which Corollary 1.4 depends. Let `κ` be an uncountable cardinal. If
`ρ = 2 ^ κ`, or if `κ` is regular and `ρ = 2 ^< κ`, then `ρ ^< κ = ρ`. If `σ ≥ κ` and `σ ^< κ = σ`, then
`(σ⁺) ^< κ = σ⁺`. If `κ` is regular and `κ ^< κ = κ`, then `2 ^< κ = κ`. -/
theorem intro_cardinal_arithmetic (κ : Cardinal.{u}) (hκ : ℵ₀ < κ) :
    ((2 : Cardinal.{u}) ^ κ) ^< κ = 2 ^ κ ∧
    (κ.IsRegular → ((2 : Cardinal.{u}) ^< κ) ^< κ = 2 ^< κ) ∧
    (∀ σ : Cardinal.{u}, κ ≤ σ → σ ^< κ = σ → (succ σ) ^< κ = succ σ) ∧
    (κ.IsRegular → κ ^< κ = κ → (2 : Cardinal.{u}) ^< κ = κ) := by
  sorry

/-- The computation in the proof of Corollary 1.5: `ℵ₂ ^< ℵ₁ = ℵ₂ ^ ℵ₀ = max(ℵ₂, 2 ^ ℵ₀)`. -/
theorem intro_aleph_two_powerlt :
    (ℵ_ 2 : Cardinal.{u}) ^< ℵ₁ = ℵ_ 2 ^ (ℵ₀ : Cardinal.{u}) ∧
      (ℵ_ 2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) = max (ℵ_ 2) (2 ^ (ℵ₀ : Cardinal.{u})) := by
  sorry

/-! ### Lower bounds for the cardinality -/

/-- Every `κ`-existentially closed group has cardinality at least `2 ^< κ`. -/
theorem intro_lower_bound (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (G : Type u) [Group G]
    (hG : IsKappaExistentiallyClosed κ G) : (2 : Cardinal.{u}) ^< κ ≤ #G := by
  sorry

/-- If `κ` is singular and `λ` is the cardinality of a `κ`-existentially closed group, then `λ ^ κ = λ`, and
hence `λ ≥ 2 ^ κ`. -/
theorem intro_lower_bound_singular (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) (hs : ¬ κ.IsRegular) (G : Type u)
    [Group G] (hG : IsKappaExistentiallyClosed κ G) : #G ^ κ = #G ∧ (2 : Cardinal.{u}) ^ κ ≤ #G := by
  sorry

/-- Corollary 1.4 is optimal in the sense that it gives a cardinality within two cardinal successors of the
lower bound `ρ`, which is `2 ^< κ` if `κ` is regular and `2 ^ κ` if `κ` is singular. -/
theorem intro_optimal (κ ρ : Cardinal.{u}) (hκ : ℵ₀ < κ) (hreg : κ.IsRegular → ρ = 2 ^< κ)
    (hsing : ¬ κ.IsRegular → ρ = 2 ^ κ) :
    (∀ (G : Type u) [Group G], IsKappaExistentiallyClosed κ G → ρ ≤ #G) ∧
      ExistsCompleteKappaEC κ (succ (succ ρ)) := by
  sorry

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
  sorry

/-! ### Groups of cardinality `ℵ₁` and `ℵ₂` -/

/-- An `ℵ₁`-existentially closed group has cardinality at least `2 ^ ℵ₀ ≥ ℵ₁`. -/
theorem intro_continuum_le (G : Type u) [Group G] (hG : IsKappaExistentiallyClosed ℵ₁ G) :
    (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) ≤ #G ∧ ℵ₁ ≤ (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) := by
  sorry

/-- An `ℵ₁`-existentially closed group of cardinality `ℵ₁` exists exactly under the continuum hypothesis. It
has `2 ^ ℵ₁` automorphisms, and is not complete. -/
theorem intro_aleph_one :
    ((∃ (G : Type u) (_ : Group G), IsKappaExistentiallyClosed ℵ₁ G ∧ #G = ℵ₁) ↔
      (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) = ℵ₁) ∧
    ∀ (G : Type u) [Group G], IsKappaExistentiallyClosed ℵ₁ G → #G = ℵ₁ →
      #(MulAut G) = 2 ^ (ℵ₁ : Cardinal.{u}) ∧ ¬ IsCompleteGroup G := by
  sorry

/-- A complete `ℵ₁`-existentially closed group has cardinality at least `ℵ₂`. -/
theorem intro_aleph_two_le (G : Type u) [Group G] (hG : IsKappaExistentiallyClosed ℵ₁ G)
    (hc : IsCompleteGroup G) : ℵ_ 2 ≤ #G := by
  sorry

/-- `ℵ₂` is the least cardinality of a complete `ℵ₁`-existentially closed group if and only if `2 ^ ℵ₀ ≤ ℵ₂`,
that is, if and only if there is such a group of cardinality `ℵ₂` (Corollary 1.5). -/
theorem intro_aleph_two_isLeast :
    IsLeast {μ : Cardinal.{u} | ExistsCompleteKappaEC ℵ₁ μ} (ℵ_ 2) ↔
      (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) ≤ ℵ_ 2 := by
  sorry

/-- There is an `ℵ₁`-existentially closed group of cardinality `ℵ₂` if and only if `2 ^ ℵ₀ ≤ ℵ₂`: the same
condition which characterizes the existence of a complete one (Corollary 1.5). -/
theorem intro_aleph_two :
    (∃ (G : Type u) (_ : Group G), IsKappaExistentiallyClosed ℵ₁ G ∧ #G = ℵ_ 2) ↔
      (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) ≤ ℵ_ 2 := by
  sorry

/-- If `2 ^ ℵ₀ = ℵ₂`, then there are complete `ℵ₁`-existentially closed groups of cardinality `ℵ₂`, although
there is no `ℵ₁`-existentially closed group of cardinality `ℵ₁`. -/
theorem intro_continuum_eq_aleph_two (h : (2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) = ℵ_ 2) :
    ExistsCompleteKappaEC.{u} ℵ₁ (ℵ_ 2) ∧
      ¬ ∃ (G : Type u) (_ : Group G), IsKappaExistentiallyClosed ℵ₁ G ∧ #G = ℵ₁ := by
  sorry

/-! ### The case `κ = ℵ₀` -/

/-- For `κ = ℵ₀`, the existence of a complete `κ`-existentially closed group of cardinality `θ⁺`, for every
uncountable regular `θ`, follows from Theorem 1.1. -/
theorem intro_aleph0 (θ : Cardinal.{u}) (hθ : ℵ₀ < θ) (hreg : θ.IsRegular) :
    ExistsCompleteKappaEC ℵ₀ (succ θ) := by
  sorry

end Introduction

end ECGroups
