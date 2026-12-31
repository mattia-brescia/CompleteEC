/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups.Prelude

/-!
# Definitions

This file contains every definition which occurs in the statements of the results of

> M. Brescia, *Complete existentially closed groups at successor cardinals* (arXiv:2612.00501).

Conventions.

* Groups live in `Type u`; cardinals and ordinals are those of the same universe. Where a statement compares a
  group with all the groups of a certain kind, or with all its overgroups, these may belong to any universe.
* When the paper considers groups `G ≤ H`, here `G` and `H` are subgroups of a group `U`.  Nothing is
  lost, since one can take `U = H` and `H = ⊤`.
* An overgroup of an abstract group `G` is an injective homomorphism `i : G →* H`.
* `x ^ g = g⁻¹ x g`, as in the paper. The inner automorphism `MulAut.conj g` of Mathlib is `x ↦ g x g⁻¹`, that
  is, `x ↦ x ^ g⁻¹`; the set of all inner automorphisms is the same.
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

end ECGroups
