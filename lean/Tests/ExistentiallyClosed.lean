/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups

/-!
# Existentially closed groups

In the library (`ECGroups/Defs.lean`) an equation, or an inequation, with coefficients in `G` and variables in
`X` is an element `w` of the free product `G ∗ F(X)`, read as `w = 1` or as `w ≠ 1`; the equations and the
inequations of a system are counted separately, and the overgroups of `G` belong to the universe of `G`. In
this file Definition 2.1 of the paper is written again word by word, without free products: a system is one
set of equations `s = t` and inequations `s ≠ t` between words, which are formal expressions, and the
overgroups belong to arbitrary universes.

* `LiteralKappaEC κ G` and `LiteralEC G` are the literal definitions. They are equivalent to those of the
  library: see `isKappaExistentiallyClosed_iff_literalKappaEC` and `isExistentiallyClosed_iff_literalEC`.
* Some examples follow. Finite groups, abelian groups and torsion-free groups are not existentially closed.
  For every infinite cardinal `κ` there is a `κ`-existentially closed group, and there is an existentially
  closed group which is not `ℵ₁`-existentially closed.
* The last two sections concern the universes of the cardinal `κ` and of the overgroups, and the finitely
  generated groups which are contained in a given group: they occur in Theorem 1.1, in Corollary 1.2 and in
  the theorem of Macintyre and Fischer.

Notation. A homomorphism from `G` to `H` is written `i : G →* H`, and an isomorphism `e : G ≃* H`. The
cardinality of `X` is `#X`. Every set belongs to a universe `Type u`; the universe `Type (max u v)` is an
arbitrary one which is not smaller than `Type u`.
-/

open Cardinal Function

universe u v w

namespace ECGroups.Tests

/-! ### The definition of the paper -/

/-- The words with coefficients in `G` and variables in `X`: they are the formal expressions obtained from the
elements `g ∈ G` and the variables `x ∈ X` by means of products and inverses. -/
inductive GroupWord (G : Type u) (X : Type w) : Type (max u w)
  /-- The coefficient `g ∈ G`. -/
  | coeff (g : G) : GroupWord G X
  /-- The variable `x ∈ X`. -/
  | var (x : X) : GroupWord G X
  /-- The product `s t` of two words. -/
  | mul (s t : GroupWord G X) : GroupWord G X
  /-- The inverse `s⁻¹` of a word. -/
  | inv (s : GroupWord G X) : GroupWord G X

/-- The equations and the inequations between two words. -/
inductive WordCondition (G : Type u) (X : Type w) : Type (max u w)
  /-- The equation `s = t`. -/
  | eq (s t : GroupWord G X) : WordCondition G X
  /-- The inequation `s ≠ t`. -/
  | ne (s t : GroupWord G X) : WordCondition G X

section Definitions

variable {G : Type u} {X : Type w} {H : Type v} [Group H]

/-- The value of a word in the group `H`, when the coefficients are mapped to `H` by `i` and every variable
`x` takes the value `b x`. -/
def GroupWord.value (i : G → H) (b : X → H) : GroupWord G X → H
  | coeff g => i g
  | var x => b x
  | mul s t => s.value i b * t.value i b
  | inv s => (s.value i b)⁻¹

/-- The equation, or the inequation, is satisfied in the group `H`, when the coefficients are mapped to `H` by
`i` and every variable `x` takes the value `b x`. -/
def WordCondition.Holds (i : G → H) (b : X → H) : WordCondition G X → Prop
  | eq s t => s.value i b = t.value i b
  | ne s t => s.value i b ≠ t.value i b

/-- A system is a set `S` of equations and inequations. It has a solution in the group `H`, to which the
coefficients are mapped by `i`, if there are elements `b x` of `H` such that all the members of `S` are
satisfied when every variable `x` takes the value `b x`. -/
def HasSolution (S : Set (WordCondition G X)) (i : G → H) : Prop :=
  ∃ b : X → H, ∀ c ∈ S, c.Holds i b

end Definitions

/-- The system `S` has a solution in an overgroup of `G`, that is, in a group `H` with an injective
homomorphism `i : G → H`. -/
def HasSolutionInOvergroup {G : Type u} [Group G] {X : Type w} (S : Set (WordCondition G X)) : Prop :=
  ∃ (H : Type (max u v)) (_ : Group H) (i : G →* H), Injective i ∧ HasSolution S i

/-- **Definition 2.1**, literally. The group `G` is `κ`-existentially closed if every system of fewer than `κ`
equations and inequations, in fewer than `κ` variables and with coefficients in `G`, which has a solution in
an overgroup of `G`, has a solution in `G`. The set `X` of the variables belongs to an arbitrary universe, not
smaller than the one of `G`, and `lift κ` is the cardinal `κ` in that universe. -/
def LiteralKappaEC (κ : Cardinal.{u}) (G : Type u) [Group G] : Prop :=
  ∀ (X : Type (max u w)) (S : Set (WordCondition G X)), #X < lift.{w} κ → #S < lift.{w} κ →
    HasSolutionInOvergroup.{u, v} S → HasSolution S id

/-- The usual notion, literally. The group `G` is existentially closed if every finite system of equations and
inequations with coefficients in `G` which has a solution in an overgroup of `G` has a solution in `G`. There
is no condition on the set `X`, because only finitely many variables occur in a finite system. -/
def LiteralEC (G : Type u) [Group G] : Prop :=
  ∀ (X : Type (max u w)) (S : Set (WordCondition G X)), S.Finite →
    HasSolutionInOvergroup.{u, v} S → HasSolution S id

/-! ### Words and elements of the free product -/

section Words

variable {G : Type u} {X : Type w} {H : Type v} [Group H]

/-- Homomorphisms are compatible with the evaluation of words. -/
private theorem map_value {K : Type*} [Group K] (f : H →* K) (i : G → H) (b : X → H) :
    ∀ s : GroupWord G X, f (s.value i b) = s.value (f ∘ i) (f ∘ b)
  | .coeff _ => rfl
  | .var _ => rfl
  | .mul s t => (map_mul f _ _).trans (congrArg₂ _ (map_value f i b s) (map_value f i b t))
  | .inv s => (map_inv f _).trans (congrArg _ (map_value f i b s))

/-- Injective homomorphisms preserve and reflect the validity of equations and inequations. -/
private theorem holds_comp_iff {K : Type*} [Group K] {f : H →* K} (hf : Injective f) (i : G → H) (b : X → H)
    (c : WordCondition G X) : c.Holds (f ∘ i) (f ∘ b) ↔ c.Holds i b := by
  cases c <;> simp [WordCondition.Holds, ← map_value, hf.eq_iff]

/-- Only finitely many variables occur in an equation or inequation. -/
private theorem exists_finite_support (i : G → H) (c : WordCondition G X) :
    ∃ V : Set X, V.Finite ∧ ∀ b b' : X → H, Set.EqOn b b' V → c.Holds i b → c.Holds i b' := by
  have key : ∀ s : GroupWord G X, ∃ V : Set X, V.Finite ∧
      ∀ b b' : X → H, Set.EqOn b b' V → s.value i b = s.value i b' := by
    intro s
    induction s with
    | coeff g => exact ⟨∅, Set.finite_empty, fun _ _ _ => rfl⟩
    | var x => exact ⟨{x}, Set.finite_singleton x, fun _ _ h => h rfl⟩
    | mul s t hs ht =>
      obtain ⟨V, hV, hs⟩ := hs
      obtain ⟨W, hW, ht⟩ := ht
      exact ⟨V ∪ W, hV.union hW, fun b b' h => congrArg₂ (· * ·)
        (hs b b' (h.mono Set.subset_union_left)) (ht b b' (h.mono Set.subset_union_right))⟩
    | inv s hs =>
      obtain ⟨V, hV, hs⟩ := hs
      exact ⟨V, hV, fun b b' h => congrArg _ (hs b b' h)⟩
  cases c with
  | eq s t | ne s t =>
    obtain ⟨V, hV, hs⟩ := key s
    obtain ⟨W, hW, ht⟩ := key t
    refine ⟨V ∪ W, hV.union hW, fun b b' h hc => ?_⟩
    simpa only [WordCondition.Holds, hs b b' (h.mono Set.subset_union_left),
      ht b b' (h.mono Set.subset_union_right)] using hc

variable [Group G] {X' : Type*}

/-- The element of `G ∗ F(X')` represented by a word, after a change `r : X → X'` of the variables. -/
private def toCoprod (r : X → X') (s : GroupWord G X) : Monoid.Coprod G (FreeGroup X') :=
  s.value Monoid.Coprod.inl fun x => Monoid.Coprod.inr (FreeGroup.of (r x))

private theorem evalWord_toCoprod (r : X → X') (i : G →* H) (b : X' → H) (s : GroupWord G X) :
    evalWord i b (toCoprod r s) = s.value i (b ∘ r) := by
  rw [toCoprod, map_value]
  congr 1
  ext x
  simp

/-- Every element of `G ∗ F(X')` is represented by a word. -/
private theorem toCoprod_surjective {r : X → X'} (hr : Surjective r) :
    Surjective (toCoprod (G := G) r) := by
  intro w
  induction w using Monoid.Coprod.induction_on with
  | inl g => exact ⟨.coeff g, rfl⟩
  | inr y =>
    induction y using FreeGroup.induction_on with
    | one => exact ⟨.coeff 1, by simp [toCoprod, GroupWord.value]⟩
    | of x =>
      obtain ⟨x, rfl⟩ := hr x
      exact ⟨.var x, rfl⟩
    | inv_of x hx =>
      obtain ⟨s, hs⟩ := hx
      exact ⟨.inv s, by simp [toCoprod, GroupWord.value, ← hs]⟩
    | mul x y hx hy =>
      obtain ⟨s, hs⟩ := hx
      obtain ⟨t, ht⟩ := hy
      exact ⟨.mul s t, by simp [toCoprod, GroupWord.value, ← hs, ← ht]⟩
  | mul x y hx hy =>
    obtain ⟨s, rfl⟩ := hx
    obtain ⟨t, rfl⟩ := hy
    exact ⟨.mul s t, rfl⟩

/-- The element `s t⁻¹` of `G ∗ F(X')`, for an equation `s = t` or an inequation `s ≠ t`. -/
private def quotientWord (r : X → X') : WordCondition G X → Monoid.Coprod G (FreeGroup X')
  | .eq s t | .ne s t => toCoprod r s * (toCoprod r t)⁻¹

/-- The system of the library which corresponds to `S`, after a change `r : X → X'` of the variables. -/
private def toEqSystem (r : X → X') (S : Set (WordCondition G X)) : EqSystem G X' where
  eqs := quotientWord r '' {c ∈ S | ∃ s t, c = .eq s t}
  ineqs := quotientWord r '' {c ∈ S | ∃ s t, c = .ne s t}

private theorem isSolution_toEqSystem (r : X → X') (S : Set (WordCondition G X)) (i : G →* H) (b : X' → H) :
    (toEqSystem r S).IsSolution i b ↔ ∀ c ∈ S, c.Holds i (b ∘ r) := by
  have h : ∀ s t : GroupWord G X, evalWord i b (toCoprod r s * (toCoprod r t)⁻¹) = 1 ↔
      s.value i (b ∘ r) = t.value i (b ∘ r) := by simp [evalWord_toCoprod, mul_inv_eq_one]
  constructor
  · rintro ⟨h1, h2⟩ (⟨s, t⟩ | ⟨s, t⟩) hc
    · exact (h s t).1 (h1 _ ⟨_, ⟨hc, s, t, rfl⟩, rfl⟩)
    · exact (h s t).not.1 (h2 _ ⟨_, ⟨hc, s, t, rfl⟩, rfl⟩)
  · refine fun hS => ⟨?_, ?_⟩ <;> rintro _ ⟨_, ⟨hc, s, t, rfl⟩, rfl⟩
    · exact (h s t).2 (hS _ hc)
    · exact (h s t).not.2 (hS _ hc)

/-- A solution in an overgroup belonging to the universe of `G` gives a solution in an overgroup belonging to
any larger universe. -/
private theorem HasSolution.inOvergroup {S : Set (WordCondition G X)} {H : Type u} [Group H] {i : G →* H}
    (h : HasSolution S i) (hi : Injective i) : HasSolutionInOvergroup.{u, v} S := by
  obtain ⟨b, hb⟩ := h
  let f : H →* ULift.{v} H := MulEquiv.ulift.symm.toMonoidHom
  have hf : Injective f := MulEquiv.ulift.symm.injective
  exact ⟨ULift.{v} H, inferInstance, f.comp i, hf.comp hi, f ∘ b,
    fun c hc => (holds_comp_iff hf i b c).2 (hb c hc)⟩

end Words

/-! ### The definitions of the library are those of the paper -/

/-- For every infinite cardinal `κ`, the definition of `κ`-existentially closed group used in the library is
equivalent to the literal one, whatever the universes `w` of the variables and `v` of the overgroups are. -/
theorem isKappaExistentiallyClosed_iff_literalKappaEC {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {G : Type u} [Group G] : IsKappaExistentiallyClosed κ G ↔ LiteralKappaEC.{u, v, w} κ G := by
  constructor
  · rintro hG X S hX hS ⟨H, _, i, hi, b, hb⟩
    -- the variables may be taken in the universe of `G`
    obtain ⟨c, hc⟩ := mem_range_lift_of_le hX.le
    rw [← hc, lift_lt] at hX
    obtain ⟨e⟩ : Nonempty (X ≃ c.out) := lift_mk_eq'.1 (by rw [mk_out, ← hc, lift_lift, lift_umax])
    have key : ∀ A ⊆ S, #(quotientWord e '' A) < κ := fun A hA => by
      have h := mk_image_le_lift (f := quotientWord e) (s := A)
      rw [lift_id'.{u, w}, lift_umax.{u, w}] at h
      exact lift_lt.1 (h.trans_lt ((mk_le_mk_of_subset hA).trans_lt hS))
    obtain ⟨a, ha⟩ := hG.solvable_of_overgroup (toEqSystem e S) (by rwa [mk_out])
      (key _ (Set.sep_subset _ _)) (key _ (Set.sep_subset _ _)) i hi
      ⟨b ∘ e.symm, (isSolution_toEqSystem e S i _).2 (by simpa [comp_assoc] using hb)⟩
    exact ⟨a ∘ e, (isSolution_toEqSystem e S (MonoidHom.id G) a).1 ha⟩
  · intro hG X S hX he hn H _ i hi ⟨b, hb⟩
    -- `T` consists of the equations `g w = 1` and of the inequations `g w ≠ 1`, where `g w` represents `w`
    choose g hg using toCoprod_surjective (G := G) (X := ULift.{w} X) ULift.down_surjective
    let T : Set (WordCondition G (ULift.{w} X)) :=
      (fun w => .eq (g w) (.coeff 1)) '' S.eqs ∪ (fun w => .ne (g w) (.coeff 1)) '' S.ineqs
    have key : ∀ (f : Monoid.Coprod G (FreeGroup X) → WordCondition G (ULift.{w} X)) (A : Set _),
        #A < κ → #(f '' A) < lift.{w} κ := fun f A hA => by
      have h := mk_image_le_lift (f := f) (s := A)
      rw [lift_id'.{u, w}, lift_umax.{u, w}] at h
      exact h.trans_lt (lift_lt.2 hA)
    have hT : #T < lift.{w} κ :=
      (mk_union_le _ _).trans_lt (add_lt_of_lt (by simpa using hκ) (key _ _ he) (key _ _ hn))
    have h : ∀ {K : Type u} [Group K] (j : G →* K) (c : ULift.{w} X → K),
        (∀ r ∈ T, r.Holds j c) ↔ S.IsSolution j (c ∘ ULift.up) := by
      intro K _ j c
      have h1 : ∀ w, evalWord j (c ∘ ULift.up) w = (g w).value j c := fun w => by
        conv_lhs => rw [← hg w, evalWord_toCoprod]
        rfl
      simp [T, or_imp, forall_and, EqSystem.IsSolution, WordCondition.Holds, h1, GroupWord.value]
    obtain ⟨a, ha⟩ := hG _ T (by simpa using hX) hT
      (HasSolution.inOvergroup ⟨b ∘ ULift.down, (h i _).2 hb⟩ hi)
    exact ⟨a ∘ ULift.up, (h (MonoidHom.id G) a).1 ha⟩

/-- The definition of existentially closed group used in the library is equivalent to the literal one,
whatever the universes `w` of the variables and `v` of the overgroups are. -/
theorem isExistentiallyClosed_iff_literalEC {G : Type u} [Group G] :
    IsExistentiallyClosed G ↔ LiteralEC.{u, v, w} G := by
  constructor
  · rintro hG X S hS ⟨H, _, i, hi, b, hb⟩
    -- a finite set `W` containing the variables which occur in `S`
    choose V hV hbV using exists_finite_support (G := G) (X := X) i
    let W : Set X := ⋃ c ∈ S, V c
    have : Finite W := (hS.biUnion fun c _ => hV c).to_subtype
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Option W)
    classical
    -- all the variables which do not belong to `W` are identified
    let r : X → Fin n := fun x => e (if h : x ∈ W then some ⟨x, h⟩ else none)
    let b' : Fin n → H := fun k => (e.symm k).elim 1 fun x => b x
    have hb' : ∀ c ∈ S, c.Holds i (b' ∘ r) := fun c hc => hbV c b _ (fun x hx => by
      have hxW : x ∈ W := Set.mem_biUnion hc hx
      simp [b', r, hxW]) (hb c hc)
    obtain ⟨a, ha⟩ := hG.solvable_of_overgroup (toEqSystem r S)
      ((hS.subset (Set.sep_subset _ _)).image _) ((hS.subset (Set.sep_subset _ _)).image _) i hi
      ⟨b', (isSolution_toEqSystem r S i _).2 hb'⟩
    exact ⟨a ∘ r, (isSolution_toEqSystem r S (MonoidHom.id G) a).1 ha⟩
  · intro hG
    rw [← isKappaExistentiallyClosed_aleph0_iff,
      isKappaExistentiallyClosed_iff_literalKappaEC.{u, v, w} le_rfl]
    exact fun X S _ hS => hG X S (by simpa using hS)

/-- The usual notion of an existentially closed group is the case `κ = ℵ₀` of Definition 2.1. -/
theorem literalEC_iff_literalKappaEC_aleph0 {G : Type u} [Group G] :
    LiteralEC.{u, v, w} G ↔ LiteralKappaEC.{u, v, w} ℵ₀ G :=
  isExistentiallyClosed_iff_literalEC.symm.trans <| isKappaExistentiallyClosed_aleph0_iff.symm.trans <|
    isKappaExistentiallyClosed_iff_literalKappaEC le_rfl

/-! ### Groups which are not existentially closed -/

/-- The system `{x ≠ g : g ∈ G}`, which consists of `|G|` inequations in one variable `x`. It occurs in the
proof of Proposition 2.2. -/
def newElementSystem (G : Type u) : Set (WordCondition G PUnit.{w + 1}) :=
  Set.range fun g => .ne (.var ⟨⟩) (.coeff g)

/-- The system `{x ≠ g : g ∈ G}` has a solution in an overgroup of `G`, namely in `G × ℤ`. -/
theorem hasSolutionInOvergroup_newElementSystem (G : Type u) [Group G] :
    HasSolutionInOvergroup.{u, v} (newElementSystem.{u, w} G) := by
  refine HasSolution.inOvergroup (i := MonoidHom.inl G (Multiplicative ℤ))
    ⟨fun _ => (1, Multiplicative.ofAdd 1), ?_⟩ fun x y h => congrArg Prod.fst h
  rintro _ ⟨g, rfl⟩ h
  have h1 : Multiplicative.ofAdd (1 : ℤ) = 1 := congrArg Prod.snd h
  exact absurd h1 (by decide)

/-- The system `{x ≠ g : g ∈ G}` has no solution in `G`. Hence no group would satisfy Definition 2.1 if the
number of the inequations were not bounded. -/
theorem not_hasSolution_newElementSystem (G : Type u) [Group G] :
    ¬ HasSolution (newElementSystem.{u, w} G) id :=
  fun ⟨b, hb⟩ => hb _ ⟨b ⟨⟩, rfl⟩ rfl

/-- A finite group is not existentially closed: the system `{x ≠ g : g ∈ G}` is finite. -/
theorem not_isExistentiallyClosed_of_finite (G : Type u) [Group G] [Finite G] : ¬ IsExistentiallyClosed G :=
  fun h => not_hasSolution_newElementSystem G (isExistentiallyClosed_iff_literalEC.{u, u, u}.1 h _ _
    (Set.finite_range _) (hasSolutionInOvergroup_newElementSystem G))

/-- An abelian group is not existentially closed: an existentially closed group is infinite and has trivial
center. -/
theorem not_isExistentiallyClosed_of_commGroup (G : Type u) [CommGroup G] : ¬ IsExistentiallyClosed G := by
  intro h
  have := h.infinite
  exact bot_ne_top (h.center_eq_bot.symm.trans CommGroup.center_eq_top)

/-- A torsion-free group, that is, a group in which `g ^ n = 1` with `n > 0` only for `g = 1`, is not
existentially closed: the system formed by `x x = 1` and `x ≠ 1` has a solution in the direct product of `G`
and a group of order `2`, but not in `G`. -/
theorem not_isExistentiallyClosed_of_torsionFree (G : Type u) [Group G]
    (hG : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1) : ¬ IsExistentiallyClosed G := by
  intro h
  let x : GroupWord G PUnit.{u + 1} := .var ⟨⟩
  let S : Set (WordCondition G PUnit.{u + 1}) := {.eq (.mul x x) (.coeff 1), .ne x (.coeff 1)}
  have hS : HasSolution S (MonoidHom.inl G (Multiplicative (ZMod 2))) := by
    refine ⟨fun _ => (1, Multiplicative.ofAdd 1), ?_⟩
    rintro c (rfl | rfl)
    · have h1 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
      exact Prod.ext (one_mul 1) h1
    · intro h
      have h1 : Multiplicative.ofAdd (1 : ZMod 2) = 1 := congrArg Prod.snd h
      exact absurd h1 (by decide)
  obtain ⟨a, ha⟩ := isExistentiallyClosed_iff_literalEC.{u, u, u}.1 h _ S (Set.toFinite _)
    (hS.inOvergroup fun x y h => congrArg Prod.fst h)
  have h1 : a ⟨⟩ * a ⟨⟩ = 1 := ha _ (Or.inl rfl)
  have h2 : a ⟨⟩ ≠ 1 := ha _ (Or.inr rfl)
  exact h2 (hG _ 2 two_pos ((sq _).trans h1))

/-! ### Groups which are existentially closed -/

/-- For every infinite cardinal `κ` there is a `κ`-existentially closed group. In particular there are
existentially closed groups and `ℵ₁`-existentially closed groups. -/
theorem exists_literalKappaEC (κ : Cardinal.{u}) (hκ : ℵ₀ ≤ κ) :
    ∃ (G : Type u) (_ : Group G), LiteralKappaEC.{u, v, w} κ G := by
  obtain ⟨G, _, hG, -⟩ := (intro_exists_iff κ (2 ^ κ) hκ (hκ.trans (cantor κ).le)).2 (two_power_powerlt hκ)
  exact ⟨G, inferInstance, (isKappaExistentiallyClosed_iff_literalKappaEC hκ).1 hG⟩

/-- There is a countable existentially closed group. It is not `ℵ₁`-existentially closed, because an
`ℵ₁`-existentially closed group has at least `2 ^ ℵ₀` elements. -/
theorem exists_countable_isExistentiallyClosed_not_aleph_one :
    ∃ (G : Type u) (_ : Group G),
      Countable G ∧ IsExistentiallyClosed G ∧ ¬ IsKappaExistentiallyClosed ℵ₁ G := by
  obtain ⟨G, _, hG, hGc⟩ := (intro_exists_iff ℵ₀ ℵ₀ le_rfl le_rfl).2 (powerlt_aleph0_eq_self le_rfl)
  exact ⟨G, inferInstance, mk_le_aleph0_iff.1 hGc.le, isKappaExistentiallyClosed_aleph0_iff.1 hG,
    fun h => ((intro_continuum_le G h).1.trans_eq hGc).not_gt (cantor _)⟩

/-! ### Universes -/

/-- In Definition 2.1 the cardinal `κ` belongs to the universe of `G`. Larger universes would give nothing
new: if `G` satisfies the condition of the definition for an infinite cardinal `κ` of a larger universe, then
`κ` comes from a cardinal `κ'` of the universe of `G`, and `G` is `κ'`-existentially closed. The reason is
that `κ ≤ |G|`, because of the system `{x ≠ g : g ∈ G}`. -/
theorem exists_lift_eq_and_literalKappaEC {κ : Cardinal.{max u w}} (hκ : ℵ₀ ≤ κ) {G : Type u} [Group G]
    (hG : ∀ (X : Type (max u w)) (S : Set (WordCondition G X)), #X < κ → #S < κ →
      HasSolutionInOvergroup.{u, v} S → HasSolution S id) :
    ∃ κ' : Cardinal.{u}, lift.{w} κ' = κ ∧ LiteralKappaEC.{u, v, w} κ' G := by
  have h : κ ≤ lift.{w} #G := by
    by_contra! h
    have h1 : lift.{u} #(newElementSystem.{u, max u w} G) ≤ lift.{max u w} #G := mk_range_le_lift
    rw [lift_id'.{u, w}, lift_umax.{u, w}] at h1
    exact not_hasSolution_newElementSystem.{u, max u w} G (hG _ _ ((mk_lt_aleph0 _).trans_le hκ)
      (h1.trans_lt h) (hasSolutionInOvergroup_newElementSystem G))
  obtain ⟨κ', rfl⟩ := mem_range_lift_of_le h
  exact ⟨κ', rfl, hG⟩

/-- In Definition 2.1 the overgroups cannot be restricted to a universe smaller than the one of `G`. There is
a group `G` which is not existentially closed, although every system over `G` which has a solution in an
overgroup belonging to the preceding universe has a solution in `G`: the group `G` is too large to have
overgroups there. -/
theorem exists_not_isExistentiallyClosed_of_smaller_universe :
    ∃ (G : Type (v + 1)) (_ : Group G), ¬ IsExistentiallyClosed G ∧
      ∀ (X : Type w) (S : Set (WordCondition G X)) (H : Type v) [Group H] (i : G →* H),
        Injective i → HasSolution S i → HasSolution S id := by
  -- the free abelian group whose basis is the whole universe `Type v`
  refine ⟨Multiplicative (Type v →₀ ℤ), inferInstance, not_isExistentiallyClosed_of_commGroup _,
    fun X S H _ i hi _ => ?_⟩
  have h : Injective fun T : Type v => i (Multiplicative.ofAdd (Finsupp.single T 1)) :=
    hi.comp (Multiplicative.ofAdd.injective.comp (Finsupp.single_left_injective one_ne_zero))
  exact (not_small_type.{v, v} (small_of_injective h)).elim

/-! ### Finitely generated groups -/

/-- Every finitely generated group, in any universe, is isomorphic to a group in the smallest universe `Type`,
because it is countable. This is why only the groups in `Type` occur in the definitions of `ContainsAllFG` and
`SameFGSubgroups`. -/
theorem exists_mulEquiv_type_of_fg (F : Type v) [Group F] [Group.FG F] :
    ∃ (F' : Type) (_ : Group F'), Group.FG F' ∧ Nonempty (F ≃* F') := by
  obtain ⟨S, _, f, hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.1 ‹Group.FG F›
  have : Countable F := hf.countable
  let e : F ≃* Shrink.{0} F := Shrink.mulEquiv.symm
  exact ⟨Shrink.{0} F, inferInstance, Group.fg_of_surjective (f := e.toMonoidHom) e.surjective, ⟨e⟩⟩

/-- The group `M` contains an isomorphic copy of every finitely generated group: every group `F` which is
generated by a finite set `S` is isomorphic to a subgroup `B` of `M`. The universe `Type v` to which the
groups `F` belong is arbitrary. -/
def LiteralContainsAllFG (M : Type u) [Group M] : Prop :=
  ∀ (F : Type v) [Group F], (∃ S : Set F, S.Finite ∧ Subgroup.closure S = ⊤) →
    ∃ B : Subgroup M, Nonempty (F ≃* B)

/-- The condition `ContainsAllFG M` of the library means that `M` contains an isomorphic copy of every
finitely generated group, whatever the universe `v` of these groups is. -/
theorem containsAllFG_iff_literalContainsAllFG {M : Type u} [Group M] :
    ContainsAllFG M ↔ LiteralContainsAllFG.{u, v} M := by
  have hfg (F : Type v) [Group F] : Group.FG F ↔ ∃ S : Set F, S.Finite ∧ Subgroup.closure S = ⊤ := by
    simp only [Group.fg_iff, and_comm]
  constructor
  · intro h F _ hF
    have := (hfg F).2 hF
    obtain ⟨F', _, _, ⟨e⟩⟩ := exists_mulEquiv_type_of_fg F
    obtain ⟨j, hj⟩ := h F'
    exact ⟨j.range, ⟨e.trans (MonoidHom.ofInjective hj)⟩⟩
  · intro h F _ _
    let e : F ≃* ULift.{v} F := MulEquiv.ulift.symm
    obtain ⟨B, ⟨f⟩⟩ := h (ULift.{v} F) ((hfg _).1 (Group.fg_of_surjective (f := e.toMonoidHom) e.surjective))
    exact ⟨B.subtype.comp (e.trans f).toMonoidHom, B.subtype_injective.comp (e.trans f).injective⟩

/-- The finitely generated groups in `Type` which embed in `G` embed in `H` if and only if every finitely
generated subgroup of `G` is isomorphic to a subgroup of `H`. -/
private theorem forall_fg_embeds_iff (G : Type u) [Group G] (H : Type v) [Group H] :
    (∀ (F : Type) [Group F] [Group.FG F], (∃ j : F →* G, Injective j) → ∃ j : F →* H, Injective j) ↔
      ∀ A : Subgroup G, A.FG → ∃ B : Subgroup H, Nonempty (A ≃* B) := by
  constructor
  · intro h A hA
    have : Group.FG A := (Group.fg_iff_subgroup_fg A).2 hA
    obtain ⟨F, _, _, ⟨e⟩⟩ := exists_mulEquiv_type_of_fg A
    obtain ⟨j, hj⟩ := h F ⟨A.subtype.comp e.symm.toMonoidHom, A.subtype_injective.comp e.symm.injective⟩
    exact ⟨j.range, ⟨e.trans (MonoidHom.ofInjective hj)⟩⟩
  · rintro h F _ _ ⟨j, hj⟩
    obtain ⟨B, ⟨e⟩⟩ := h j.range ((Group.fg_iff_subgroup_fg _).1 inferInstance)
    let f := (MonoidHom.ofInjective hj).trans e
    exact ⟨B.subtype.comp f.toMonoidHom, B.subtype_injective.comp f.injective⟩

/-- `SameFGSubgroups G H` says that `G` and `H` have the same finitely generated subgroups up to isomorphism:
every finitely generated subgroup of `G` is isomorphic to a subgroup of `H`, and conversely. -/
theorem sameFGSubgroups_iff_exists_subgroup {G : Type u} [Group G] {H : Type v} [Group H] :
    SameFGSubgroups G H ↔ (∀ A : Subgroup G, A.FG → ∃ B : Subgroup H, Nonempty (A ≃* B)) ∧
      ∀ B : Subgroup H, B.FG → ∃ A : Subgroup G, Nonempty (B ≃* A) := by
  rw [← forall_fg_embeds_iff, ← forall_fg_embeds_iff]
  exact ⟨fun h => ⟨fun F _ _ => (h F).1, fun F _ _ => (h F).2⟩, fun h F _ _ => ⟨h.1 F, h.2 F⟩⟩

end ECGroups.Tests
