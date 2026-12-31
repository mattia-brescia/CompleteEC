# Where the Lean proofs differ from the paper

The statements are those of the paper (see [STATEMENTS.md](STATEMENTS.md)). This file describes the proofs which are
not a transcription of the ones in the paper, with enough detail to be read without Lean, and the generalizations
which came for free. Nothing here repairs an error: no gap was found in the arguments of the paper (see
[BLOCKERS.md](BLOCKERS.md)).

The strategy is entirely that of the paper: transporter relations and smallness, centralizer extensions over a free
subgroup `A` which avoids `f(A)`, the five subgroups, the chain of length `θ⁺` with bookkeeping of 5-tuples, and the
criterion for completeness.

## 1. Reduced expressions instead of the Bass–Serre tree

Mathlib has the amalgamated free product (`Monoid.PushoutI`) with a normal form theorem, but not its tree. For
subgroups `K ≤ G, L` of a group `U` we define the predicate `Red G L K b c n x`: the element `x` is a product
`x₁ x₂ ⋯ xₙ` of elements taken alternately in `G \ K` and `L \ K`, with `x₁` on the side `b` and `xₙ` on the side
`c`. Three facts replace the geometry of the tree.

* **Normal form theorem** (`isAmalgam_iff`). `⟨G, L⟩ = G *_K L` if and only if no element of `K` satisfies `Red`.
* **Uniqueness** (`IsAmalgam.red_unique`). The sides `b`, `c` and the length `n` are determined by `x`.
* **Comparison of prefixes** (`IsAmalgam.prefix_mem`). If `p z = p' z'`, where `p` and `p'` have the same length and
  the products `p z` and `p' z'` are reduced, then `p⁻¹ p' ∈ K`.

*Lemma 3.1.* Let `x ∈ G *_K L \ G` and write `x = g y`, where `g ∈ G` and `y` has a reduced expression which begins
in `L`. If `k ∈ G` and `x⁻¹ k x ∈ G`, then `g⁻¹ k g ∈ K`: otherwise `y⁻¹ (g⁻¹ k g) y` is reduced of odd length at
least `3`. So the conclusion `X ⊆ g K g⁻¹` holds with the same `g` for all the elements of `X`.

## 2. Abelian subgroups of amalgamated products (Lemma 3.2)

The paper considers the action of an abelian group `D` on the tree: `D` fixes a vertex, or contains a hyperbolic
element, or fixes an end without fixing a vertex. The proof in Lean (`IsAmalgam.abBound`) has no such cases, and
does not use the theory of ends. It proves the full statement: if the abelian subgroups of `G` and `L` have at most
`τ` elements, `τ` infinite, then the same holds for `G *_K L`.

It is enough to show that, for fixed `b`, `c`, `n`, a set `S` of *pairwise commuting* elements `x` with
`Red G L K b c n x` has at most `τ` elements, since `D` is the union of `D ∩ K` and of countably many such sets.
Write `V` for the factor on the side `b`. We use induction on `n`, and the following remark: if `t ∈ S`, then
`t⁻¹ S ∩ V` consists of commuting elements of `V`; so *at most `τ` elements of `S` lie in the coset `t V`*.

* `b ≠ c`. For `s, t ∈ S` the products `s t` and `t s` are reduced, and they are equal. Comparing the prefixes `s`
  and `t` we get `t⁻¹ s ∈ K`. So `S ⊆ t V`.
* `b = c` and `n = 1`. Then `S ⊆ V`.
* `b = c` and `n ≥ 3`. Write `s = a_s m_s e_s`, with `a_s, e_s ∈ V \ K` and `m_s` reduced of length `n - 2`. *Claim:
  if `t⁻¹ s ∉ V`, then `e_s a_t ∈ K`.* Suppose not: then `s t` has length `2n - 1`. As `t s = s t`, also
  `e_t a_s ∉ K` (otherwise `t s` would be shorter), and comparing the prefixes `a_s m_s` and `a_t m_t` of the same
  element we get `(a_t m_t)⁻¹ a_s m_s ∈ K`; hence `t⁻¹ s = e_t⁻¹ (a_t m_t)⁻¹ (a_s m_s) e_s ∈ V`, a contradiction.
  Now, if `S` is contained in the union of two cosets `t₁ V ∪ t₂ V` with `t₁, t₂ ∈ S`, we are done by the remark.
  Otherwise, for all `s, t ∈ S` there is `r ∈ S` with `s⁻¹ r, t⁻¹ r ∉ V`; the claim gives `e_r a_s, e_r a_t ∈ K`,
  hence `a_s⁻¹ a_t ∈ K`, and similarly `e_s a_s ∈ K`. So the conjugates of the elements of `S` by a fixed `a_t` have
  reduced expressions of length `n - 2`, and the induction applies.

## 3. The cardinality of `κ`-existentially closed groups (Proposition 2.2)

Let `G` be `κ`-existentially closed of infinite cardinality `λ` and let `M` be an infinite set with `|M| = μ < κ`.
The proof in the paper uses `2^μ ≤ λ` (quoted from Kaya, Kegel and Kuzucuoğlu) and counts the kernels of the
homomorphisms `F_μ → G`. In Lean (`IsKappaExistentiallyClosed.power_le`) every function `h : M → G` is coded by two
elements of `G`.

For every `h : M → G` there is a family `y : M → G` such that both `y` and `y h = (y_i h_i)` freely generate free
subgroups: this is a system of `μ` inequations, solvable in `G × F(M)` by `y_i = (1, i)`. Fix a family `x` of `μ`
free generators in `G`. As isomorphisms between small subgroups are induced by conjugations, there are `z, w ∈ G`
with `y_i = z⁻¹ x_i z` and `y_i h_i = w⁻¹ x_i w` for all `i`. Hence `h_i = (z⁻¹ x_i z)⁻¹ (w⁻¹ x_i w)` is determined
by the pair `(z, w)`, and `λ^μ ≤ λ² = λ`. The inequality `2^μ ≤ λ` is a consequence.

## 4. The normal form lemma for pairs (Lemma 4.2)

In Lean (`pair_normal_form`) the lemma is proved with respect to the decomposition `⟨A, c, d⟩ = ⟨A, c⟩ *_A ⟨A, d⟩`,
in which `u v` has length `2`, instead of `A * F(c, d)`. Every element of `⟨A, c d⟩ \ A` has, for this
decomposition, a reduced expression which begins with a factor in `A c` or in `A d⁻¹`, and which has length `2` only
if the element lies in `A c d A` or in `A d⁻¹ c⁻¹ A` (`startsWith_of_mem`; it uses only that
`c⁻¹ A c ∩ A = 1 = d A d⁻¹ ∩ A`). By uniqueness `u = p c q` and `v = q⁻¹ d r`, and the same argument for `v u` gives
`r = p⁻¹`.

## 5. Hypotheses which are not needed

The first two are in version 1 on arXiv, and the author has approved their removal
([BLOCKERS.md](BLOCKERS.md)).

* **Regularity of `χ`** in Lemmas 4.4 and 4.6 and in Propositions 4.5 and 4.7. At the stage `i` of the recursive
  constructions the elements already chosen are indexed by a proper initial segment of a well-ordered set of type
  `χ`, and only finitely many elements are added for each index. So the group which they generate has fewer than `χ`
  elements, whether or not `χ` is regular.
* **The bounds `|I|, |J| ≤ χ`** on the families of subgroups in Lemma 3.7: every extension used in the construction
  protects all the subgroups of cardinality `χ` at the same time.
* **The inclusions `B_ν ≤ G`** in Lemmas 4.4 and 4.6 (the subgroups `B_ν` may lie in any overgroup of `G`) and
  **`H ≤ G`** in Lemma 4.6. They are part of the setting of the paper and are kept in the statements; the internal
  versions (`separation`, `rigid_family`) do without them.

## 6. Towers of free elements

In Lemmas 4.4 and 4.6 the free generators are chosen one after the other, each free over a subgroup `K_i` which
contains the preceding ones and the elements to be avoided. `Free/Tower.lean` isolates the properties of such a
sequence `(c_i)`: the elements `c_i` are free generators, and `⟨c_i : i ∈ ι⟩ ∩ K_j = ⟨c_i : i < j⟩` under the
obvious hypotheses. The lemma `exists_free_family_avoiding` states abstractly the recursion of Lemma 4.4: if every
requirement of a set of `χ` requirements can be satisfied by an element `c`, free over any given subgroup `K` with
fewer than `χ` elements, together with a witness `w ∉ ⟨A, c⟩`, then all of them can be satisfied by the free
generators `c_i` of a free group `A` which contains no `w_i`. The three types of requirements of the paper are
instances.

## 7. The five elements in an arbitrary overgroup

The abstract and the introduction say that the images of the five elements determine the restriction of an
automorphism of any further overgroup. This is a consequence of Proposition 4.7 which the paper uses in Sections 6
and 7 without a separate statement. Let `e : G → E` and `z₁, …, z₅ ∈ E` be as in Proposition 4.7, let `j : E → W` be
any embedding, and let `F`, `F'` be automorphisms of `W` which leave (the image of) `H` invariant. If
`F(z_i) = F'(z_i)` for `i = 1, …, 5`, then `F` and `F'` coincide on `H` (`eq_on_of_rigid`). Indeed `F'⁻¹ F` fixes
every `z_i` and leaves `H` invariant, so the automorphism `f` which it induces on `H` satisfies
`f(C_H(z_i)) = C_H(z_i)` for every `i`, and is therefore trivial. The overgroup `W` may be in any universe. With the
existence of `E` this gives the statement `rigid_extension_determines`.

## 8. A fixed ambient group instead of direct limits

In the paper the groups of a chain have prescribed underlying sets `X_α`, and each extension is identified with a
group on `X_{α+1}`. In Lean all the groups of a construction are subgroups of one group `U`, and a chain is a
function from the ordinals to the subgroups of `U`; unions are unions. This requires a group `U` in which the
extensions exist.

Let `θ` be infinite and let `Ω` be a set of cardinality `θ⁺`. Let `U = Sym(Ω)`, and call *good* a subgroup of `U`
which acts semiregularly on `Ω` (no element other than `1` has fixed points). Let `G` be a good subgroup with
`|G| ≤ θ` and let `G ≤ H`, `|H| ≤ θ`. Then `Ω` and `H × Ω`, where `G` acts on the first factor by multiplication,
are free `G`-sets with `θ⁺` orbits, hence isomorphic; transporting the action of `H` on `H × Ω` we get a semiregular
action of `H` on `Ω` which extends the given action of `G`. So *every extension `H` of a good subgroup `G`, with
`|H| ≤ θ`, is realized in `U` over `G` by a good subgroup* (`exists_ambient`, `Ambient.extend`). Unions of chains of
good subgroups are good.

## 9. One construction for both main theorems

Theorem 1.1 and Theorem 1.3 are deduced from one construction (`master` in `Construction/Master.lean`), with two
parameters `ℵ₀ ≤ κ ≤ θ`, where `θ` is regular and uncountable. The case `κ > ℵ₀` gives Theorem 1.3, with the same
letters. The case `κ = ℵ₀` gives Theorem 1.1: its cardinal `κ` is `θ` here.

* A set is *`κ`-small* in `G` if it is contained in a subgroup of `G` generated by fewer than `κ` elements. For
  `κ = ℵ₀` this is Shelah's notion; for `κ > ℵ₀` it means "of cardinality less than `κ`".
* An extension `N ≤ P` is *admissible* with respect to a family `𝓑` of subgroups of `N` (`Adm κ 𝓑 N P`) if: every
  subset of `N` which is `κ`-small in `P` is `κ`-small in `N`; `C_P(C) ≤ N` for every abelian subset `C` of `N`
  which is not `κ`-small; for `B ∈ 𝓑`, `x ∈ P` and `B^x ≤ N` imply `x ∈ N`; if the abelian subgroups of `N` have at
  most `κ` elements, then so do those of `P`.
* Admissible extensions can be composed, and are preserved by unions of chains. The bound at limit stages
  (`limit_abBound`) contains Lemma 3.6 and the corresponding argument of Section 7.
* The following extensions of `N` are admissible: an amalgamated product `N *_K L`, if `K` and `L` are generated by
  fewer than `κ` elements and `K` has fewer elements than every member of `𝓑`; a centralizer extension over a free
  subgroup which contains no conjugate of a member of `𝓑`; the adjunction of a free element, if the members of `𝓑`
  are not trivial.

The conditions (I2)–(I4), (I7), (J2), (J5) and (J6) follow from the admissibility of each stage. So do (I5) and
(J3), once the centralizer of `f(A)` has been bounded at the stage at which `f(A)` is added to the family of the
protected subgroups. The cardinality and the trivial center in (J1), and the free element in (I6) and (J4), are
separate requirements (`ChainAt.card_eq`, `StageReq.center`, `StageReq.free`). Instead of (I1), only
`|M_α| = θ` and `Z(M_α) = 1` are required in the case of Theorem 1.1: the groups of the chain need not be
existentially closed, and Lemma 3.7 is not used, since the finite systems are solved along the chain by amalgamated
products, as in Section 7 of the paper. (Lemma 3.7 is proved separately, as a result of the paper.)

The chain has length `θ⁺` and starts from a free group of rank `θ`. At the stage `σ` four extensions are made, some
of which may be trivial: five elements as in Proposition 4.7, if `cf(σ) = θ`; an amalgamated product which solves
the extension problem assigned to `σ`; a centralizer extension as in Proposition 4.5, if a pair `(γ, w̄)` is
assigned to `σ` and there is a non-inner automorphism `f` of `N_γ` with `f(C(z_{γ,i})) = C(w_i)` in `N_γ`; a free
element. The subgroups `f(A)` and `N_β`, `β ≤ σ`, form the family of the protected subgroups. The requirements which
may arise at a stage `σ` are indexed in advance by a set of cardinality at most `θ⁺`, the same for all stages, and
the argument of Lemma 5.2 assigns every pair (stage, index) to a later stage (`exists_bookkeeping`).

## 10. Systems of equations as extension problems

A solution of a system `Σ` over `N` in an overgroup gives a group `L ≥ K`, where `K ≤ N` is generated by the
coefficients of `Σ`; so one has to embed `L` over `K`, and this is done by `N *_K L`. There may be too many groups
`L`, so they cannot be enumerated. In `EC/Tasks.lean` the systems over `N` are enumerated instead (there are at most
`μ^{<κ} = μ` of them if `|N| ≤ μ`), and one extension problem is chosen for each solvable system. The result
(`exists_tasks`) is that `M` is `κ`-existentially closed as soon as every subset of `M` with fewer than `κ` elements
is contained in a subgroup `N ≤ M` with `|N| ≤ μ` whose problems are solved in `M`.

*Overgroups.* The definition of existentially closed group quantifies over the overgroups which are in the same
universe as `G`. This is no restriction (`IsKappaExistentiallyClosed.solvable_of_overgroup`): a solution `b` in an
overgroup `H` belonging to any other universe gives the homomorphism `G * F(X) → H`; its image is isomorphic to a
quotient of `G * F(X)`, which is in the universe of `G`.

## 11. Lemma 3.7 and the existence of `κ`-existentially closed groups

The paper constructs `E` in `ω` steps, each of which is a chain of length `χ`. In Lean there is one chain of length
`χ`, in which the systems over the `α`-th group are assigned to stages `≥ α`. The construction uses only two
properties of the class to which the groups of the chain belong: it is closed under unions of chains, and the
extension problems can be solved in it (`InductiveClass`). It is applied twice.

* To the admissible extensions of `G ∗ F`, where `F` is free of rank `χ`: this gives Lemma 3.7 and, more generally,
  a `κ`-existentially closed group `E ≥ G` of cardinality `χ` with the same properties, for every infinite `κ ≤ χ`
  such that `χ^{<κ} = χ`, if `χ` is uncountable and the abelian subgroups of `G` have cardinality at most `κ`
  (`Ambient.exists_kappa_ecExtension`).
* To all the groups of cardinality at most `χ`: every group of cardinality at most `χ` embeds in a `κ`-existentially
  closed group of cardinality `χ`, if `χ^{<κ} = χ` (`exists_embedding_isKappaExistentiallyClosed`). By Proposition
  2.2 the condition is also necessary. So there is a `κ`-existentially closed group of cardinality `χ` if and only
  if `χ^{<κ} = χ` (`intro_exists_iff`), for all infinite cardinals `κ` and `χ`. The introduction of the paper quotes
  cases of this theorem from other articles.

## 12. The infinitary language

The paper quotes the theorem of Macintyre and Fischer: two existentially closed groups are `L_{∞ω}`-equivalent if
and only if they have the same finitely generated subgroups up to isomorphism. Mathlib has no infinitary logic. In
`Defs.lean` the formulas of `L_{∞ω}` with finitely many free variables are an inductive type, with conjunctions and
disjunctions of arbitrary families; truth is defined by recursion. `Infinitary.lean` proves:

* a back-and-forth system preserves all the formulas (`IsBackAndForth.realize_iff`). The isomorphisms between
  finitely generated subgroups of two existentially closed groups with the same finitely generated subgroups form
  such a system;
* equivalent groups have the same finitely generated subgroups: the isomorphism type of a group generated by
  `a₁, …, aₙ` is described by the formula `∃ x₁ … xₙ ⋀_w (w(x) = 1 or ≠ 1)`, where `w` runs over the words in `n`
  letters;
* conversely, the pairs of finite sequences which satisfy the same formulas form a back-and-forth system. If no
  `y ∈ H` satisfied the same formulas as a given `x ∈ G`, one could choose for each `y` a formula `φ_y` satisfied by
  `x` and not by `y`, and `∃ x ⋀_y φ_y` would distinguish the two sequences. This is Karp's theorem for groups
  (`infEquiv_iff_exists_isBackAndForth`); as a consequence, equivalent groups have the same countable subgroups.

## 13. Automorphisms of `κ`-existentially closed groups of cardinality `κ`

The introduction quotes a theorem of Kaya, Kuzucuoğlu, Longobardi and Maj: if `κ` is regular, a `κ`-existentially
closed group `G` of cardinality `κ` has `2^κ` automorphisms. It is needed to show that a complete
`ℵ₁`-existentially closed group has cardinality at least `ℵ₂`. The following proof (`EC/Automorphisms.lean`) was found
during the formalization; it has not been compared with theirs.

Let `(g_i)`, for `i < κ`, be an enumeration of `G`. For every `t : κ → {0, 1}` we construct by recursion elements
`w_i` and `a_i` of `G` such that, for `k ≤ i`, the conjugations by `w_i` and `w_k` coincide at the three elements
`g_k`, `w_k⁻¹ g_k w_k` and `a_k`. Then the inner automorphisms `x ↦ w_i x w_i⁻¹` are eventually constant at every
element, and so are their inverses; so they have a limit `F_t`, which is an automorphism of `G`.

At the stage `i` there are fewer than `κ` conditions on `w_i`, of the form `w x w⁻¹ = y`. Finitely many of them are
satisfied by some `w_k` with `k < i`. Hence all of them are satisfied by an element `v` of an overgroup `P` of `G`,
namely of a reduced power of `G`. In `P × S₃`, with two transpositions of `S₃`, one finds two elements `u₀`, `u₁`
which satisfy all the conditions and an element `a` with `u₀ a u₀⁻¹ ≠ u₁ a u₁⁻¹`. This is a system of fewer than `κ`
equations and one inequation, so it has a solution in `G`; we put `a_i = a` and `w_i = u_{t(i)}`. If `t ≠ t'` and
`i` is the first index at which they differ, then `F_t(a_i) ≠ F_{t'}(a_i)`. So `G` has at least `2^κ` automorphisms.

## 14. The presentation of a centralizer extension

The paper uses the equality `G *_A (A × ⟨z⟩) = ⟨G, z | [z, a] = 1 for all a ∈ A⟩`. In Lean a centralizer extension
is defined by the left side. The universal property is proved first (`IsCentralizerExtension.exists_hom`): every
homomorphism `φ : G → V`, with an element `v ∈ V` which centralizes `φ(A)`, extends to `⟨G, z⟩` with `z ↦ v`. The
presentation follows in both directions (`isCentralizerExtension_iff_ker_eq`).
