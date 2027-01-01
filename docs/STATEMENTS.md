# Statement contract

This file says which Lean declaration states each numbered result of the paper, and what has been changed in the
wording. The source is [arXiv:2612.00501v2](https://arxiv.org/abs/2612.00501v2); the labels are those of its
LaTeX source. The changes from version 1 are listed in [BLOCKERS.md](BLOCKERS.md).

The exact Lean statements, with all the definitions on which they depend, are in `lean/Challenge/Main.lean`, a file
which imports only Mathlib. The library proves theorems with the same names, and `scripts/check_proofs.sh`, the last
step of `scripts/verify.sh`, checks with `lake comparator` that the statements and the definitions are the same.

Rules: a conclusion is never weakened and a hypothesis is never strengthened. Where a hypothesis of the paper is not
needed it may be dropped, and this is recorded below. A statement marked "literal" says what the paper says, in the
conventions of the next section.

## Conventions

| Paper | Lean |
|---|---|
| groups, cardinals, ordinals | `Type u` with `[Group G]`, `Cardinal.{u}`, `Ordinal.{u}`, for an arbitrary universe `u` |
| `G ≤ H` | `G H : Subgroup U` with `G ≤ H`, for a group `U : Type u`. Taking `U = H` one has the statement for abstract groups |
| "there is a group `E ≥ G`" | a group `E : Type u` and an injective homomorphism `e : G →* E` |
| `\|X\|` | `#X` |
| `κ⁺` | `succ κ`; the ordinal `κ⁺` is `(succ κ).ord` |
| `λ^{<κ}` | `λ ^< κ` (`Cardinal.powerlt`), the supremum of `λ ^ μ` for `μ < κ` |
| `cf(γ)` | `γ.cof` |
| regular cardinal | `Cardinal.IsRegular`: infinite, and equal to its cofinality |
| `x^g`, `B^x ≤ G` | `g⁻¹ * x * g`; `∀ b ∈ B, x⁻¹ * b * x ∈ G` |
| `P = G *_K L` | `IsAmalgam G L K`, and `P` is the subgroup `G ⊔ L` |
| `C_G(X) ⊆ R` | `∀ x ∈ G, (∀ c ∈ X, x * c = c * x) → x ∈ R`, or `G ⊓ Subgroup.centralizer X ≤ R` |
| abelian subgroup | `IsMulCommutative D` |
| countable | `Countable D`: finite or countably infinite, as in the paper |
| chain `(G_α)_{α<δ}` | a function `G : Ordinal → Subgroup U`; its values at the ordinals `α ≥ δ` are never used |
| `⋃_{α<δ} G_α` | `chainUnion δ G` |

**Universes** (`Paper/Universes.lean`). The definitions of existentially closed and of `κ`-existentially closed
group quantify over the overgroups in the universe of the group. This is not a restriction: the systems which are
solvable in an overgroup belonging to any other universe are solvable in the group too (`def_ec_universe`,
`def_kappa_ec_universe`). Finitely generated groups are countable, so in `ContainsAllFG` it is enough to consider
those in `Type` (`def_containsAllFG_universe`). In `InfEquiv.{u, v, w} G H` the conjunctions and the disjunctions are
indexed by types in `Type w`; for `w` not less than `u` and `v` the relation does not depend on `w` and is the one of
the paper, where the families have any size, and it implies the relation for the other values of `w`
(`def_infEquiv_universe`). The results of the paper which contain it are proved for every `w`, except
`intro_countable_subgroups`, whose hypothesis is the relation of the paper.

**No set-theoretic hypothesis** is used besides those written in the statements. In particular CH, GCH and `◇` do
not occur, and nothing replaces them.

## Definitions

All the definitions which occur in the statements are in `lean/ECGroups/Defs.lean`.

| No. | Label | Lean | Remarks |
|---|---|---|---|
| 2.1 | – | `EqSystem`, `evalWord`, `EqSystem.SolvableIn`, `IsKappaExistentiallyClosed`, `IsExistentiallyClosed` | An equation or an inequation is a word `w` of the free product `G ∗ F(X)`, read as `w = 1` or `w ≠ 1`. The number of variables, of equations and of inequations are all `< κ`. `IsExistentiallyClosed` is the finitary notion, and is used where the paper says "existentially closed" (1.1, 1.2, 3.7); `IsKappaExistentiallyClosed κ` is the infinitary one, and is used where the paper says "`κ`-existentially closed". For `κ = ℵ₀` they coincide (`isKappaExistentiallyClosed_aleph0_iff`) |
| 2.3 | `def:small` | `IsSmallIn X G` | literal |
| 2.4 | `def:relations` | `SmLE`, notation `G ≤ₛₘ H` | literal |
| 2.5 | – | `TrLE`, notation `B ≤ₜᵣ H` | literal |
| 4.1 | `def:FR` | `FreeOver K c`, `FreeExtensionProperty χ H` | `FreeOver K c` says that the canonical homomorphism from the free product of `K` and an infinite cyclic group, which maps the generator to `c`, is injective. `freeOver_iff`: this holds if and only if `c` has infinite order and `⟨K, c⟩ = K *_1 ⟨c⟩`. The property includes `#H = χ`, as in the paper |
| – | – | `IsInner f`, `IsCompleteGroup` | trivial center, and every automorphism is inner. The inner automorphisms of Mathlib are the maps `x ↦ g x g⁻¹`, those of the paper the maps `x ↦ g⁻¹ x g`: they are the same automorphisms |
| – | – | `ExistsCompleteKappaEC κ μ` | there is a complete `κ`-existentially closed group of cardinality `μ` (1.4, 1.5) |
| – | – | `ContainsAllFG M` | every finitely generated group embeds in `M` (1.1, 1.2) |
| – | – | `IsFreeOfRank A χ` | `A` is a free group of rank `χ`: it has a basis of cardinality `χ` |
| – | – | `autImage f A` | the subgroup `f(A)`, where `f ∈ Aut(H)` and `A ≤ H` |
| – | – | `IsAmalgam G L K` | `K ≤ G`, `K ≤ L`, and the canonical homomorphism from `Monoid.PushoutI` (the amalgamated product of Mathlib) to `U` is injective. Its image is `G ⊔ L` |
| – | – | `IsCentralizerExtension G A z` | `z` centralizes `A`, `z^n ∉ A` for every integer `n ≠ 0`, and `⟨G, z⟩ = G *_A ⟨A, z⟩`. Under the first two conditions `⟨A, z⟩ = A × ⟨z⟩` with `z` of infinite order |
| – | – | `IsContinuousChain δ G`, `chainUnion δ G` | increasing, and `G γ` is the union of the preceding groups at every limit `γ < δ`; the union of the chain |
| – | – | `InfFormula`, `InfEquiv` | formulas of `L_{∞ω}`: conjunctions and disjunctions of arbitrary families (indexed by types of an arbitrary universe `w`), and quantifiers over one variable. `InfEquiv G H`: the same sentences in the language of groups are true in `G` and in `H` |

## Numbered results

### Introduction (`Paper/Main.lean`)

**Theorem 1.1**, `thm:shelah-type` — `thm_shelah_type`. Hypotheses: `κ > ℵ₀` regular. Conclusion: there is a
complete existentially closed group of cardinality `κ⁺` whose abelian subgroups are all countable; if `2^ℵ₀ ≤ κ⁺`,
there is such a group containing a copy of every finitely generated group. Literal.

**Corollary 1.2**, `cor:shelah-type` — `cor_shelah_type`. Hypotheses: `κ > ℵ₀` regular, `2^ℵ₀ ≤ κ⁺`. Conclusion: the
group `M` of Theorem 1.1 satisfies `M ≡_{∞ω} G` for every existentially closed `G` containing a copy of every
finitely generated group, and for every `μ`-existentially closed `G` with `μ > ℵ₀`. There is one group `M` for all
the groups `G`. These belong to an arbitrary universe, and `M` is the same for all universes
(`cor_shelah_type_universe`). The theorem of Macintyre and Fischer, which the paper quotes, is proved:
`IsExistentiallyClosed.infEquiv_iff`.

**Theorem 1.3**, `thm:kappa-ec-complete` — `thm_kappa_ec_complete`. Hypotheses: `κ > ℵ₀`, `θ ≥ κ` regular; `κ` can
be singular. Conclusion: a complete `κ`-existentially closed group of cardinality `θ⁺` exists if and only if
`(θ⁺)^{<κ} = θ⁺`; in this case there is one whose maximal abelian subgroups all have cardinality exactly `κ`.
Literal.

**Corollary 1.4**, `cor:zfc-existence` — `cor_zfc_existence`. Hypothesis: `κ > ℵ₀`. Conclusion: the conjunction of
the five existence statements of the paper, each with its own hypotheses, and of the negative answer to Question
20.40 for every uncountable regular `κ`: there are `μ > κ` and a complete `κ`-existentially closed group `G` of
cardinality `μ` with `|Aut G| ≠ 2^μ`. Literal. Regularity of `κ` when `κ^{<κ} = κ` is proved
(`isRegular_of_powerlt_eq`), not assumed.

**Corollary 1.5**, `cor:aleph-two` — `cor_aleph_two`. Literal, in every universe.

### Unnumbered assertions of the introduction (`Paper/Introduction.lean`)

The theorems which these assertions use, and which the paper quotes from the literature, are proved.

| Lean | Content |
|---|---|
| `intro_countable_subgroups` | groups which are `L_{∞ω}`-equivalent have the same countable subgroups up to isomorphism (the consequence of Karp's theorem) |
| `intro_infEquiv_iff` | theorem of Macintyre and Fischer: two existentially closed groups are `L_{∞ω}`-equivalent if and only if they have the same finitely generated subgroups up to isomorphism |
| `intro_exists_iff` | for infinite `κ`, `χ` there is a `κ`-existentially closed group of cardinality `χ` if and only if `χ^{<κ} = χ` (the paper quotes cases of this from Corson and Shelah and from Kaya, Kegel and Kuzucuoğlu) |
| `intro_mk_mulAut` | theorem of Kaya, Kuzucuoğlu, Longobardi and Maj: if `κ` is regular, a `κ`-existentially closed group of cardinality `κ` has `2^κ` automorphisms |
| `intro_countable_of_free` | if every subgroup of uncountable regular cardinality of a group contains a free subgroup of the same cardinality, then the abelian subgroups of the group are countable |
| `intro_countable_abelian` | for every uncountable cardinal `χ` there is an existentially closed group of cardinality `χ` whose abelian subgroups are all countable |
| `intro_succ` | the case `θ = κ` of Theorem 1.3: a complete `κ`-existentially closed group of cardinality `κ⁺`, if `κ > ℵ₀` is regular and `(κ⁺)^{<κ} = κ⁺` |
| `intro_mulAut` | a complete group `G` is isomorphic to `Aut(G)` |
| `intro_cardinal_arithmetic` | the four facts of cardinal arithmetic which precede Corollary 1.4 |
| `intro_aleph_two_powerlt` | `ℵ₂^{<ℵ₁} = ℵ₂^{ℵ₀} = max(ℵ₂, 2^{ℵ₀})` |
| `intro_lower_bound` | every `κ`-existentially closed group has cardinality at least `2^{<κ}` |
| `intro_lower_bound_singular` | if `κ` is singular, its cardinality `λ` satisfies `λ^κ = λ` and `λ ≥ 2^κ` |
| `intro_optimal` | Corollary 1.4 gives a cardinality within two cardinal successors of the lower bound |
| `intro_powerlt_self` | if `κ > ℵ₀` and `κ^{<κ} = κ`, then `κ` is regular, `2^ℵ₀ ≤ κ`, and there is a `κ`-existentially closed group of cardinality `κ`, to which the group `M` of Corollary 1.2 is equivalent |
| `intro_continuum_le` | an `ℵ₁`-existentially closed group has cardinality at least `2^ℵ₀ ≥ ℵ₁` |
| `intro_aleph_one` | one of cardinality `ℵ₁` exists if and only if CH holds; it has `2^ℵ₁` automorphisms and is not complete |
| `intro_aleph_two_le` | a complete `ℵ₁`-existentially closed group has cardinality at least `ℵ₂` |
| `intro_aleph_two_isLeast` | `ℵ₂` is the least cardinality of a complete `ℵ₁`-existentially closed group if and only if `2^ℵ₀ ≤ ℵ₂`. It follows from the lower bound `intro_aleph_two_le` and from Corollary 1.5 |
| `intro_aleph_two` | an `ℵ₁`-existentially closed group of cardinality `ℵ₂` exists if and only if `2^ℵ₀ ≤ ℵ₂` |
| `intro_continuum_eq_aleph_two` | if `2^ℵ₀ = ℵ₂`, there are complete `ℵ₁`-existentially closed groups of cardinality `ℵ₂`, and none, complete or not, of cardinality `ℵ₁` |
| `intro_aleph0` | for `κ = ℵ₀` and `θ` regular uncountable, there is a complete `κ`-existentially closed group of cardinality `θ⁺` |

The assertion on the five elements is `rigid_extension_determines` (Section 4). The abstract says that `M` can be
chosen to be equivalent to every `κ`-existentially closed group: this is a case of Corollary 1.2, since `κ > ℵ₀`.

### Section 2 (`Paper/Section2.lean`)

**Proposition 2.2**, `prop:necessity` — `prop_necessity`. Literal: `κ` infinite, `G` infinite.

The remarks after Definition 2.1 are `sec2_isExistentiallyClosed` and `sec2_center_eq_bot`; those after Definitions
2.4 and 2.5 are `SmLE.trans`, `SmLE.iSup` (for a nonempty directed family, in particular for a chain indexed by any
nonempty linearly ordered set), `SmLE.chainUnion` (for a chain indexed by an ordinal `δ ≠ 0`), `SmLE.of_retract`,
`TrLE.normalizer_eq`, `TrLE.centralizer_eq`.

### Section 3 (`Paper/Section3.lean`)

In 3.1–3.4, `G`, `L`, `K` are subgroups of a group `U` with `⟨G, L⟩ = G *_K L`. In 3.5, `G` and `A` are subgroups of
`U` and `z` is an element of `U` such that `⟨G, z⟩` is a centralizer extension of `G` over `A`.

| No. | Label | Lean | Remarks |
|---|---|---|---|
| 3.1 | `lem:first-edge` | `lem_first_edge` | literal |
| 3.2 | `lem:abelian-amalgam` | `lem_abelian_amalgam` | literal: every abelian subgroup, not only maximal ones, and `τ` any infinite cardinal |
| 3.3 | `prop:finite-amalgam` | `prop_finite_amalgam` | literal, (i)–(iv) |
| 3.4 | `prop:small-amalgam` | `prop_small_amalgam` | the first assertion, (i) and (ii). In (ii) the subgroup is called `B` as in the first assertion |
| – | before 3.5 | `centralizerExtension_presentation` | `G *_A (A × ⟨z⟩) = ⟨G, z \| [z, a] = 1, a ∈ A⟩`: `⟨G, z⟩` is a centralizer extension of `G` over `A` if and only if the kernel of `G ∗ ⟨t⟩ → U`, `t ↦ z`, where `⟨t⟩` is an infinite cyclic group, is the normal closure of the commutators `[t, a]` |
| 3.5 | `prop:centralizer-extension` | `prop_centralizer_extension` | literal, (i)–(iv) |
| 3.6 | `lem:limit-abelian` | `lem_limit_abelian` | literal |
| 3.7 | `lem:ec-extension` | `lem_ec_extension` | "`E` contains a subgroup of the form `G ∗ F`" is `IsAmalgam e.range F ⊥` with `F` free of rank `χ` |

### Section 4 (`Paper/Section4.lean`)

| No. | Label | Lean | Remarks |
|---|---|---|---|
| – | after `def:FR` | `def_FR_remark` | the elements free over `K` generate `H` |
| 4.2 | `lem:pair-normal-form` | `lem_pair_normal_form` | literal; `A ∗ F(c, d)` is `Monoid.Coprod A (FreeGroup (Fin 2))` |
| 4.3 | `lem:generic-escape` | `lem_generic_escape` | literal; "of infinite order" is part of `FreeOver` |
| 4.4 | `lem:separation` | `lem_separation` | the hypothesis `B_ν ≤ G` is not used in the proof, and is therefore called `_hB` |
| 4.5 | `prop:automorphism-extension` | `prop_automorphism_extension` | `G⁺` is a group `P` with an injective `e : G →* P` such that `P = ⟨e(G), z⟩` is a centralizer extension of `e(G)` over `e(A)`. In (iv)(b) the group `R` is arbitrary, not fixed in advance |
| – | beginning of Section 4 | `exists_extension_not_extends` | under the hypotheses of 4.5, `G` has an extension to which `f` does not extend as an automorphism |
| 4.6 | `lem:rigid-family` | `lem_rigid_family` | the hypotheses `H ≤ G` and `B_ν ≤ G` are not used in the proof, and are therefore called `_hHG` and `_hB` |
| 4.7 | `prop:rigid-extension` | `prop_rigid_extension` | `C_H(z_i)` is the subgroup of the elements of `H` whose image in `E` commutes with `z_i`. The identities on which the proof is based are theorems of the library: `C_{E_{i-1}}(z_i) = D_i`, for the group `E_{i-1}` to which `z_i` is adjoined, is `IsCentralizerExtension.commute_iff`; `C_G(z_i) = D_i` in the last group `E`, whence `C_H(z_i) = D_i`, is `Ambient.exists_iterated_centralizerExtension` |
| – | introduction, abstract | `rigid_extension_determines` | under the hypotheses of 4.7: in every overgroup of `E`, two automorphisms which leave `H` invariant and coincide on `z₁, …, z₅` coincide on `H` |

### Section 5 (`Paper/Section5.lean`)

| No. | Label | Lean | Remarks |
|---|---|---|---|
| 5.1 | `lem:free-extension-chain` | `lem_free_extension_chain` | literal, `χ ≥ ℵ₀` regular |
| 5.2 | `lem:bk` | `lem_bk` | literal. For a finite `χ` the statement would be false (take `γ` constant, equal to the largest element of `χ⁺`) |
| – | before 5.3 | `sec5_exists_stage` | the pairs `(γ, w)`, where `w` is a 5-tuple of elements of `⋃ X_α`, can be assigned to distinct stages `α > γ` such that the entries of `w` belong to `X_α`. For all `γ < χ⁺`, not only those of cofinality `χ`, and for sets `X_α` of cardinality at most `χ⁺` |
| – | before 5.3 | `sec5_automorphism_unique` | with the elements `z_i` of 4.7, for given `w_1, …, w_5` at most one automorphism `f` of `H` satisfies `f(C_H(z_i)) = C_H(w_i)` for every `i` |
| – | before 5.3 | `sec5_restriction` | the restriction to `H` of an automorphism `F` which leaves `H` invariant satisfies this condition for `w_i = F(z_i)` |
| 5.3 | `prop:completeness-criterion` | `prop_completeness_criterion` | literal. In (iii), "`f` extends to an automorphism `F` of `G`" is written with elements: `F(x) = f(x)` for `x ∈ G_γ` |

### Sections 6 and 7

These sections are the proofs of Theorems 1.1 and 1.3. The constructions are `exists_chain`
(`Construction/Chain.lean`) and `master` (`Construction/Master.lean`); nothing about the existence of the chains is
assumed. The final remark of Section 7, that `κ` is the smallest possible cardinality of a maximal abelian subgroup
of a `κ`-existentially closed group, is `sec7_le_card_of_maximal`.

### Assertions inside the proofs

Some assertions of independent interest, which the paper makes inside a proof, are theorems of the library too,
although they are not among the results listed above.

| Paper | Lean |
|---|---|
| proof of 1.2: a `κ`-existentially closed group with `κ > ℵ₀` contains a copy of every countable group | `IsKappaExistentiallyClosed.exists_embedding`: of every group with fewer than `κ` elements |
| proof of 2.2: isomorphisms between small subgroups are induced by conjugations | `IsKappaExistentiallyClosed.exists_conj` |
| proof of 3.3: `⟨G₀, L⟩ = G₀ *_K L` and `⟨G₀, L⟩ ∩ G = G₀`, if `K ≤ G₀ ≤ G` | `IsAmalgam.of_le`, `IsAmalgam.sup_inf_left` |
| proof of 4.7: the centralizers of the five elements | see the remark on 4.7 |
| Section 6: there are at most `2^ℵ₀` finitely generated groups up to isomorphism | `exists_fg_family` |

## Cardinal arithmetic of the introduction (`SetTheory/CardinalArith.lean`)

| Paper | Lean |
|---|---|
| `ρ = 2^κ` satisfies `ρ^{<κ} = ρ` | `two_power_powerlt` |
| the same for `ρ = 2^{<κ}`, `κ` regular | `two_powerlt_powerlt` |
| `σ ≥ κ` and `σ^{<κ} = σ` imply `(σ⁺)^{<κ} = σ⁺` | `succ_powerlt` |
| `κ^{<κ} = κ` implies `2^{<κ} = κ` | `two_powerlt_eq_of_powerlt_eq` |
| `ℵ₂^{<ℵ₁} = ℵ₂^{ℵ₀} = max(ℵ₂, 2^{ℵ₀})` | `aleph_two_powerlt_aleph_one` |
| `ℵ₂^{<ℵ₁} = ℵ₂` if and only if `2^{ℵ₀} ≤ ℵ₂` | `aleph_two_powerlt_aleph_one_iff` |
| `λ^κ = λ` for `κ` singular and `λ^{<κ} = λ` | `power_eq_of_powerlt_eq_of_not_isRegular` |

## Literal versions (`lean/Tests/`)

The definitions of the library are chosen to be convenient for the proofs, and some of them are not worded as in the
paper. In `lean/Tests/` they are written again word by word, for abstract groups, and proved equivalent:

| Paper | Literal definition | Equivalence |
|---|---|---|
| complete group | `LiteralComplete` | `isCompleteGroup_iff_literalComplete` |
| Definition 2.1 | `LiteralKappaEC`, `LiteralEC` | `isKappaExistentiallyClosed_iff_literalKappaEC`, `isExistentiallyClosed_iff_literalEC` |
| Definitions 2.3, 2.4, 2.5 | `LiteralSmall`, `LiteralSmLE`, `LiteralTrLE` | `isSmallIn_top_iff_literalSmall`, `range_smLE_top_iff_literalSmLE`, `trLE_top_iff_literalTrLE` |
| `G *_K L` | `IsAmalgamatedProduct` | `isAmalgam_iff_isAmalgamatedProduct` |
| centralizer extension | `IsPresentedCentralizerExtension` | `isCentralizerExtension_iff_isPresentedCentralizerExtension` |
| Definition 4.1 | `LiteralFreeOver`, `LiteralFreeExtensionProperty` | `freeOver_iff_literalFreeOver`, `freeExtensionProperty_top_iff_literalFreeExtensionProperty` |
| `G ≡_{∞ω} H` | `LiteralInfEquiv` | `literalInfEquiv_iff_infEquiv` |
| copies of all finitely generated groups | `LiteralContainsAllFG` | `containsAllFG_iff_literalContainsAllFG` |
| `κ⁺`, `λ^{<κ}`, regular cardinal | `LiteralSucc`, `LiteralPowerlt`, `LiteralRegular` | `succ_eq_iff_literalSucc`, `powerlt_eq_iff_literalPowerlt`, `isRegular_iff_literalRegular` |

With these definitions the results are stated again, and deduced from those of the library:

| Results | Literal version | File |
|---|---|---|
| 1.1, 1.2 | `thm_shelah_type_literal`, `cor_shelah_type_literal` | `Tests/MainTheorems.lean` |
| 1.3, 1.4, 1.5 | `thm_kappa_ec_complete_literal`, `cor_zfc_existence_literal`, `cor_aleph_two_literal` | `Tests/MainTheorems.lean` |
| first sentence of the abstract | `abstract_first_sentence_literal` | `Tests/MainTheorems.lean` |
| 3.1, 3.2 | `lem_first_edge_literal`, `lem_abelian_amalgam_literal` | `Tests/Amalgam.lean` |
| 3.3, 3.4 | `prop_finite_amalgam_literal`, `prop_small_amalgam_literal` | `Tests/Amalgam.lean` |
| 3.5 | `prop_centralizer_extension_literal` | `Tests/CentralizerExtension.lean` |
| 3.6 | `lem_limit_abelian_literal` | `Tests/Chains.lean` |
| 3.7 | `lem_ec_extension_literal` | `Tests/ECExtension.lean` |
| 4.3, 4.4 | `lem_generic_escape_literal`, `lem_separation_literal` | `Tests/Rigidity.lean` |
| 4.5, 4.7 | `prop_automorphism_extension_literal`, `prop_rigid_extension_literal` | `Tests/Rigidity.lean` |
| 5.1, 5.3 | `lem_free_extension_chain_literal`, `prop_completeness_criterion_literal` | `Tests/Rigidity.lean` |

Proposition 2.2 and Lemmas 4.2, 4.6 and 5.2 are not repeated, since their statements in the library can be compared
directly with the paper.

## Not formalized

Results of other authors which the paper mentions as background and which none of its results uses: those of Shelah
in cardinality `ℵ₁`, of Shelah and Ziegler, of Giorgetta and Shelah, of Macintyre with `◇`, the theorem of Corson and
Shelah on groups of cardinality `2^μ` with `2^μ` automorphisms, and their Claim 12. The introduction observes that by
the first two each of the two properties in Theorem 1.1 can be obtained in ZFC. The part on the abelian subgroups is
proved here in another way (`intro_countable_abelian`); the part on completeness in cardinality `ℵ₁` is the theorem
of Shelah, and is not formalized.

The theory of groups acting on trees is not formalized either. The paper uses it in the proofs of Lemmas 3.1 and
3.2; the proofs in Lean use reduced expressions instead (see [NEW_MATHEMATICS.md](NEW_MATHEMATICS.md)).
