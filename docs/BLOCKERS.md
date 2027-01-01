# Obstructions and gaps

**No open obstruction.** Every numbered result of the paper is proved in Lean.

**No gap was found in the paper.** Every proof of the paper could be carried out, or replaced by another proof of
the same statement. The formalization suggested some small changes of the text, which are listed at the end. The
differences between the proofs are described in [NEW_MATHEMATICS.md](NEW_MATHEMATICS.md).

The following points required a decision. None of them changes the meaning of a statement.

| Point | What was done |
|---|---|
| Mathlib has no Bass–Serre theory: no tree of an amalgamated product, no elliptic and hyperbolic elements, no results on groups which fix an end of a tree. | Lemmas 3.1 and 3.2, in whose proofs the paper uses it, are proved with reduced expressions. Lemma 3.2 is proved in full, including the case of an abelian group whose elements are all elliptic without a common fixed vertex. |
| Mathlib has no infinitary logic and no existentially closed groups. | Both are defined in `Defs.lean`. The theorem of Macintyre and Fischer, which the paper quotes, and Karp's theorem for groups are proved in `Infinitary.lean`. |
| The paper identifies extensions with groups on prescribed underlying sets, and takes unions. | All the groups of a construction are subgroups of one ambient group, whose existence is proved (`exists_ambient`). |
| The definition of existentially closed group quantifies over all overgroups, which in Lean belong to a universe. | The definition uses the overgroups in the universe of the group; it is proved that the systems which are solvable in an overgroup belonging to any other universe are solvable in the group too (`Paper/Universes.lean`). |
| Proposition 2.2 of the paper uses `2^μ ≤ λ`, quoted from another article. | Another proof, which does not need it. The inequality is then a corollary. |
| The introduction asserts more than the numbered results: lower bounds for the cardinality of `κ`-existentially closed groups, a lower bound for the cardinality of a complete `ℵ₁`-existentially closed group, the role of the five elements in further overgroups. | These assertions are formalized too, with the theorems from the literature on which they depend (`Paper/Introduction.lean`, `rigid_extension_determines`). |

## Changes from version 1 to version 2 of the paper

The formalized statements are those of [version 2](https://arxiv.org/abs/2612.00501v2). They differ from those of
[version 1](https://arxiv.org/abs/2612.00501v1), with which the formalization began, in the following points.

| Place | Change | Reason |
|---|---|---|
| Introduction | "Hence `ℵ₂` is the least cardinality that a complete `ℵ₁`-existentially closed group can have" has become "Hence a complete `ℵ₁`-existentially closed group has cardinality at least `ℵ₂`" | This is what has been proved at that point (`intro_aleph_two_le`). A group of cardinality `ℵ₂` exists if and only if `2^ℵ₀ ≤ ℵ₂`, as the paper says immediately after (`intro_aleph_two_isLeast`) |
| Lemma 5.2 | The hypothesis `χ ≥ ℵ₀` has been written | It was clear from the context; for a finite `χ` the statement is false (`lem_bk_iff_aleph0_le`) |
| Lemma 3.7 | The bounds `\|I\|, \|J\| ≤ χ` have been removed | They are not used in the proof |
| Lemmas 4.4 and 4.6, Propositions 4.5 and 4.7 | The hypothesis that `χ` is regular has been removed | It is not needed: see [NEW_MATHEMATICS.md](NEW_MATHEMATICS.md), Section 5 |
| Proof of Lemma 4.4 | The regularity of `χ` was used for the bounds on `A_ξ` and `D_ξ` at the limit stages. Now they are obtained by counting: `\|A_ξ\| ≤ max(\|ξ\|, ℵ₀) < χ` and `\|D_ξ\| ≤ \|ξ\| < χ` | Consequence of the previous change |
