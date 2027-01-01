# Complete existentially closed groups at successor cardinals: a formalization in Lean 4

[![CI](https://github.com/mattia-brescia/CompleteEC/actions/workflows/ci.yml/badge.svg)](https://github.com/mattia-brescia/CompleteEC/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25834860.svg)](https://doi.org/10.5281/zenodo.25834860)

This repository contains a complete formalization, checked by the kernel of Lean 4, of the paper

> M. Brescia, *Complete existentially closed groups at successor cardinals*,
> [arXiv:2612.00501](https://arxiv.org/abs/2612.00501).

The statements are those of version 2 of the paper. The few differences from version 1 are listed in
[docs/BLOCKERS.md](docs/BLOCKERS.md).

A group is *complete* if its center is trivial and all its automorphisms are inner. The two main theorems do not
need additional hypotheses such as CH, GCH or ◇:

* for every regular cardinal `κ > ℵ₀` there is a complete existentially closed group of cardinality `κ⁺`, all of
  whose abelian subgroups are countable; if `2^ℵ₀ ≤ κ⁺`, it can be chosen to contain a copy of every finitely
  generated group;
* for a cardinal `κ > ℵ₀` and a regular cardinal `θ ≥ κ`, there is a complete `κ`-existentially closed group of
  cardinality `λ = θ⁺` if and only if `λ^{<κ} = λ`; in this case it can be chosen so that all its maximal abelian
  subgroups have cardinality `κ`.

In Lean ([`Paper/Main.lean`](lean/ECGroups/Paper/Main.lean)):

```lean
theorem thm_shelah_type (κ : Cardinal.{u}) (hκ : ℵ₀ < κ) (hreg : κ.IsRegular) :
    (∃ (M : Type u) (_ : Group M), IsCompleteGroup M ∧ IsExistentiallyClosed M ∧ #M = succ κ ∧
      ∀ A : Subgroup M, IsMulCommutative A → Countable A) ∧
    ((2 : Cardinal.{u}) ^ (ℵ₀ : Cardinal.{u}) ≤ succ κ →
      ∃ (M : Type u) (_ : Group M), IsCompleteGroup M ∧ IsExistentiallyClosed M ∧ #M = succ κ ∧
        (∀ A : Subgroup M, IsMulCommutative A → Countable A) ∧ ContainsAllFG M)

theorem thm_kappa_ec_complete (κ θ : Cardinal.{u}) (hκ : ℵ₀ < κ) (hθ : κ ≤ θ) (hreg : θ.IsRegular) :
    ((∃ (N : Type u) (_ : Group N), IsCompleteGroup N ∧ IsKappaExistentiallyClosed κ N ∧
        #N = succ θ) ↔ succ θ ^< κ = succ θ) ∧
    (succ θ ^< κ = succ θ →
      ∃ (N : Type u) (_ : Group N), IsCompleteGroup N ∧ IsKappaExistentiallyClosed κ N ∧
        #N = succ θ ∧
        ∀ A : Subgroup N, Maximal (fun A : Subgroup N => IsMulCommutative A) A → #A = κ)
```

All the numbered results of the paper are formalized, with their corollaries, and also the assertions which the
author makes without a number, in the introduction and between the results. The theorems of other authors which the
paper only mentions as background are not included, nor are the facts on groups acting on trees recalled at the end
of Section 2, which the proofs in Lean do not need; see the end of [docs/STATEMENTS.md](docs/STATEMENTS.md). There
is no `sorry` in the library (in [`lean/Challenge/Main.lean`](lean/Challenge/Main.lean), which contains only the
definitions and the statements, `sorry` stands for the proofs), and the only axioms are the three standard ones of
Lean (`propext`, `Classical.choice`, `Quot.sound`).

## Installation

Clone the repository and enter it; all the commands below are given from its root directory.

```bash
git clone https://github.com/mattia-brescia/CompleteEC.git
```

```bash
cd CompleteEC
```

[Install Lean](https://lean-lang.org/install/) (that is, `elan`); the right version, Lean 4.37.1, is then downloaded
automatically. Mathlib is pinned to the commit of its release `v4.37.1`.

```bash
(cd lean && lake exe cache get)
```

This downloads Mathlib already compiled (about 8 GB on disk).

## Compilation

```bash
(cd lean && lake build)
```

It takes about a minute on a recent computer.

## Verification

```bash
scripts/verify.sh
```

The script compiles a clean copy of the sources and checks the versions, the absence of forbidden constructs, the
axioms of all the declarations and the graph of the dependencies; then it compares the statements with those of
`lean/Challenge/Main.lean`, which imports only Mathlib, and gives all the public theorems, with everything of Mathlib
on which they depend, to six proof checkers. It takes a few minutes, and needs `git` and Python 3.9 or later. On file
systems without copy-on-write, for instance ext4, it also needs 8 GB of free space, by default in the directory which
contains the repository. See
[docs/VERIFY.md](docs/VERIFY.md), which also explains what has to be read by a person: the definitions and the
statements.

## Contents

| | |
|---|---|
| [`lean/ECGroups/Defs.lean`](lean/ECGroups/Defs.lean) | all the definitions which occur in the statements |
| [`lean/ECGroups/Paper/`](lean/ECGroups/Paper) | the results of the paper, with their statements; the numbered ones are named after the labels of the LaTeX source |
| the rest of [`lean/ECGroups/`](lean/ECGroups) | the proofs: `Amalgam` (reduced expressions, amalgamated products), `Free` (free elements), `Ambient` (the group in which the constructions are made), `Admissible` (the extensions which occur in the chains), `Rigidity` (Section 4), `Criterion` (Proposition 5.3), `EC` (existentially closed groups), `SetTheory`, `Construction` (the transfinite constructions), `Infinitary` (the language `L_{∞ω}`) |
| [`lean/Challenge/Main.lean`](lean/Challenge/Main.lean) | the definitions and the statements in one file, with `sorry` instead of the proofs, for `lake comparator` |
| [`lean/Tests/`](lean/Tests) | the definitions compared with literal ones; examples and counterexamples; almost all the numbered results stated again in elementary terms |
| [`lean/Audit.lean`](lean/Audit.lean), [`lean/Audit/`](lean/Audit) | axioms of the results and of all the declarations; dependencies between the results; list of the theorems which are given to the proof checkers |
| [`docs/STATEMENTS.md`](docs/STATEMENTS.md) | **correspondence between the paper and Lean**, result by result, with all the differences |
| [`docs/DEPENDENCIES.md`](docs/DEPENDENCIES.md) | graph of the dependencies, computed from the compiled proofs |
| [`docs/NEW_MATHEMATICS.md`](docs/NEW_MATHEMATICS.md) | the proofs which differ from those of the paper |
| [`docs/AUDIT.md`](docs/AUDIT.md) | independent comparison of the statements with the paper; findings and what was done |
| [`docs/BLOCKERS.md`](docs/BLOCKERS.md), [`docs/PROGRESS.md`](docs/PROGRESS.md) | obstructions; state of every result |
| [`docs/AI.md`](docs/AI.md) | contributions of artificial intelligence |

## What is whose

* **Results of the paper.** The theorems, the definitions and the strategy of the proofs are those of the paper. Its
  last section says what is due to the author and what to models of OpenAI.
* **Proofs of the paper.** Most of Sections 4, 5, 6 and 7 is formalized along the lines of the paper.
* **Other proofs.** Some proofs are different, mostly because Mathlib has no Bass–Serre theory and no infinitary
  logic: the preservation results for amalgamated products use reduced expressions instead of the action on a tree;
  the bound on the abelian subgroups of an amalgamated product is obtained by counting commuting elements;
  Proposition 2.2 is proved by coding a function with two elements of the group; the two main theorems are deduced
  from a single construction inside an ambient group of permutations. They are described in
  [docs/NEW_MATHEMATICS.md](docs/NEW_MATHEMATICS.md).
* **Known results.** The theorem of Macintyre and Fischer on `L_{∞ω}`-equivalence, which the paper quotes, is proved
  here, since it is used. So are the existence theorem for `κ`-existentially closed groups (Kaya, Kegel and
  Kuzucuoğlu; Corson and Shelah) and the theorem of Kaya, Kuzucuoğlu, Longobardi and Maj on their automorphisms, on
  which some remarks of the introduction depend.
* **Implementation.** The Lean code, the scripts and the documentation were written by Claude (Anthropic) on the
  instructions of the author: see [docs/AI.md](docs/AI.md).

## Citation

The repository is archived on Zenodo, with DOI [10.5281/zenodo.25834860](https://doi.org/10.5281/zenodo.25834860) for all its
versions. The data for a citation are in [`CITATION.cff`](CITATION.cff); GitHub shows them under "Cite this repository".
Please cite the paper too.

## License

Apache License 2.0 (see [LICENSE](LICENSE)).
