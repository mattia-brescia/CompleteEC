# Complete existentially closed groups: Lean 4 formalization

Goal: a complete, kernel-checked Lean 4 formalization of

> M. Brescia, *Complete existentially closed groups at successor cardinals*, arXiv:2612.00501.

The mathematical source is version 2 on arXiv; the changes from version 1 are listed in `docs/BLOCKERS.md`. The paper
is not in this repository.
The Lean project is in `lean/`. Documentation is in `docs/`.

## The contract (essential points of the author's mission statement)

1. **Scope.** All numbered definitions, lemmas, propositions, theorems and corollaries of the paper are formalized:
   both main theorems in full generality, the cardinality characterization, the preservation results for
   amalgamated products, smallness, transporters, abelian subgroups, centralizer extensions, the free extension
   property, the normal-form lemma, generic escape, separation, the five-subgroup lemma, the five-centralizer
   construction, the criterion for completeness, bookkeeping, the transfinite constructions, the infinitary
   equivalence, all the corollaries.
2. **Statements.** `docs/STATEMENTS.md` is the statement contract. Never weaken a conclusion or strengthen a
   hypothesis to make a proof easier; never change a theorem silently to hide a gap. Completeness = trivial center
   and every automorphism inner. κ-existential closure is the genuine infinitary notion. No CH, GCH, ◇ or any
   other set-theoretic hypothesis which is not in the paper. The regular/singular distinction and the exact
   cardinalities are preserved. All abelian subgroups ≠ maximal abelian subgroups. The infinitary equivalence is
   the one of `L_{∞ω}`, defined with formulas; back-and-forth is used only through a proved theorem.
3. **Proofs** may differ from those of the paper (new arguments are recorded in `docs/NEW_MATHEMATICS.md`).
   A dependency which is not in Mathlib has to be proved: a citation is not a proof. Genuine gaps of the paper
   are investigated, repaired and recorded in `docs/BLOCKERS.md`.
4. **Forbidden in the final project**: `sorry`, `admit`, `sorryAx`, new axioms, `native_decide`, hypotheses
   equivalent to the conclusion, type-class instances carrying results, `unsafe`/`implemented_by` tricks, changes
   to Lean or Mathlib. Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`.
5. **Verification.** `scripts/verify.sh` compiles a clean copy of the present sources, checks versions, looks for
   forbidden constructs, audits the axioms and gives all the public theorems, with everything on which they depend, to
   six proof checkers (`docs/VERIFY.md`). Evidence is always a build of the current source, never a stale artifact.
6. The work is finished only when every target is proved, the axiom audit is clean, the clean build succeeds and an
   independent audit of the statements against the paper has no open finding. Otherwise say exactly what is missing.
   Never present a partial formalization as complete.
7. Never push, publish or release anything without the author's explicit authorization.

## Working rules

* Lean 4.37.1, Mathlib at the commit pinned in `lean/lakefile.toml`. Never run `lake update`.
* Import `ECGroups.Prelude` (a list of Mathlib modules), not `Mathlib`: elaboration starts faster. If a Mathlib module
  is missing, add its import at the top of your own file.
* To check a file: `cd lean && lake env lean ECGroups/Path/File.lean`. Only the lead runs `lake build` while other
  agents are working. Scratch files go to `lean/Scratch/` (ignored by git), with a name starting with the name of the
  module on which you are working.
* While a module is under development its unproved statements end with `sorry`; the statements are frozen. Whoever
  finds that a statement is false or unusable reports it to the lead instead of changing it.
* Auxiliary lemmas go above their use, as `private theorem` or in a namespace, in the same file. Public
  statements keep their names. Docstrings are in English, short, in the terminology of the paper.
* Style: lines of at most 110 characters; no `set_option maxHeartbeats` larger than 400000 unless documented; prefer
  several short lemmas to one long proof; no non-terminal `simp` that is fragile, when it can be avoided cheaply.
* `scripts/results.json` lists the results of the paper, `scripts/internal.json` the main internal ones. After a change of
  a statement, of a definition or of these lists run `scripts/generate.py` (it writes `lean/ECGroups.lean`,
  `lean/Challenge/Main.lean`, `lean/Audit.lean`, `lean/Audit/Tests.lean`, `lean/Audit/Theorems.lean`,
  `lean/comparator.json`), then `lake build` and `scripts/dependencies.py`, and update `docs/STATEMENTS.md`. Quick
  checks: `scripts/check_text.py`, `scripts/check_proofs.sh`.
* `scripts/check_text.py` contains the lists of the attributes, opened namespaces, instances, notations and files which
  are allowed, and of the forbidden words. What is new has to be added there, after having understood that it is harmless.
* After every milestone update `docs/PROGRESS.md` and commit (message ending with
  `Co-Authored-By: Claude Opus 5.6 <noreply@anthropic.com>`).

## Architecture

* `Defs.lean`: all the definitions occurring in the statements of the paper. `Internal.lean`: auxiliary notions.
* Everything happens inside a group `U`; `G`, `L`, `K`, ... are subgroups of `U`, and `IsAmalgam G L K` means
  `⟨G, L⟩ = G *_K L`. Chains of groups are functions `Ordinal → Subgroup U`.
* `Ambient θ U`: a group in which every extension of groups of cardinality at most `θ` can be realized over a given
  "good" subgroup. It replaces direct limits and the identification of underlying sets.
* `Red G L K b c n x` (reduced expressions, `Amalgam/`) replaces the Bass--Serre tree.
* `KSmall κ`, `AbBound κ`, `Adm κ 𝓑 N P`: uniform versions, for `κ ≥ ℵ₀`, of smallness, of the bound on abelian
  subgroups, and of the properties preserved along the chains. `κ = ℵ₀` gives Theorem 1.1, `κ > ℵ₀` Theorem 1.3.
* `Construction/`: extensions at successor stages (`Steps`), general chains (`Chain`), the construction of both main
  theorems (`Master`), Lemma 3.7 (`ECExtension`), existence of `κ`-existentially closed groups (`Existence`).
* `EC/`: existentially closed groups; `EC/Automorphisms.lean`: those of cardinality `κ` have `2^κ` automorphisms.
* `Infinitary.lean`: back-and-forth systems, Karp's theorem for groups, theorem of Macintyre and Fischer.
* `Paper/`: the results with the statements of the paper; the numbered ones are named after the LaTeX labels, the
  assertions of the introduction are in `Paper/Introduction.lean`. `Paper/Universes.lean`: the choice of the universes
  in the definitions is harmless.
* `lean/Challenge/Main.lean`: all the definitions and statements in one file which imports only Mathlib (generated).
* `lean/Tests/`: literal versions of the definitions and of the results, examples and counterexamples. The library does
  not import them.

## State

See `docs/PROGRESS.md` (state of every result) and `docs/DEPENDENCIES.md` (graph).
