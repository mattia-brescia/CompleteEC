# Independent audit

The proofs are checked by programs ([VERIFY.md](VERIFY.md)). What no program can check is that the formal
definitions and statements are those of the paper. This file reports how they were examined, what was found, and
what was done.

**Who.** The auditors were instances of Claude (Anthropic) which had not taken part in the formalization. They
received the manuscript, the sources and the instruction to look for defects: weakened conclusions, additional
hypotheses, vacuous or different definitions, lost cases, assumed objects, false claims in the documentation.
**After the audits the author has compared the statements with the paper, and found that they agree.** A reader who
wants to do the same has to read [`lean/Challenge/Main.lean`](../lean/Challenge/Main.lean) with [STATEMENTS.md](STATEMENTS.md).

The audits concern version 1 of the paper on arXiv. The small changes made in version 2, some of them because of the
audits, are listed in [BLOCKERS.md](BLOCKERS.md).

## Methods

* *By area.* In the first audit seven auditors examined the definitions, the theorems of the introduction, Sections 2
  and 3, Sections 4 and 5, the notions of model theory, the integrity of the proofs and of the verification scripts,
  and the coverage of the paper line by line.
* *Blind translation.* One auditor translated `Challenge/Main.lean` into ordinary language without seeing the paper
  and without relying on the comments; another one compared the translation with the paper.
* *Independent formulations.* The auditors wrote in Lean their own literal versions of the definitions and of the
  results of the paper, and deduced them from the formal statements. For instance: existentially closed groups
  defined by finite systems of formal words over a set of constants, with overgroups in any universe; `λ^{<κ} = λ`
  as a condition on the number of sequences of length less than `κ`; amalgamated products and centralizer extensions
  of abstract groups defined by universal properties; formulas of `L_{∞ω}`. The best of these tests have been
  collected in [`lean/Tests/`](../lean/Tests); `scripts/verify.sh` compiles them after the library, and gives them to
  the same proof checkers.
* *Hypotheses.* For every result it was shown with examples, in Lean, that the hypotheses can be satisfied. Some of
  these examples are in `lean/Tests/`: groups with the free extension property, chains as in Lemmas 3.6 and 5.1 and in
  Proposition 5.3, `κ`-existentially closed groups for every `κ`.

A finding is "critical" if a statement says less than the paper, or is vacuous; "major" if a result is missing, if the
verification can be deceived or cannot be made, or if the documentation promises more than what is done; "minor"
otherwise. (In the first audit two findings on the verification were counted as minor.)

## First audit

30 December 2026. All the numbered results and all the definitions were judged faithful, or
stronger than those of the paper. No gap was found in the arguments of the paper.

| Results | Verdict |
|---|---|
| Definitions 2.1, 2.3, 2.4, 2.5, 4.1; complete group, amalgamated product, centralizer extension, continuous chain, `L_{∞ω}` | faithful |
| Theorems 1.1, 1.3; Corollaries 1.2, 1.4, 1.5 | faithful |
| Proposition 2.2 | faithful |
| Lemmas 3.1, 3.2, 3.6; Propositions 3.3, 3.4, 3.5 | faithful |
| Lemma 3.7 | stronger: no bound on the number of the subgroups `H_i`, `B_j` |
| Lemmas 4.2, 4.3 | faithful |
| Lemmas 4.4, 4.6; Propositions 4.5, 4.7 | stronger: `χ` need not be regular |
| Lemmas 5.1, 5.2; Proposition 5.3 | faithful; in Lemma 5.2 the hypothesis that `χ` is infinite, implicit in the paper, is explicit |

No finding was critical.

| Severity | Finding | Resolution |
|---|---|---|
| major | The documentation listed as proved the unnumbered assertions of the introduction (lower bounds for the cardinality, optimality of Corollary 1.4, `ℵ₂` as the least cardinality that a complete `ℵ₁`-existentially closed group can have, the case `κ^{<κ} = κ`, the case `κ = ℵ₀`), which were not yet in the library | All of them are now proved, with the theorems from the literature on which they depend (`Paper/Introduction.lean`, `Construction/Existence.lean`, `EC/Automorphisms.lean`) |
| minor | Other unnumbered assertions were missing: the presentation of a centralizer extension, the consequence of Karp's theorem on countable subgroups, `ℵ₂^{<ℵ₁} = max(ℵ₂, 2^ℵ₀)`, the opening sentence of Section 4 | `centralizerExtension_presentation`, `intro_countable_subgroups` (with the converse of the theorem on back-and-forth systems), `intro_aleph_two_powerlt`, `exists_extension_not_extends` |
| minor | The remark after Definition 2.4 was stated only for chains whose length is a limit ordinal | `SmLE.iSup` for every nonempty directed family, `SmLE.chainUnion` for every length `δ ≠ 0` |
| minor | Some assertions were proved only as internal results: the remarks after Definition 2.1, the minimality of `κ` in Section 7 | Stated in `Paper/` and listed among the results: `sec2_isExistentiallyClosed`, `sec2_center_eq_bot`, `sec7_le_card_of_maximal` |
| minor | Corollary 1.2: formally the group `M` could depend on the universe of the groups `G` | `cor_shelah_type_universe`: it does not |
| minor | The definition `ExistsCompleteKappaEC` was not in `Defs.lean`, where all the definitions of the statements are said to be | Moved |
| minor | Lemma 5.2: the comment did not mention the hypothesis `χ ≥ ℵ₀` | Corrected, here and in [BLOCKERS.md](BLOCKERS.md) |
| minor | A sentence on overgroups in other universes was false for universes smaller than that of the group | Corrected: what holds, and is proved, is that the systems which are solvable in an overgroup of any universe are solvable in the group |
| minor | Imprecise sentences in the documentation (where the finitary notion is used; for which universes `InfEquiv` is the relation of the paper; the hypotheses of Section 3; three sentences on the proofs of Sections 4 and 5; one wrong reference) | Corrected |
| minor | The default run of `verify.sh` did not give the proofs to a kernel again: a false theorem, declared by a metaprogram with the kernel switched off and hidden from the search for forbidden constructs, was accepted | All the public theorems, with everything on which they depend, are now given to six proof checkers in every run (`check_proofs.sh`) |
| minor | The search for forbidden constructs could be evaded: configuration of Lake, comments hidden in string literals, instances and notations in unusual forms, names which hide those of Mathlib | `check_text.py` and `Audit/Axioms.lean` rewritten: exact configuration, no string literals, explicit lists of instances, notations and generated declarations |
| minor | The compiled files of Mathlib are used as they are downloaded | Documented in [VERIFY.md](VERIFY.md): their proofs are checked again, as far as they are used |
| minor | Files announced and not yet written (tests, this file, the state of the results) | Written |

## Second audit

30 December 2026. Two new auditors, with the same instructions, examined the statements which had
been added or changed after the first audit: one the abstract and the introduction, sentence by sentence; the other
one the assertions without a number in the other sections, the documentation, and the file with the statements
(`Challenge/Main.lean`).

| Results | Verdict |
|---|---|
| Assertions of the introduction | faithful; `intro_countable_subgroups`, `intro_infEquiv_iff`, `intro_exists_iff` and `rigid_extension_determines` are more general |
| Remarks of Section 2 | faithful; `SmLE.iSup` and `SmLE.chainUnion` are more general |
| Presentation of a centralizer extension; first sentence of Section 4; remark after Definition 4.1 | faithful |
| Last remark of Section 7 | more general: every infinite `κ` |
| Back-and-forth systems and Karp's theorem (internal) | faithful: equivalent to the classical notion |

No finding was critical or major.

| Finding | Resolution |
|---|---|
| The introduction says that each of the two properties in Theorem 1.1 can be obtained in ZFC, and that the groups of Shelah and Ziegler have countable abelian subgroups. No theorem corresponded to this | `intro_countable_of_free`, `intro_countable_abelian`. The part on completeness in cardinality `ℵ₁` is a theorem of Shelah; [STATEMENTS.md](STATEMENTS.md) lists it among the results which are not formalized |
| The assertions which precede Proposition 5.3 (assignment of the 5-tuples to the stages, at most one automorphism for each of them, restriction of an automorphism) were proved only inside the library | `sec5_exists_stage`, `sec5_automorphism_unique`, `sec5_restriction` |
| `ℵ₂` was said to be the least cardinality of a complete `ℵ₁`-existentially closed group without the condition `2^ℵ₀ ≤ ℵ₂`, on which the existence of such a group depends | Corrected. `intro_aleph_two_isLeast` says exactly when this holds |
| `cor_shelah_type_universe`, and the facts on the universes which are quoted in the comments of the definitions, were not in `Challenge/Main.lean` | They are among the results (`Paper/Universes.lean`) |
| "The theorems which contain `InfEquiv` are proved for every `w`" was false for `intro_countable_subgroups` | Corrected |
| The description of `centralizerExtension_presentation` was ambiguous: in the free product the second factor is an infinite cyclic group, not the subgroup generated by `z` | Corrected |
| `intro_powerlt_self` did not say that its group `M` is the one of Corollary 1.2 | It does |
| Imprecise sentences in the documentation: list of the results which are not formalized; what Mathlib contains on the ends of a tree; hypotheses of a theorem in [NEW_MATHEMATICS.md](NEW_MATHEMATICS.md); tests described before they were in the repository | Corrected; the tests are in `lean/Tests/` |

## Third audit

30 December 2026, when all the statements had their present form. New auditors, each with one
task.

*Completeness.* One auditor read the paper from the first to the last line and looked for the formal statement of
every assertion of the author, numbered or not. Nothing is missing, and every statement says the same as the paper, or
more. The eleven statements which had been added or changed after the second audit (`intro_countable_of_free`,
`intro_countable_abelian`, `intro_powerlt_self`, `intro_aleph_two_isLeast`, `sec5_exists_stage`,
`sec5_automorphism_unique`, `sec5_restriction` and the four of `Paper/Universes.lean`) are faithful or more general.

*A sceptical referee.* One auditor started from the README, `Challenge/Main.lean` and STATEMENTS.md, with the paper at
hand, wrote down the meaning of every definition, degenerate cases included, and of every statement, and answered the
question: if a kernel accepts the proofs of the 64 statements, are the theorems of the paper proved? The answer is yes,
as they are stated there or in a stronger form; the only additional hypothesis is `χ ≥ ℵ₀` in Lemma 5.2. From Theorems
1.1 and 1.3 the auditor deduced a version in elementary terms, written without using any definition of the library.

The two auditors reported 18 findings, all minor. They concern the documentation and comments, none of them a
statement, and all have been corrected. One has to be mentioned: the paper says without a condition that `ℵ₂` is the
least cardinality of a complete `ℵ₁`-existentially closed group, while this holds if and only if `2^ℵ₀ ≤ ℵ₂`, the
condition which the paper itself gives two sentences later. This is now recorded in [BLOCKERS.md](BLOCKERS.md).

*The tests.* One auditor examined [`lean/Tests/`](../lean/Tests): are the literal definitions those of the paper, do
the tests really use what they are meant to test, are there cases in which a definition gives an unexpected answer? No
statement was found to be wrong, vacuous or circular. There were five minor findings, on comments and on the
documentation. Because of one of them the tests, too, are now given to the six proof checkers.

*The documentation.* One auditor compared the documentation, sentence by sentence, with the paper, with the Lean sources
and with what the scripts do. No result was found to be missing or different from what is said. Two findings were
major. The verification needed Python 3.11 and a git repository, which was not said; with the Python of macOS it failed.
Now Python 3.9 is enough, and the directory need not be a repository. Moreover, too much was promised about the check
which can be made on Linux with `lake comparator`. The fifteen minor findings, among them the description of three
internal lemmas without all their hypotheses, have been corrected.

*An attack on the verification.* One auditor tried to make `scripts/verify.sh` accept a repository in which a result is
not proved, and succeeded: with a file added on purpose, the script which was then in use ended with "Everything is in
order." although the proof of Theorem 1.1 had been removed. What was in question was not the proofs of this
repository, but the claim that the script excludes such a case. The script was corrected, and the auditor, who repeated
the attempts on the corrected version, found no other way. What the script cannot exclude is said in
[VERIFY.md](VERIFY.md).

| Severity | Finding | Resolution |
|---|---|---|
| major | A file of the library can run a program while it is compiled, and so change the programs which make the following checks. This was obtained with a file which was compiled but not searched, in `lean/Challenge/`; with a metaprogram written by means of an attribute, or of names unknown to the search; with another configuration of Lake, named in `lean/lake-manifest.json`; with a rule for the tactic `aesop`, written as a list of numbers | `check_text.py` has lists of the files, attributes and namespaces which are allowed, and more forbidden words; the manifest is fixed. On macOS the compilation runs in a sandbox, where it can write only the compiled files. The sources are compared with the original ones before every step |
| major | If the artifact cache of Lake had been filled before, the script compiled nothing | The cache is not used |
| minor | Some definitions with well-chosen names could change the answer of `Audit/Axioms.lean`; the proof checkers were not deceived | Everything must be declared in the namespace `ECGroups`, which the programs in `lean/Audit/` do not use |
| minor | The tactic `stop`, which leaves a proof unfinished, was not among the forbidden words (four other steps detected it); linked directories and files with the suffix `.LEAN` were not searched | Refused |
| minor | `check_packages.py` relied on `git status`: a failure of git was taken for success, and the settings of git could hide a file added to a package | The hash of every package is computed from its files |
| minor | The sandbox exists only on macOS | Said in [VERIFY.md](VERIFY.md), with what replaces it on Linux |

## Test on Linux

30 December 2026, Ubuntu 26.04, the release which GitHub uses now, on ARM processors.

* `scripts/verify.sh` without arguments did not start: the versions of bash which are usual on Linux refuse an expression
  which the one of macOS accepts. This has been corrected; then everything was in order, in less than two minutes.
* The commands of the two jobs of `.github/workflows/ci.yml` were run one by one, each job on four processors, as on the
  machines of GitHub. Both succeeded.
* Four faults were planted in copies of the library: a proof replaced by `sorry`; a new axiom; a statement with a weaker
  conclusion; the same weaker statement, together with a program which replaces the compiled statements by weaker ones
  while the library is being compiled. Each of them was refused by `check_text.py`, and also by `lake comparator
  --paranoid` alone. In the last case the program could not use the network, nor write outside `lean/.lake`; it did
  replace the compiled statements, but `lake comparator` had already read them.
* A review of the workflow found nothing which should make its first run on GitHub fail. Both jobs
  then succeeded there at the first attempt, on x86-64 processors.
* A review of the scripts replaced the programs which they use by programs which end without errors and do nothing. With
  some of them `verify.sh` still said that everything was in order. Now a step succeeds only if its program also prints
  the expected words, and the text and the packages are checked in the copy which is compiled. This review was stopped
  before its end.
