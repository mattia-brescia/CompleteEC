# State of the project

See [STATEMENTS.md](STATEMENTS.md) for the statements, [DEPENDENCIES.md](DEPENDENCIES.md) for the graph,
[AUDIT.md](AUDIT.md) for the audits, [NEW_MATHEMATICS.md](NEW_MATHEMATICS.md) for the proofs which differ from the
paper, [VERIFY.md](VERIFY.md) for the checks.

All the results are proved. There is no `sorry` in the library, and no axiom besides the three standard ones.

## Results

"Proof" means that the statement and its proof are compiled and accepted by the six proof checkers of
`scripts/check_proofs.sh`; "axioms" that the proof depends at most on `propext`, `Classical.choice` and `Quot.sound`;
"audit" that the statement has been compared with the paper by auditors who had not taken part in the work.

| Result | Lean | Proof | Axioms | Audit |
|---|---|---|---|---|
| Universes | `def_ec_universe` | yes | yes | yes |
| Universes | `def_kappa_ec_universe` | yes | yes | yes |
| Universes | `def_containsAllFG_universe` | yes | yes | yes |
| Universes | `def_infEquiv_universe` | yes | yes | yes |
| Theorem 1.1 | `thm_shelah_type` | yes | yes | yes |
| Corollary 1.2 | `cor_shelah_type` | yes | yes | yes |
| Corollary 1.2, universes | `cor_shelah_type_universe` | yes | yes | yes |
| Theorem 1.3 | `thm_kappa_ec_complete` | yes | yes | yes |
| Corollary 1.4 | `cor_zfc_existence` | yes | yes | yes |
| Corollary 1.5 | `cor_aleph_two` | yes | yes | yes |
| Introduction | `intro_countable_subgroups` | yes | yes | yes |
| Introduction | `intro_infEquiv_iff` | yes | yes | yes |
| Introduction | `intro_exists_iff` | yes | yes | yes |
| Introduction | `intro_mk_mulAut` | yes | yes | yes |
| Introduction | `intro_countable_of_free` | yes | yes | yes |
| Introduction | `intro_countable_abelian` | yes | yes | yes |
| Introduction | `intro_succ` | yes | yes | yes |
| Introduction | `intro_mulAut` | yes | yes | yes |
| Introduction | `intro_cardinal_arithmetic` | yes | yes | yes |
| Introduction | `intro_aleph_two_powerlt` | yes | yes | yes |
| Introduction | `intro_lower_bound` | yes | yes | yes |
| Introduction | `intro_lower_bound_singular` | yes | yes | yes |
| Introduction | `intro_optimal` | yes | yes | yes |
| Introduction | `intro_powerlt_self` | yes | yes | yes |
| Introduction | `intro_continuum_le` | yes | yes | yes |
| Introduction | `intro_aleph_one` | yes | yes | yes |
| Introduction | `intro_aleph_two_le` | yes | yes | yes |
| Introduction | `intro_aleph_two_isLeast` | yes | yes | yes |
| Introduction | `intro_aleph_two` | yes | yes | yes |
| Introduction | `intro_continuum_eq_aleph_two` | yes | yes | yes |
| Introduction | `intro_aleph0` | yes | yes | yes |
| after Definition 2.1 | `sec2_isExistentiallyClosed` | yes | yes | yes |
| after Definition 2.1 | `sec2_center_eq_bot` | yes | yes | yes |
| Proposition 2.2 | `prop_necessity` | yes | yes | yes |
| after Definition 2.4 | `SmLE.trans` | yes | yes | yes |
| after Definition 2.4 | `SmLE.iSup` | yes | yes | yes |
| after Definition 2.4 | `SmLE.chainUnion` | yes | yes | yes |
| after Definition 2.4 | `SmLE.of_retract` | yes | yes | yes |
| after Definition 2.5 | `TrLE.normalizer_eq` | yes | yes | yes |
| after Definition 2.5 | `TrLE.centralizer_eq` | yes | yes | yes |
| Lemma 3.1 | `lem_first_edge` | yes | yes | yes |
| Lemma 3.2 | `lem_abelian_amalgam` | yes | yes | yes |
| Proposition 3.3 | `prop_finite_amalgam` | yes | yes | yes |
| Proposition 3.4 | `prop_small_amalgam` | yes | yes | yes |
| before Proposition 3.5 | `centralizerExtension_presentation` | yes | yes | yes |
| Proposition 3.5 | `prop_centralizer_extension` | yes | yes | yes |
| Lemma 3.6 | `lem_limit_abelian` | yes | yes | yes |
| Lemma 3.7 | `lem_ec_extension` | yes | yes | yes |
| after Definition 4.1 | `def_FR_remark` | yes | yes | yes |
| Lemma 4.2 | `lem_pair_normal_form` | yes | yes | yes |
| Lemma 4.3 | `lem_generic_escape` | yes | yes | yes |
| Lemma 4.4 | `lem_separation` | yes | yes | yes |
| Proposition 4.5 | `prop_automorphism_extension` | yes | yes | yes |
| Section 4 | `exists_extension_not_extends` | yes | yes | yes |
| Lemma 4.6 | `lem_rigid_family` | yes | yes | yes |
| Proposition 4.7 | `prop_rigid_extension` | yes | yes | yes |
| Introduction | `rigid_extension_determines` | yes | yes | yes |
| Lemma 5.1 | `lem_free_extension_chain` | yes | yes | yes |
| Lemma 5.2 | `lem_bk` | yes | yes | yes |
| before Proposition 5.3 | `sec5_exists_stage` | yes | yes | yes |
| before Proposition 5.3 | `sec5_automorphism_unique` | yes | yes | yes |
| before Proposition 5.3 | `sec5_restriction` | yes | yes | yes |
| Proposition 5.3 | `prop_completeness_criterion` | yes | yes | yes |
| Section 7 | `sec7_le_card_of_maximal` | yes | yes | yes |

## What remains

Nothing is missing. The author has compared the statements with the paper, and they agree. GitHub makes
the checks of `.github/workflows/ci.yml` after every change.
