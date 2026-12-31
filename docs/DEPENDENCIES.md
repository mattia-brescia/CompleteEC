# Dependencies

Written by `scripts/dependencies.py`, which reads the dependencies from the compiled proofs: for every result it
follows the constants of the statement and of the proof, through the auxiliary lemmas, until it meets another result
of these tables. Definitions are not shown.

The numbered results of Sections 3, 4 and 5 are deduced from internal results, which are more general or are
formulated inside the ambient group. The main theorems are deduced from the same internal results, with two
exceptions: Lemma 3.7 is not needed, and Lemma 5.2 is replaced by `exists_bookkeeping`. For this reason there is
no arrow from the main theorems to the numbered results of those sections.

## Results of the paper

| No. | Label | Lean | Direct dependencies |
|---|---|---|---|
| Universes | – | [`def_ec_universe`](../lean/ECGroups/Paper/Universes.lean#L26) | – |
| Universes | – | [`def_kappa_ec_universe`](../lean/ECGroups/Paper/Universes.lean#L33) | – |
| Universes | – | [`def_containsAllFG_universe`](../lean/ECGroups/Paper/Universes.lean#L41) | – |
| Universes | – | [`def_infEquiv_universe`](../lean/ECGroups/Paper/Universes.lean#L60) | `IsBackAndForth.realize_iff`, `infEquiv_iff_exists_isBackAndForth` |
| Theorem 1.1 | `thm:shelah-type` | [`thm_shelah_type`](../lean/ECGroups/Paper/Main.lean#L90) | `exists_fg_family`, `exists_complete_ec` |
| Corollary 1.2 | `cor:shelah-type` | [`cor_shelah_type`](../lean/ECGroups/Paper/Main.lean#L113) | `thm_shelah_type` (Theorem 1.1), `IsKappaExistentiallyClosed.exists_embedding`, `IsExistentiallyClosed.infEquiv_iff` |
| Corollary 1.2, universes | – | [`cor_shelah_type_universe`](../lean/ECGroups/Paper/Main.lean#L130) | `thm_shelah_type` (Theorem 1.1), `InfEquiv.sameFGSubgroups`, `IsExistentiallyClosed.infEquiv_iff` |
| Theorem 1.3 | `thm:kappa-ec-complete` | [`thm_kappa_ec_complete`](../lean/ECGroups/Paper/Main.lean#L144) | `IsKappaExistentiallyClosed.powerlt_eq`, `exists_complete_kappa_ec` |
| Corollary 1.4 | `cor:zfc-existence` | [`cor_zfc_existence`](../lean/ECGroups/Paper/Main.lean#L203) | `thm_kappa_ec_complete` (Theorem 1.3), `two_power_powerlt`, `two_powerlt_powerlt`, `succ_powerlt`, `isRegular_of_powerlt_eq` |
| Corollary 1.5 | `cor:aleph-two` | [`cor_aleph_two`](../lean/ECGroups/Paper/Main.lean#L226) | `thm_kappa_ec_complete` (Theorem 1.3), `aleph_two_powerlt_aleph_one` |
| Introduction | – | [`intro_countable_subgroups`](../lean/ECGroups/Paper/Introduction.lean#L37) | `infEquiv_iff_exists_isBackAndForth` |
| Introduction | – | [`intro_infEquiv_iff`](../lean/ECGroups/Paper/Introduction.lean#L44) | `IsExistentiallyClosed.infEquiv_iff` |
| Introduction | – | [`intro_exists_iff`](../lean/ECGroups/Paper/Introduction.lean#L54) | `exists_isKappaExistentiallyClosed_iff` |
| Introduction | – | [`intro_mk_mulAut`](../lean/ECGroups/Paper/Introduction.lean#L60) | `IsKappaExistentiallyClosed.mk_mulAut` |
| Introduction | – | [`intro_countable_of_free`](../lean/ECGroups/Paper/Introduction.lean#L68) | – |
| Introduction | – | [`intro_countable_abelian`](../lean/ECGroups/Paper/Introduction.lean#L91) | `lem_ec_extension` (Lemma 3.7) |
| Introduction | – | [`intro_succ`](../lean/ECGroups/Paper/Introduction.lean#L108) | `thm_kappa_ec_complete` (Theorem 1.3) |
| Introduction | – | [`intro_mulAut`](../lean/ECGroups/Paper/Introduction.lean#L114) | – |
| Introduction | – | [`intro_cardinal_arithmetic`](../lean/ECGroups/Paper/Introduction.lean#L122) | `two_power_powerlt`, `two_powerlt_powerlt`, `succ_powerlt` |
| Introduction | – | [`intro_aleph_two_powerlt`](../lean/ECGroups/Paper/Introduction.lean#L131) | `aleph_two_powerlt_aleph_one` |
| Introduction | – | [`intro_lower_bound`](../lean/ECGroups/Paper/Introduction.lean#L139) | `IsKappaExistentiallyClosed.powerlt_eq` |
| Introduction | – | [`intro_lower_bound_singular`](../lean/ECGroups/Paper/Introduction.lean#L148) | `IsKappaExistentiallyClosed.powerlt_eq` |
| Introduction | – | [`intro_optimal`](../lean/ECGroups/Paper/Introduction.lean#L157) | `cor_zfc_existence` (Corollary 1.4), `intro_lower_bound` (Introduction), `intro_lower_bound_singular` (Introduction) |
| Introduction | – | [`intro_powerlt_self`](../lean/ECGroups/Paper/Introduction.lean#L172) | `cor_shelah_type` (Corollary 1.2), `cor_shelah_type_universe` (Corollary 1.2, universes), `exists_isKappaExistentiallyClosed_iff`, `IsKappaExistentiallyClosed.exists_embedding`, `isRegular_of_powerlt_eq` |
| Introduction | – | [`intro_continuum_le`](../lean/ECGroups/Paper/Introduction.lean#L189) | `intro_lower_bound` (Introduction) |
| Introduction | – | [`intro_aleph_one`](../lean/ECGroups/Paper/Introduction.lean#L197) | `intro_continuum_le` (Introduction), `exists_isKappaExistentiallyClosed_iff`, `IsKappaExistentiallyClosed.mk_mulAut` |
| Introduction | – | [`intro_aleph_two_le`](../lean/ECGroups/Paper/Introduction.lean#L214) | `intro_continuum_le` (Introduction), `intro_aleph_one` (Introduction) |
| Introduction | – | [`intro_aleph_two_isLeast`](../lean/ECGroups/Paper/Introduction.lean#L222) | `cor_aleph_two` (Corollary 1.5), `intro_aleph_two_le` (Introduction) |
| Introduction | – | [`intro_aleph_two`](../lean/ECGroups/Paper/Introduction.lean#L231) | `cor_aleph_two` (Corollary 1.5), `intro_continuum_le` (Introduction) |
| Introduction | – | [`intro_continuum_eq_aleph_two`](../lean/ECGroups/Paper/Introduction.lean#L240) | `cor_aleph_two` (Corollary 1.5), `intro_aleph_one` (Introduction) |
| Introduction | – | [`intro_aleph0`](../lean/ECGroups/Paper/Introduction.lean#L252) | `thm_shelah_type` (Theorem 1.1) |
| after Definition 2.1 | – | [`sec2_isExistentiallyClosed`](../lean/ECGroups/Paper/Section2.lean#L23) | – |
| after Definition 2.1 | – | [`sec2_center_eq_bot`](../lean/ECGroups/Paper/Section2.lean#L28) | `isAmalgam_iff` |
| Proposition 2.2 | `prop:necessity` | [`prop_necessity`](../lean/ECGroups/Paper/Section2.lean#L33) | `IsKappaExistentiallyClosed.powerlt_eq` |
| after Definition 2.4 | – | [`SmLE.trans`](../lean/ECGroups/Paper/Section2.lean#L40) | – |
| after Definition 2.4 | – | [`SmLE.iSup`](../lean/ECGroups/Paper/Section2.lean#L45) | – |
| after Definition 2.4 | – | [`SmLE.chainUnion`](../lean/ECGroups/Paper/Section2.lean#L58) | `SmLE.iSup` (after Definition 2.4) |
| after Definition 2.4 | – | [`SmLE.of_retract`](../lean/ECGroups/Paper/Section2.lean#L66) | – |
| after Definition 2.5 | – | [`TrLE.normalizer_eq`](../lean/ECGroups/Paper/Section2.lean#L77) | – |
| after Definition 2.5 | – | [`TrLE.centralizer_eq`](../lean/ECGroups/Paper/Section2.lean#L83) | – |
| Lemma 3.1 | `lem:first-edge` | [`lem_first_edge`](../lean/ECGroups/Paper/Section3.lean#L40) | `IsAmalgam.first_edge` |
| Lemma 3.2 | `lem:abelian-amalgam` | [`lem_abelian_amalgam`](../lean/ECGroups/Paper/Section3.lean#L49) | `IsAmalgam.abBound` |
| Proposition 3.3 | `prop:finite-amalgam` | [`prop_finite_amalgam`](../lean/ECGroups/Paper/Section3.lean#L59) | `IsAmalgam.first_edge`, `IsAmalgam.abBound`, `IsAmalgam.kSmall` |
| Proposition 3.4 | `prop:small-amalgam` | [`prop_small_amalgam`](../lean/ECGroups/Paper/Section3.lean#L83) | `IsAmalgam.first_edge` |
| before Proposition 3.5 | – | [`centralizerExtension_presentation`](../lean/ECGroups/Paper/Section3.lean#L100) | `isCentralizerExtension_iff_ker_eq` |
| Proposition 3.5 | `prop:centralizer-extension` | [`prop_centralizer_extension`](../lean/ECGroups/Paper/Section3.lean#L112) | `IsAmalgam.first_edge`, `Adm.of_isCentralizerExtension` |
| Lemma 3.6 | `lem:limit-abelian` | [`lem_limit_abelian`](../lean/ECGroups/Paper/Section3.lean#L135) | `limit_abBound` |
| Lemma 3.7 | `lem:ec-extension` | [`lem_ec_extension`](../lean/ECGroups/Paper/Section3.lean#L231) | `isAmalgam_iff`, `exists_ambient`, `Ambient.exists_embedding`, `Ambient.exists_ecExtension` |
| after Definition 4.1 | – | [`def_FR_remark`](../lean/ECGroups/Paper/Section4.lean#L20) | `FreeExtensionProperty.closure_eq` |
| Lemma 4.2 | `lem:pair-normal-form` | [`lem_pair_normal_form`](../lean/ECGroups/Paper/Section4.lean#L43) | `pair_normal_form` |
| Lemma 4.3 | `lem:generic-escape` | [`lem_generic_escape`](../lean/ECGroups/Paper/Section4.lean#L66) | `generic_escape` |
| Lemma 4.4 | `lem:separation` | [`lem_separation`](../lean/ECGroups/Paper/Section4.lean#L77) | `separation` |
| Proposition 4.5 | `prop:automorphism-extension` | [`prop_automorphism_extension`](../lean/ECGroups/Paper/Section4.lean#L188) | `Adm.of_isCentralizerExtension`, `separation` |
| Section 4 | – | [`exists_extension_not_extends`](../lean/ECGroups/Paper/Section4.lean#L228) | `prop_automorphism_extension` (Proposition 4.5), `isAmalgam_iff` |
| Lemma 4.6 | `lem:rigid-family` | [`lem_rigid_family`](../lean/ECGroups/Paper/Section4.lean#L92) | `rigid_family` |
| Proposition 4.7 | `prop:rigid-extension` | [`prop_rigid_extension`](../lean/ECGroups/Paper/Section4.lean#L292) | `exists_ambient`, `Ambient.exists_embedding`, `Ambient.exists_rigid` |
| Introduction | – | [`rigid_extension_determines`](../lean/ECGroups/Paper/Section4.lean#L387) | `prop_rigid_extension` (Proposition 4.7) |
| Lemma 5.1 | `lem:free-extension-chain` | [`lem_free_extension_chain`](../lean/ECGroups/Paper/Section5.lean#L27) | `freeExtensionProperty_of_chain` |
| Lemma 5.2 | `lem:bk` | [`lem_bk`](../lean/ECGroups/Paper/Section5.lean#L39) | `exists_injective_gt` |
| before Proposition 5.3 | – | [`sec5_exists_stage`](../lean/ECGroups/Paper/Section5.lean#L51) | `lem_bk` (Lemma 5.2) |
| before Proposition 5.3 | – | [`sec5_automorphism_unique`](../lean/ECGroups/Paper/Section5.lean#L97) | – |
| before Proposition 5.3 | – | [`sec5_restriction`](../lean/ECGroups/Paper/Section5.lean#L115) | – |
| Proposition 5.3 | `prop:completeness-criterion` | [`prop_completeness_criterion`](../lean/ECGroups/Paper/Section5.lean#L134) | `completeness_criterion` |
| Section 7 | – | [`sec7_le_card_of_maximal`](../lean/ECGroups/Paper/Main.lean#L164) | `IsKappaExistentiallyClosed.le_card_of_maximal` |

## Internal results

| Lean | Content | Direct dependencies |
|---|---|---|
| [`isAmalgam_iff`](../lean/ECGroups/Amalgam/Red.lean#L237) | `⟨G, L⟩ = G *_K L` in terms of reduced expressions | – |
| [`IsAmalgam.prefix_mem`](../lean/ECGroups/Amalgam/Red.lean#L340) | comparison of the initial parts of two reduced expressions; it replaces the action on the Bass–Serre tree | `isAmalgam_iff` |
| [`IsAmalgam.first_edge`](../lean/ECGroups/Amalgam/FirstEdge.lean#L49) | Lemma 3.1 | `isAmalgam_iff` |
| [`IsAmalgam.abBound`](../lean/ECGroups/Amalgam/Abelian.lean#L243) | Lemma 3.2: bound on the abelian subgroups of an amalgamated product | `isAmalgam_iff`, `IsAmalgam.prefix_mem` |
| [`IsAmalgam.kSmall`](../lean/ECGroups/Amalgam/FirstEdge.lean#L98) | `κ`-small subsets of `G` in `G *_K L` | `isAmalgam_iff` |
| [`IsCentralizerExtension.exists_hom`](../lean/ECGroups/Amalgam/FirstEdge.lean#L269) | the universal property of a centralizer extension | `isAmalgam_iff` |
| [`isCentralizerExtension_iff_ker_eq`](../lean/ECGroups/Amalgam/Presentation.lean#L72) | the presentation of a centralizer extension | `IsCentralizerExtension.exists_hom` |
| [`IsCentralizerExtension.exists_retraction`](../lean/ECGroups/Amalgam/FirstEdge.lean#L281) | the retraction of a centralizer extension | `IsCentralizerExtension.exists_hom` |
| [`IsCentralizerExtension.commute_iff`](../lean/ECGroups/Amalgam/FirstEdge.lean#L288) | `C_G(z) = A` in a centralizer extension of `G` over `A` | `isAmalgam_iff` |
| [`Adm.trans`](../lean/ECGroups/Admissible.lean#L84) | admissible extensions: composition | – |
| [`Adm.of_isAmalgam`](../lean/ECGroups/Amalgam/FirstEdge.lean#L132) | amalgamated products `N *_K L` are admissible, if `K` and `L` are generated by fewer than `κ` elements and `K` has fewer elements than every protected subgroup | `IsAmalgam.first_edge`, `IsAmalgam.abBound`, `IsAmalgam.kSmall` |
| [`Adm.of_isCentralizerExtension`](../lean/ECGroups/Amalgam/FirstEdge.lean#L325) | centralizer extensions over a free subgroup are admissible, if it contains no conjugate of a protected subgroup | `IsAmalgam.first_edge`, `IsAmalgam.abBound`, `IsCentralizerExtension.exists_retraction` |
| [`Adm.of_freeOver`](../lean/ECGroups/Amalgam/FirstEdge.lean#L167) | the adjunction of a free element is admissible, if the protected subgroups are not trivial | `isAmalgam_iff`, `IsAmalgam.first_edge`, `IsAmalgam.abBound`, `freeOver_iff` |
| [`Adm.chainUnion`](../lean/ECGroups/Admissible.lean#L189) | admissible extensions: unions of chains | `limit_abBound` |
| [`limit_abBound`](../lean/ECGroups/Admissible.lean#L167) | Lemma 3.6 for every infinite `κ` | – |
| [`exists_ambient`](../lean/ECGroups/Ambient.lean#L100) | existence of the ambient group | – |
| [`Ambient.exists_isAmalgam`](../lean/ECGroups/Ambient.lean#L190) | amalgamated products inside the ambient group | `isAmalgam_iff` |
| [`Ambient.exists_isCentralizerExtension`](../lean/ECGroups/Ambient.lean#L215) | centralizer extensions inside the ambient group | `Ambient.exists_isAmalgam` |
| [`Ambient.exists_freeOver`](../lean/ECGroups/Ambient.lean#L231) | free elements inside the ambient group | `Ambient.exists_isCentralizerExtension`, `freeOver_iff` |
| [`Ambient.exists_embedding`](../lean/ECGroups/Ambient.lean#L238) | embeddings into the ambient group | – |
| [`freeOver_iff`](../lean/ECGroups/Free/FreeOver.lean#L146) | `c` is free over `K` if and only if it has infinite order and `⟨K, c⟩ = K *_1 ⟨c⟩` | `isAmalgam_iff` |
| [`IsFreeTower.injective_lift`](../lean/ECGroups/Free/Tower.lean#L88) | elements chosen one after the other, each free over the preceding ones, are free generators | `isAmalgam_iff`, `freeOver_iff` |
| [`pair_normal_form`](../lean/ECGroups/Free/PairNormalForm.lean#L220) | Lemma 4.2 | `isAmalgam_iff`, `freeOver_iff` |
| [`FreeExtensionProperty.closure_eq`](../lean/ECGroups/Rigidity/GenericEscape.lean#L60) | the free elements generate `H` | `isAmalgam_iff`, `freeOver_iff` |
| [`generic_escape`](../lean/ECGroups/Rigidity/GenericEscape.lean#L126) | Lemma 4.3 | `isAmalgam_iff`, `freeOver_iff`, `pair_normal_form`, `FreeExtensionProperty.closure_eq` |
| [`separation`](../lean/ECGroups/Rigidity/Separation.lean#L164) | Lemma 4.4 | `isAmalgam_iff`, `IsFreeTower.injective_lift`, `FreeExtensionProperty.closure_eq`, `generic_escape`, `exists_transfinite_seq` |
| [`rigid_family`](../lean/ECGroups/Rigidity/RigidFamily.lean#L617) | Lemma 4.6: the five subgroups | `isAmalgam_iff`, `IsFreeTower.injective_lift`, `exists_transfinite_seq` |
| [`Ambient.exists_kill`](../lean/ECGroups/Construction/Steps.lean#L32) | Proposition 4.5 inside the ambient group | `isAmalgam_iff`, `Adm.of_isCentralizerExtension`, `Ambient.exists_isCentralizerExtension`, `separation` |
| [`Ambient.exists_iterated_centralizerExtension`](../lean/ECGroups/Construction/Steps.lean#L63) | successive centralizer extensions of `N`: elements `z_i` of the last group with `C_N(z_i) = D_i` | `IsCentralizerExtension.commute_iff`, `Adm.trans`, `Adm.of_isCentralizerExtension`, `Ambient.exists_isCentralizerExtension` |
| [`Ambient.exists_rigid`](../lean/ECGroups/Construction/Steps.lean#L90) | Proposition 4.7 inside the ambient group | `rigid_family`, `Ambient.exists_iterated_centralizerExtension` |
| [`InductiveClass.exists_isKappaExistentiallyClosed`](../lean/ECGroups/Construction/ECExtension.lean#L125) | `κ`-existentially closed groups as unions of chains in a class in which the extension problems can be solved | `exists_transfinite_seq`, `exists_tasks` |
| [`Ambient.exists_kappa_ecExtension`](../lean/ECGroups/Construction/ECExtension.lean#L201) | Lemma 3.7 inside the ambient group, for every infinite `κ` | `isAmalgam_iff`, `IsAmalgam.first_edge`, `IsAmalgam.abBound`, `Adm.trans`, `Adm.of_isAmalgam`, `Adm.chainUnion`, `Ambient.exists_isAmalgam`, `InductiveClass.exists_isKappaExistentiallyClosed` |
| [`Ambient.exists_ecExtension`](../lean/ECGroups/Construction/ECExtension.lean#L226) | Lemma 3.7 inside the ambient group | `Ambient.exists_kappa_ecExtension` |
| [`exists_embedding_isKappaExistentiallyClosed`](../lean/ECGroups/Construction/Existence.lean#L45) | every group of cardinality at most `χ` embeds in a `κ`-existentially closed group of cardinality `χ`, if `χ^{<κ} = χ` | `exists_ambient`, `Ambient.exists_isAmalgam`, `Ambient.exists_embedding`, `InductiveClass.exists_isKappaExistentiallyClosed` |
| [`exists_isKappaExistentiallyClosed_iff`](../lean/ECGroups/Construction/Existence.lean#L63) | existence of `κ`-existentially closed groups of cardinality `χ` | `exists_embedding_isKappaExistentiallyClosed`, `IsKappaExistentiallyClosed.powerlt_eq` |
| [`IsKappaExistentiallyClosed.mk_mulAut`](../lean/ECGroups/EC/Automorphisms.lean#L225) | `κ`-existentially closed groups of regular cardinality `κ` have `2^κ` automorphisms | `exists_transfinite_seq` |
| [`exists_transfinite_seq`](../lean/ECGroups/SetTheory/Transfinite.lean#L28) | transfinite dependent choice | – |
| [`exists_injective_gt`](../lean/ECGroups/SetTheory/Transfinite.lean#L95) | Lemma 5.2 | `exists_transfinite_seq` |
| [`exists_bookkeeping`](../lean/ECGroups/SetTheory/Transfinite.lean#L140) | bookkeeping: every requirement is assigned to a later stage | `exists_transfinite_seq` |
| [`freeExtensionProperty_of_chain`](../lean/ECGroups/Criterion.lean#L29) | Lemma 5.1 | `isAmalgam_iff`, `freeOver_iff` |
| [`completeness_criterion`](../lean/ECGroups/Criterion.lean#L215) | Proposition 5.3 | `exists_transfinite_seq` |
| [`IsKappaExistentiallyClosed.exists_conj`](../lean/ECGroups/EC/Basic.lean#L211) | isomorphisms between small subgroups are induced by inner automorphisms | – |
| [`IsKappaExistentiallyClosed.exists_embedding`](../lean/ECGroups/EC/Basic.lean#L235) | small groups embed in `κ`-existentially closed groups | – |
| [`IsKappaExistentiallyClosed.le_card_of_maximal`](../lean/ECGroups/EC/Basic.lean#L269) | maximal abelian subgroups have at least `κ` elements | – |
| [`IsKappaExistentiallyClosed.powerlt_eq`](../lean/ECGroups/EC/Necessity.lean#L109) | Proposition 2.2 | `IsKappaExistentiallyClosed.exists_conj` |
| [`exists_tasks`](../lean/ECGroups/EC/Tasks.lean#L209) | `κ`-existential closure reduced to `λ` extension problems | – |
| [`exists_fg_family`](../lean/ECGroups/EC/Tasks.lean#L251) | a family of `2^ℵ₀` finitely generated groups containing all of them up to isomorphism | – |
| [`exists_chain`](../lean/ECGroups/Construction/Chain.lean#L138) | existence of continuous chains of admissible extensions | `Adm.trans`, `Adm.chainUnion`, `limit_abBound`, `exists_transfinite_seq` |
| [`exists_stage`](../lean/ECGroups/Construction/Master.lean#L222) | the successor stages of the construction | `isAmalgam_iff`, `Adm.trans`, `Adm.of_isAmalgam`, `Adm.of_freeOver`, `Ambient.exists_isAmalgam`, `Ambient.exists_freeOver`, `freeOver_iff`, `Ambient.exists_kill`, `Ambient.exists_rigid`, `freeExtensionProperty_of_chain` |
| [`master`](../lean/ECGroups/Construction/Master.lean#L321) | the chain of length `θ⁺` from which both main theorems are deduced | `limit_abBound`, `Ambient.exists_embedding`, `exists_bookkeeping`, `completeness_criterion`, `exists_chain`, `exists_stage` |
| [`exists_complete_kappa_ec`](../lean/ECGroups/Paper/Main.lean#L25) | the groups of Theorem 1.3 | `exists_ambient`, `IsKappaExistentiallyClosed.le_card_of_maximal`, `exists_tasks`, `master` |
| [`exists_complete_ec`](../lean/ECGroups/Paper/Main.lean#L46) | the groups of Theorem 1.1 | `exists_ambient`, `exists_tasks`, `master` |
| [`IsBackAndForth.realize_iff`](../lean/ECGroups/Infinitary.lean#L178) | a back-and-forth system preserves the formulas of `L_{∞ω}` | – |
| [`InfEquiv.sameFGSubgroups`](../lean/ECGroups/Infinitary.lean#L349) | equivalent groups have the same finitely generated subgroups | – |
| [`infEquiv_iff_exists_isBackAndForth`](../lean/ECGroups/Infinitary.lean#L226) | Karp's theorem, for groups | `IsBackAndForth.realize_iff` |
| [`IsExistentiallyClosed.infEquiv_iff`](../lean/ECGroups/Infinitary.lean#L366) | theorem of Macintyre and Fischer | `IsKappaExistentiallyClosed.exists_conj`, `IsBackAndForth.realize_iff`, `InfEquiv.sameFGSubgroups` |
| [`two_power_powerlt`](../lean/ECGroups/SetTheory/CardinalArith.lean#L75) | `(2^κ)^{<κ} = 2^κ` | – |
| [`two_powerlt_powerlt`](../lean/ECGroups/SetTheory/CardinalArith.lean#L107) | `(2^{<κ})^{<κ} = 2^{<κ}` for `κ` regular | – |
| [`succ_powerlt`](../lean/ECGroups/SetTheory/CardinalArith.lean#L123) | `(σ⁺)^{<κ} = σ⁺` if `σ ≥ κ` and `σ^{<κ} = σ` | – |
| [`isRegular_of_powerlt_eq`](../lean/ECGroups/SetTheory/CardinalArith.lean#L148) | `κ^{<κ} = κ` implies that `κ` is regular | – |
| [`aleph_two_powerlt_aleph_one`](../lean/ECGroups/SetTheory/CardinalArith.lean#L190) | `ℵ₂^{<ℵ₁} = ℵ₂^ℵ₀ = max(ℵ₂, 2^ℵ₀)` | `succ_powerlt` |

## Graph of the main theorems

An arrow goes from a result to those which its proof uses. The results of the paper are in round boxes.

```mermaid
flowchart LR
  n4("Theorem 1.1")
  n5("Corollary 1.2")
  n6("Corollary 1.2, universes")
  n7("Theorem 1.3")
  n8("Corollary 1.4")
  n9("Corollary 1.5")
  n63("Section 7")
  n64["isAmalgam_iff"]
  n65["IsAmalgam.prefix_mem"]
  n66["IsAmalgam.first_edge"]
  n67["IsAmalgam.abBound"]
  n68["IsAmalgam.kSmall"]
  n69["IsCentralizerExtension.exists_hom"]
  n71["IsCentralizerExtension.exists_retraction"]
  n72["IsCentralizerExtension.commute_iff"]
  n73["Adm.trans"]
  n74["Adm.of_isAmalgam"]
  n75["Adm.of_isCentralizerExtension"]
  n76["Adm.of_freeOver"]
  n77["Adm.chainUnion"]
  n78["limit_abBound"]
  n79["exists_ambient"]
  n80["Ambient.exists_isAmalgam"]
  n81["Ambient.exists_isCentralizerExtension"]
  n82["Ambient.exists_freeOver"]
  n83["Ambient.exists_embedding"]
  n84["freeOver_iff"]
  n85["IsFreeTower.injective_lift"]
  n86["pair_normal_form"]
  n87["FreeExtensionProperty.closure_eq"]
  n88["generic_escape"]
  n89["separation"]
  n90["rigid_family"]
  n91["Ambient.exists_kill"]
  n92["Ambient.exists_iterated_centralizerExtension"]
  n93["Ambient.exists_rigid"]
  n100["exists_transfinite_seq"]
  n102["exists_bookkeeping"]
  n103["freeExtensionProperty_of_chain"]
  n104["completeness_criterion"]
  n105["IsKappaExistentiallyClosed.exists_conj"]
  n106["IsKappaExistentiallyClosed.exists_embedding"]
  n107["IsKappaExistentiallyClosed.le_card_of_maximal"]
  n108["IsKappaExistentiallyClosed.powerlt_eq"]
  n109["exists_tasks"]
  n110["exists_fg_family"]
  n111["exists_chain"]
  n112["exists_stage"]
  n113["master"]
  n114["exists_complete_kappa_ec"]
  n115["exists_complete_ec"]
  n116["IsBackAndForth.realize_iff"]
  n117["InfEquiv.sameFGSubgroups"]
  n119["IsExistentiallyClosed.infEquiv_iff"]
  n120["two_power_powerlt"]
  n121["two_powerlt_powerlt"]
  n122["succ_powerlt"]
  n123["isRegular_of_powerlt_eq"]
  n124["aleph_two_powerlt_aleph_one"]
  n4 --> n110
  n4 --> n115
  n5 --> n4
  n5 --> n106
  n5 --> n119
  n6 --> n4
  n6 --> n117
  n6 --> n119
  n7 --> n108
  n7 --> n114
  n8 --> n7
  n8 --> n120
  n8 --> n121
  n8 --> n122
  n8 --> n123
  n9 --> n7
  n9 --> n124
  n63 --> n107
  n65 --> n64
  n66 --> n64
  n67 --> n64
  n67 --> n65
  n68 --> n64
  n69 --> n64
  n71 --> n69
  n72 --> n64
  n74 --> n66
  n74 --> n67
  n74 --> n68
  n75 --> n66
  n75 --> n67
  n75 --> n71
  n76 --> n64
  n76 --> n66
  n76 --> n67
  n76 --> n84
  n77 --> n78
  n80 --> n64
  n81 --> n80
  n82 --> n81
  n82 --> n84
  n84 --> n64
  n85 --> n64
  n85 --> n84
  n86 --> n64
  n86 --> n84
  n87 --> n64
  n87 --> n84
  n88 --> n64
  n88 --> n84
  n88 --> n86
  n88 --> n87
  n89 --> n64
  n89 --> n85
  n89 --> n87
  n89 --> n88
  n89 --> n100
  n90 --> n64
  n90 --> n85
  n90 --> n100
  n91 --> n64
  n91 --> n75
  n91 --> n81
  n91 --> n89
  n92 --> n72
  n92 --> n73
  n92 --> n75
  n92 --> n81
  n93 --> n90
  n93 --> n92
  n102 --> n100
  n103 --> n64
  n103 --> n84
  n104 --> n100
  n108 --> n105
  n111 --> n73
  n111 --> n77
  n111 --> n78
  n111 --> n100
  n112 --> n64
  n112 --> n73
  n112 --> n74
  n112 --> n76
  n112 --> n80
  n112 --> n82
  n112 --> n84
  n112 --> n91
  n112 --> n93
  n112 --> n103
  n113 --> n78
  n113 --> n83
  n113 --> n102
  n113 --> n104
  n113 --> n111
  n113 --> n112
  n114 --> n79
  n114 --> n107
  n114 --> n109
  n114 --> n113
  n115 --> n79
  n115 --> n109
  n115 --> n113
  n119 --> n105
  n119 --> n116
  n119 --> n117
  n124 --> n122
```
