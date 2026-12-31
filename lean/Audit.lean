/-
Copyright (c) 2026 Mattia Brescia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mattia Brescia, Claude (Anthropic)
-/
import ECGroups

/-!
# Axioms of the results

    lake env lean Audit.lean

The answers may contain only `propext`, `Classical.choice` and `Quot.sound`. `Audit/Axioms.lean` checks the same thing
for all the declarations of the library, and `scripts/verify.sh` runs both. Written by `scripts/generate.py`.
-/

/-! ## Results of the paper -/

-- Universes
#print axioms ECGroups.def_ec_universe

-- Universes
#print axioms ECGroups.def_kappa_ec_universe

-- Universes
#print axioms ECGroups.def_containsAllFG_universe

-- Universes
#print axioms ECGroups.def_infEquiv_universe

-- Theorem 1.1, `thm:shelah-type`
#print axioms ECGroups.thm_shelah_type

-- Corollary 1.2, `cor:shelah-type`
#print axioms ECGroups.cor_shelah_type

-- Corollary 1.2, universes
#print axioms ECGroups.cor_shelah_type_universe

-- Theorem 1.3, `thm:kappa-ec-complete`
#print axioms ECGroups.thm_kappa_ec_complete

-- Corollary 1.4, `cor:zfc-existence`
#print axioms ECGroups.cor_zfc_existence

-- Corollary 1.5, `cor:aleph-two`
#print axioms ECGroups.cor_aleph_two

-- Introduction
#print axioms ECGroups.intro_countable_subgroups

-- Introduction
#print axioms ECGroups.intro_infEquiv_iff

-- Introduction
#print axioms ECGroups.intro_exists_iff

-- Introduction
#print axioms ECGroups.intro_mk_mulAut

-- Introduction
#print axioms ECGroups.intro_countable_of_free

-- Introduction
#print axioms ECGroups.intro_countable_abelian

-- Introduction
#print axioms ECGroups.intro_succ

-- Introduction
#print axioms ECGroups.intro_mulAut

-- Introduction
#print axioms ECGroups.intro_cardinal_arithmetic

-- Introduction
#print axioms ECGroups.intro_aleph_two_powerlt

-- Introduction
#print axioms ECGroups.intro_lower_bound

-- Introduction
#print axioms ECGroups.intro_lower_bound_singular

-- Introduction
#print axioms ECGroups.intro_optimal

-- Introduction
#print axioms ECGroups.intro_powerlt_self

-- Introduction
#print axioms ECGroups.intro_continuum_le

-- Introduction
#print axioms ECGroups.intro_aleph_one

-- Introduction
#print axioms ECGroups.intro_aleph_two_le

-- Introduction
#print axioms ECGroups.intro_aleph_two_isLeast

-- Introduction
#print axioms ECGroups.intro_aleph_two

-- Introduction
#print axioms ECGroups.intro_continuum_eq_aleph_two

-- Introduction
#print axioms ECGroups.intro_aleph0

-- after Definition 2.1
#print axioms ECGroups.sec2_isExistentiallyClosed

-- after Definition 2.1
#print axioms ECGroups.sec2_center_eq_bot

-- Proposition 2.2, `prop:necessity`
#print axioms ECGroups.prop_necessity

-- after Definition 2.4
#print axioms ECGroups.SmLE.trans

-- after Definition 2.4
#print axioms ECGroups.SmLE.iSup

-- after Definition 2.4
#print axioms ECGroups.SmLE.chainUnion

-- after Definition 2.4
#print axioms ECGroups.SmLE.of_retract

-- after Definition 2.5
#print axioms ECGroups.TrLE.normalizer_eq

-- after Definition 2.5
#print axioms ECGroups.TrLE.centralizer_eq

-- Lemma 3.1, `lem:first-edge`
#print axioms ECGroups.lem_first_edge

-- Lemma 3.2, `lem:abelian-amalgam`
#print axioms ECGroups.lem_abelian_amalgam

-- Proposition 3.3, `prop:finite-amalgam`
#print axioms ECGroups.prop_finite_amalgam

-- Proposition 3.4, `prop:small-amalgam`
#print axioms ECGroups.prop_small_amalgam

-- before Proposition 3.5
#print axioms ECGroups.centralizerExtension_presentation

-- Proposition 3.5, `prop:centralizer-extension`
#print axioms ECGroups.prop_centralizer_extension

-- Lemma 3.6, `lem:limit-abelian`
#print axioms ECGroups.lem_limit_abelian

-- Lemma 3.7, `lem:ec-extension`
#print axioms ECGroups.lem_ec_extension

-- after Definition 4.1
#print axioms ECGroups.def_FR_remark

-- Lemma 4.2, `lem:pair-normal-form`
#print axioms ECGroups.lem_pair_normal_form

-- Lemma 4.3, `lem:generic-escape`
#print axioms ECGroups.lem_generic_escape

-- Lemma 4.4, `lem:separation`
#print axioms ECGroups.lem_separation

-- Proposition 4.5, `prop:automorphism-extension`
#print axioms ECGroups.prop_automorphism_extension

-- Section 4
#print axioms ECGroups.exists_extension_not_extends

-- Lemma 4.6, `lem:rigid-family`
#print axioms ECGroups.lem_rigid_family

-- Proposition 4.7, `prop:rigid-extension`
#print axioms ECGroups.prop_rigid_extension

-- Introduction
#print axioms ECGroups.rigid_extension_determines

-- Lemma 5.1, `lem:free-extension-chain`
#print axioms ECGroups.lem_free_extension_chain

-- Lemma 5.2, `lem:bk`
#print axioms ECGroups.lem_bk

-- before Proposition 5.3
#print axioms ECGroups.sec5_exists_stage

-- before Proposition 5.3
#print axioms ECGroups.sec5_automorphism_unique

-- before Proposition 5.3
#print axioms ECGroups.sec5_restriction

-- Proposition 5.3, `prop:completeness-criterion`
#print axioms ECGroups.prop_completeness_criterion

-- Section 7
#print axioms ECGroups.sec7_le_card_of_maximal

/-! ## Internal results -/

#print axioms ECGroups.isAmalgam_iff

#print axioms ECGroups.IsAmalgam.prefix_mem

#print axioms ECGroups.IsAmalgam.first_edge

#print axioms ECGroups.IsAmalgam.abBound

#print axioms ECGroups.IsAmalgam.kSmall

#print axioms ECGroups.IsCentralizerExtension.exists_hom

#print axioms ECGroups.isCentralizerExtension_iff_ker_eq

#print axioms ECGroups.IsCentralizerExtension.exists_retraction

#print axioms ECGroups.IsCentralizerExtension.commute_iff

#print axioms ECGroups.Adm.trans

#print axioms ECGroups.Adm.of_isAmalgam

#print axioms ECGroups.Adm.of_isCentralizerExtension

#print axioms ECGroups.Adm.of_freeOver

#print axioms ECGroups.Adm.chainUnion

#print axioms ECGroups.limit_abBound

#print axioms ECGroups.exists_ambient

#print axioms ECGroups.Ambient.exists_isAmalgam

#print axioms ECGroups.Ambient.exists_isCentralizerExtension

#print axioms ECGroups.Ambient.exists_freeOver

#print axioms ECGroups.Ambient.exists_embedding

#print axioms ECGroups.freeOver_iff

#print axioms ECGroups.IsFreeTower.injective_lift

#print axioms ECGroups.pair_normal_form

#print axioms ECGroups.FreeExtensionProperty.closure_eq

#print axioms ECGroups.generic_escape

#print axioms ECGroups.separation

#print axioms ECGroups.rigid_family

#print axioms ECGroups.Ambient.exists_kill

#print axioms ECGroups.Ambient.exists_iterated_centralizerExtension

#print axioms ECGroups.Ambient.exists_rigid

#print axioms ECGroups.InductiveClass.exists_isKappaExistentiallyClosed

#print axioms ECGroups.Ambient.exists_kappa_ecExtension

#print axioms ECGroups.Ambient.exists_ecExtension

#print axioms ECGroups.exists_embedding_isKappaExistentiallyClosed

#print axioms ECGroups.exists_isKappaExistentiallyClosed_iff

#print axioms ECGroups.IsKappaExistentiallyClosed.mk_mulAut

#print axioms ECGroups.exists_transfinite_seq

#print axioms ECGroups.exists_injective_gt

#print axioms ECGroups.exists_bookkeeping

#print axioms ECGroups.freeExtensionProperty_of_chain

#print axioms ECGroups.completeness_criterion

#print axioms ECGroups.IsKappaExistentiallyClosed.exists_conj

#print axioms ECGroups.IsKappaExistentiallyClosed.exists_embedding

#print axioms ECGroups.IsKappaExistentiallyClosed.le_card_of_maximal

#print axioms ECGroups.IsKappaExistentiallyClosed.powerlt_eq

#print axioms ECGroups.exists_tasks

#print axioms ECGroups.exists_fg_family

#print axioms ECGroups.exists_chain

#print axioms ECGroups.exists_stage

#print axioms ECGroups.master

#print axioms ECGroups.exists_complete_kappa_ec

#print axioms ECGroups.exists_complete_ec

#print axioms ECGroups.IsBackAndForth.realize_iff

#print axioms ECGroups.InfEquiv.sameFGSubgroups

#print axioms ECGroups.infEquiv_iff_exists_isBackAndForth

#print axioms ECGroups.IsExistentiallyClosed.infEquiv_iff

#print axioms ECGroups.two_power_powerlt

#print axioms ECGroups.two_powerlt_powerlt

#print axioms ECGroups.succ_powerlt

#print axioms ECGroups.isRegular_of_powerlt_eq

#print axioms ECGroups.aleph_two_powerlt_aleph_one
