/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Free236Machines

/-!
# Draft 2 Axiom Verification Audit for `Free236Machines`

Prints the Lean 4 kernel axioms used by each explicitly queried public theorem and lemma
across the modules of `Free236Machines` (134 explicitly listed public theorems, excluding
compiler-generated auxiliary theorems such as `*.eq_1` and the calibration suite in
`Sanity.lean`). A clean audit must show ONLY Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) — NEVER `sorryAx`, `Lean.ofReduceBool`,
`Lean.trustCompiler`, or any custom axiom.
-/

-- CertChecker.lean (8 public theorems)
#print axioms Free236Machines.gcdFuel_eq_gcd
#print axioms Free236Machines.decodeCodeAux_injective
#print axioms Free236Machines.evalABCode_sound
#print axioms Free236Machines.checkPair_sound
#print axioms Free236Machines.checkRange_sound
#print axioms Free236Machines.rowOk_of_checkRange
#print axioms Free236Machines.rowOk_append
#print axioms Free236Machines.rowOk_quad

-- CertShard01..10.lean (10 public theorems)
#print axioms Free236Machines.shard01_ok
#print axioms Free236Machines.shard02_ok
#print axioms Free236Machines.shard03_ok
#print axioms Free236Machines.shard04_ok
#print axioms Free236Machines.shard05_ok
#print axioms Free236Machines.shard06_ok
#print axioms Free236Machines.shard07_ok
#print axioms Free236Machines.shard08_ok
#print axioms Free236Machines.shard09_ok
#print axioms Free236Machines.shard10_ok

-- Defs.lean (28 public theorems)
#print axioms Free236Machines.not_isFree_iff_hasCollision
#print axioms Free236Machines.affineComp_assoc
#print axioms Free236Machines.affineComp_one_right
#print axioms Free236Machines.affineComp_one_left
#print axioms Free236Machines.press_eq_affineComp
#print axioms Free236Machines.evalWord_nil
#print axioms Free236Machines.evalWord_append
#print axioms Free236Machines.evalWord_cons
#print axioms Free236Machines.evalWord_concat
#print axioms Free236Machines.applyWord_nil
#print axioms Free236Machines.applyWord_cons
#print axioms Free236Machines.applyWord_append
#print axioms Free236Machines.applyWord_eq_evalWord
#print axioms Free236Machines.applyWord_eq_iff_evalWord_eq
#print axioms Free236Machines.isFree_iff_applyWord_injective
#print axioms Free236Machines.evalAB_fst_pos
#print axioms Free236Machines.evalAB_fst_eq_one_iff
#print axioms Free236Machines.evalWord_eq_evalAB
#print axioms Free236Machines.evalWord_fst_eq_evalAB
#print axioms Free236Machines.evalWord_normalForm_eq_evalAB
#print axioms Free236Machines.evalWord_fst_ne_zero
#print axioms Free236Machines.btn_slope_ne_zero
#print axioms Free236Machines.evalWord_left_cancel
#print axioms Free236Machines.evalWord_right_cancel
#print axioms Free236Machines.evalWord_map_ringHom
#print axioms Free236Machines.isFree_map_of_injective
#print axioms Free236Machines.isFree_intCast_iff
#print axioms Free236Machines.isFree_ratCast_iff

-- Conjugacy.lean (19 public theorems)
#print axioms Free236Machines.evalWord_b2_b3_eq_b3_b2_iff
#print axioms Free236Machines.not_isFree_of_two_mul_eq
#print axioms Free236Machines.commute_all_of_degenerate_zero
#print axioms Free236Machines.evalWord_conj
#print axioms Free236Machines.applyWord_conj
#print axioms Free236Machines.denom_conj
#print axioms Free236Machines.numer_conj
#print axioms Free236Machines.ratio_conj
#print axioms Free236Machines.isFree_conj_iff
#print axioms Free236Machines.eq_conj_canonical
#print axioms Free236Machines.isFree_iff_canonical
#print axioms Free236Machines.exists_conj_of_ratio_eq
#print axioms Free236Machines.isFree_iff_of_ratio_eq
#print axioms Free236Machines.ratio_normalForm
#print axioms Free236Machines.isFree_iff_normalForm_int
#print axioms Free236Machines.collision_b6_b2_b3_iff
#print axioms Free236Machines.collision_b6_b3_b2_iff
#print axioms Free236Machines.collision_b2_b6_b6_b2_iff
#print axioms Free236Machines.collision_b3_b6_b6_b3_iff

-- Klarner.lean (17 public theorems)
#print axioms Free236Machines.applyBtn_invBtn
#print axioms Free236Machines.invBtn_applyBtn
#print axioms Free236Machines.applyWord_invWord
#print axioms Free236Machines.invWord_applyWord
#print axioms Free236Machines.invWord_eq_of_evalWord_eq
#print axioms Free236Machines.isFree_of_open_ping_pong
#print axioms Free236Machines.isFree_klarner_0_2_3_rat
#print axioms Free236Machines.isFree_klarner_0_3_10_rat
#print axioms Free236Machines.isFree_klarner_2_0_15_rat
#print axioms Free236Machines.klarner_isFree
#print axioms Free236Machines.klarner_six_ratios
#print axioms Free236Machines.klarner_six_all_free
#print axioms Free236Machines.six_stick_orders_ratios
#print axioms Free236Machines.stick_cut_0_2_3
#print axioms Free236Machines.evalAB_injective
#print axioms Free236Machines.collision_fixes_unique_ratio
#print axioms Free236Machines.irrational_ratio_isFree

-- Examples.lean (14 public theorems)
#print axioms Free236Machines.example_1_1_1_ratio
#print axioms Free236Machines.example_1_1_1_collision
#print axioms Free236Machines.example_1_1_1_orbit_one
#print axioms Free236Machines.example_1_1_1_not_isFree
#print axioms Free236Machines.example_1_1_1_mult12_table
#print axioms Free236Machines.example_1_1_1_stick_collision
#print axioms Free236Machines.example_1_1_1_minimal_mult12
#print axioms Free236Machines.example_1_0_8_ratio
#print axioms Free236Machines.example_1_0_8_collision
#print axioms Free236Machines.example_1_0_8_orbit_one
#print axioms Free236Machines.example_1_0_8_not_isFree
#print axioms Free236Machines.extremal_height30_collision
#print axioms Free236Machines.extremal_height100_longest_collision
#print axioms Free236Machines.extremal_height100_max_mult_collision

-- CensusHeight100.lean (11 public theorems)
#print axioms Free236Machines.all_shards_ok
#print axioms Free236Machines.not_isFree_pos_of_checkPair
#print axioms Free236Machines.not_isFree_neg_of_checkPair
#print axioms Free236Machines.height100_coprime_not_isFree
#print axioms Free236Machines.height100_all_collide
#print axioms Free236Machines.height100_classification
#print axioms Free236Machines.isFree_int_iff_of_bounds
#print axioms Free236Machines.int_triples_le_12_iff
#print axioms Free236Machines.countReducedBlock_add
#print axioms Free236Machines.exact_reduced_ratio_counts
#print axioms Free236Machines.exact_triples_le_12_counts

-- Main.lean (5 public theorems)
#print axioms Free236Machines.main_ratio_decides_freeness
#print axioms Free236Machines.main_klarner_sufficiency
#print axioms Free236Machines.main_irrational_ratio_free
#print axioms Free236Machines.main_height100_iff
#print axioms Free236Machines.main_int_triples_le_12_iff

-- Draft2.lean (22 public theorems)
#print axioms Free236Machines.degenerate_conj_zero
#print axioms Free236Machines.eq_conj_inf_canonical
#print axioms Free236Machines.ratio_pos_normalForm
#print axioms Free236Machines.eq_conj_pos_canonical
#print axioms Free236Machines.isFree_iff_pos_normalForm_int
#print axioms Free236Machines.evalAB_cons_fst
#print axioms Free236Machines.evalAB_concat_fst
#print axioms Free236Machines.short_word_collision_iff
#print axioms Free236Machines.minimal_collision_distinct_ends
#print axioms Free236Machines.six_stick_orders_tile_unit_interval
#print axioms Free236Machines.stick_overlap_1_1_1
#print axioms Free236Machines.extremal_height100_max_mult_lengths
#print axioms Free236Machines.extremal_random400_collision
#print axioms Free236Machines.extremal_near_3_2_collision
#print axioms Free236Machines.extremal_near_10_3_collision
#print axioms Free236Machines.extremal_near_m5_4_collision
#print axioms Free236Machines.thm_conjugacy_complete
#print axioms Free236Machines.thm_klarner_complete
#print axioms Free236Machines.thm_irrational_complete
#print axioms Free236Machines.prop_short_loci_complete
#print axioms Free236Machines.prop_int_cube_counts_complete
#print axioms Free236Machines.prop_witnesses_complete
