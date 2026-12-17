import StabilizerGM

/-!
# Complete Axiom Audit (`100%` of Public Theorems in `StabilizerGM`)

Prints axioms for every single public theorem across all four modules (47 theorems).
Expected output: ONLY `propext` / `Quot.sound` / `[]` (ZERO `sorryAx`,
ZERO `Classical.choice`, ZERO `Lean.ofReduceBool` / `native_decide`).
-/

-- StabilizerGM.Basic (19 theorems)
#print axioms StabilizerGM.GF4.add_comm
#print axioms StabilizerGM.GF4.add_self
#print axioms StabilizerGM.GF4.add_assoc
#print axioms StabilizerGM.GF4.mul_comm
#print axioms StabilizerGM.GF4.mul_assoc
#print axioms StabilizerGM.GF4.mul_add
#print axioms StabilizerGM.GF4.frob_invol
#print axioms StabilizerGM.GF4.mul_inv_self
#print axioms StabilizerGM.GF4.zeta_cube
#print axioms StabilizerGM.commInt_diag_zero
#print axioms StabilizerGM.commInt_skew
#print axioms StabilizerGM.commGF4_diag_zero
#print axioms StabilizerGM.commGF4_symm
#print axioms StabilizerGM.complement_disjoint_of_union_univ
#print axioms StabilizerGM.pow2_even_of_lt
#print axioms StabilizerGM.pow2_mod4_zero_of_ge2
#print axioms StabilizerGM.z4_single_plus_trace_cancel
#print axioms StabilizerGM.z4_commutator_pair_cancel
#print axioms StabilizerGM.coxeter_exponent_cancellation

-- StabilizerGM.CoxeterAndSemisimple (7 theorems)
#print axioms StabilizerGM.pigeonhole_succ
#print axioms StabilizerGM.pigeonhole_equal_phase
#print axioms StabilizerGM.odd_group_order_mod2
#print axioms StabilizerGM.corrected_eq37_sector_identity
#print axioms StabilizerGM.q4_n3_sector_identity
#print axioms StabilizerGM.q5_n3_sector_identity
#print axioms StabilizerGM.phi6_gaussian_anomaly_identity

-- StabilizerGM.ModularDefect (13 theorems)
#print axioms StabilizerGM.reduced_rank_modular_drop
#print axioms StabilizerGM.psi4_semisimple_half_rank
#print axioms StabilizerGM.psi4_modular_half_rank
#print axioms StabilizerGM.kernel_dim_semisimple
#print axioms StabilizerGM.kernel_dim_modular
#print axioms StabilizerGM.modular_drop_zero_at_n2
#print axioms StabilizerGM.modular_drop_pos_for_n_ge_3
#print axioms StabilizerGM.witMod3_zero_r2_sum
#print axioms StabilizerGM.witMod3_zero_diag_sum
#print axioms StabilizerGM.witMod3_r3_dependent
#print axioms StabilizerGM.witMod2_zero_r2_sum
#print axioms StabilizerGM.witMod2_zero_diag_sum
#print axioms StabilizerGM.witMod2_r3_dependent

-- StabilizerGM.SixQubitRefutation (8 theorems)
#print axioms StabilizerGM.five_qubit_named_states_zero_residual
#print axioms StabilizerGM.p6_strict_collapse_violation
#print axioms StabilizerGM.dual_vector_annihilates_lower_parties
#print axioms StabilizerGM.no_universal_affine_collapse_q5_n4_p2
#print axioms StabilizerGM.qutrit_q4_n3_dual_annihilates
#print axioms StabilizerGM.no_universal_affine_collapse_q4_n3_p3
#print axioms StabilizerGM.qubit_q6_n4_dual_annihilates_all_8_shapes
#print axioms StabilizerGM.no_universal_affine_collapse_q6_n4_p2
