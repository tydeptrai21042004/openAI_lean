/-
Copyright (c) 2026 Đặng Bá Ty. All rights reserved.
Authors: Đặng Bá Ty
-/

import TrilinearHilbert

/-!
# Axiom audit

Every line should report only `propext`, `Classical.choice` and `Quot.sound`.
-/

#print axioms TrilinearHilbert.Manuscript.main_theorem
#print axioms TrilinearHilbert.InverseU3.lengSahSawhney
#print axioms TrilinearHilbert.InverseU3.lengSahSawhneyNilmanifold
#print axioms TrilinearHilbert.InverseU3.bogolyubov
#print axioms TrilinearHilbert.InverseU3.bsg
#print axioms TrilinearHilbert.InverseU3.bohr_corr
#print axioms TrilinearHilbert.Manuscript.lengSahSawhney_of_nilmanifold
#print axioms TrilinearHilbert.Manuscript.Nil.intervalU3_eq
#print axioms TrilinearHilbert.Manuscript.Nil.heisenberg
#print axioms TrilinearHilbert.Manuscript.Nil.Nilmanifold.model_simplyConnected
#print axioms TrilinearHilbert.Manuscript.Nil.Nilmanifold.L_bracket
#print axioms TrilinearHilbert.Manuscript.Nil.Nilmanifold.exp_deriv
#print axioms TrilinearHilbert.Manuscript.Nil.Nilmanifold.Γ_discrete
#print axioms TrilinearHilbert.Manuscript.Nil.Nilmanifold.quotient_compact
#print axioms TrilinearHilbert.Manuscript.lemma_2_1
#print axioms TrilinearHilbert.Manuscript.theorem_2_2
#print axioms TrilinearHilbert.Manuscript.proposition_2_3
#print axioms TrilinearHilbert.Native.local_q_bound
#print axioms TrilinearHilbert.Manuscript.LocalForm.HI_two_L1
#print axioms TrilinearHilbert.Native.outer_uniform_of_normalized
#print axioms TrilinearHilbert.Native.full_main_of_normalized
#print axioms TrilinearHilbert.main_of_base_expansion
#print axioms TrilinearHilbert.lemma_3_1
#print axioms TrilinearHilbert.lemma_3_2
#print axioms TrilinearHilbert.lemma_3_3
#print axioms TrilinearHilbert.lemma_3_4
#print axioms TrilinearHilbert.Manuscript.Tiny.height_bins_count
#print axioms TrilinearHilbert.Manuscript.Tiny.scales_count
#print axioms TrilinearHilbert.Manuscript.Tiny.scale_sum
#print axioms TrilinearHilbert.Manuscript.Chart.translate_exists
#print axioms TrilinearHilbert.Manuscript.Chart.exists_period
#print axioms TrilinearHilbert.Manuscript.Bands.lemma_4_2_multivariable
#print axioms TrilinearHilbert.Manuscript.Weyl.lemma_4_3
#print axioms TrilinearHilbert.Manuscript.Weyl.lemma_4_4
#print axioms TrilinearHilbert.Manuscript.Chart.lemma_4_5
#print axioms TrilinearHilbert.Manuscript.VonNeumann.lemma_4_6_first
#print axioms TrilinearHilbert.Manuscript.Weyl.lemma_4_6_second
#print axioms TrilinearHilbert.Manuscript.Cube.cube_L2_circle
#print axioms TrilinearHilbert.Manuscript.Cube.unorm_add_L2
#print axioms TrilinearHilbert.Manuscript.Decomposition.lemma_4_9
#print axioms TrilinearHilbert.Manuscript.Decomposition.lemma_4_10
#print axioms TrilinearHilbert.Manuscript.VonNeumann.lemma_4_11_first
#print axioms TrilinearHilbert.Manuscript.LocalForm.HI_two_L1
#print axioms TrilinearHilbert.Manuscript.Detect.lemma_4_12
#print axioms TrilinearHilbert.Manuscript.MeanZero.lemma_5_1
#print axioms TrilinearHilbert.Manuscript.MeanZero.corollary_5_2
#print axioms TrilinearHilbert.Manuscript.MeanZero.estimate_7
#print axioms TrilinearHilbert.Manuscript.MeanZero.replace_two
#print axioms TrilinearHilbert.Manuscript.LocalFit.lemma_5_4
#print axioms TrilinearHilbert.Manuscript.LocalFit.lemma_5_5_tuple
#print axioms TrilinearHilbert.Manuscript.LocalFit.lemma_5_5_limit
#print axioms TrilinearHilbert.Manuscript.MeanZero.prop_5_6
#print axioms TrilinearHilbert.Manuscript.MeanZero.prop_5_6_tuple
#print axioms TrilinearHilbert.Manuscript.Bands.lemma_5_7_count
#print axioms TrilinearHilbert.Manuscript.Bands.lemma_5_7_sum
#print axioms TrilinearHilbert.Manuscript.Bands.prop_5_8_tuple
#print axioms TrilinearHilbert.Manuscript.Separate.lemma_6_1
#print axioms TrilinearHilbert.Manuscript.TagPath.path_endpoints
#print axioms TrilinearHilbert.Manuscript.Mask.exceptional_roots
#print axioms TrilinearHilbert.Manuscript.Mask.mask_inclusion
#print axioms TrilinearHilbert.Manuscript.Mask.mask_neighbor_closure
#print axioms TrilinearHilbert.Manuscript.Mask.mask_separation
#print axioms TrilinearHilbert.Manuscript.Endpoint.lemma_6_5
#print axioms TrilinearHilbert.Manuscript.Separate.lemma_6_6
#print axioms TrilinearHilbert.Manuscript.Catalog.lemma_6_7
#print axioms TrilinearHilbert.Manuscript.Catalog.proposition_6_8
#print axioms TrilinearHilbert.Manuscript.Catalog.Dat.lemma_6_9_closed
#print axioms TrilinearHilbert.lemma_7_1
#print axioms TrilinearHilbert.Manuscript.ShortBlock.lemma_7_2
#print axioms TrilinearHilbert.Manuscript.Side.lemma_7_3
#print axioms TrilinearHilbert.Manuscript.Side.lemma_7_3_shared
#print axioms TrilinearHilbert.Manuscript.Side.lemma_7_4
#print axioms TrilinearHilbert.Manuscript.Near.prop_7_5
#print axioms TrilinearHilbert.Manuscript.Modes.lemma_8_1
#print axioms TrilinearHilbert.Manuscript.Tiny.exceptional_blocks
#print axioms TrilinearHilbert.Manuscript.Tiny.tiny_of_mem
#print axioms TrilinearHilbert.Manuscript.Components.System.coherence
#print axioms TrilinearHilbert.Manuscript.Components.System.core_const
#print axioms TrilinearHilbert.Manuscript.Components.System.core_coherence
#print axioms TrilinearHilbert.Manuscript.Components.System.core_upper_density
#print axioms TrilinearHilbert.Manuscript.entry_rank_summation
#print axioms TrilinearHilbert.Manuscript.bad_density_chains
#print axioms TrilinearHilbert.Manuscript.Stab.height_stabilization
#print axioms TrilinearHilbert.Manuscript.Modes.lemma_8_7
#print axioms TrilinearHilbert.Manuscript.Modes.lemma_8_8
#print axioms TrilinearHilbert.Manuscript.Modes.prop_8_9
#print axioms TrilinearHilbert.Manuscript.Modes.lemma_8_11
#print axioms TrilinearHilbert.Manuscript.Modes.prop_8_12
#print axioms TrilinearHilbert.lemma_9_1
#print axioms TrilinearHilbert.Manuscript.Freq.prop_9_2
#print axioms TrilinearHilbert.Manuscript.Core.prop_9_3
#print axioms TrilinearHilbert.Manuscript.Sec10.retained_bound
#print axioms TrilinearHilbert.Manuscript.Sec10.num_goal
#print axioms TrilinearHilbert.Manuscript.Sec10.remaining_of_active
#print axioms TrilinearHilbert.Manuscript.Sec10.expansion_of_active
#print axioms TrilinearHilbert.Manuscript.Classic.scalar_input
#print axioms TrilinearHilbert.Manuscript.Classic.rdf_input
#print axioms TrilinearHilbert.Hartley.truncHar_of_parity
#print axioms TrilinearHilbert.Hartley.truncHar_expand
#print axioms TrilinearHilbert.Hartley.bound_of_parity
#print axioms TrilinearHilbert.Hartley.transfer_lower_parity
#print axioms TrilinearHilbert.Hartley.transfer_parity_iff
#print axioms TrilinearHilbert.Hartley.transfer_lower
#print axioms TrilinearHilbert.Hartley.transfer_upper
#print axioms TrilinearHilbert.Hartley.hartley_even_odd
#print axioms TrilinearHilbert.Hartley.hartley_L3_iff
