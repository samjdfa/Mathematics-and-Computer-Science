import P1_PrescribedSubsets.Proofs.Annihilator
import P1_PrescribedSubsets.Proofs.Blocks
import P1_PrescribedSubsets.Proofs.Capacity
import P1_PrescribedSubsets.Proofs.Characteristic
import P1_PrescribedSubsets.Proofs.CompressData
import P1_PrescribedSubsets.Proofs.Compression
import P1_PrescribedSubsets.Proofs.Construction
import P1_PrescribedSubsets.Proofs.Coordinates
import P1_PrescribedSubsets.Proofs.Copies
import P1_PrescribedSubsets.Proofs.Cut
import P1_PrescribedSubsets.Proofs.Deletion
import P1_PrescribedSubsets.Proofs.Extensions
import P1_PrescribedSubsets.Proofs.FieldPadding
import P1_PrescribedSubsets.Proofs.InvariantCut
import P1_PrescribedSubsets.Proofs.Lift
import P1_PrescribedSubsets.Proofs.MinorTest
import P1_PrescribedSubsets.Proofs.Plane
import P1_PrescribedSubsets.Proofs.Quotas
import P1_PrescribedSubsets.Proofs.Realize
import P1_PrescribedSubsets.Proofs.Routes
import P1_PrescribedSubsets.Proofs.Separation
import P1_PrescribedSubsets.Proofs.TraceCut
import P1_PrescribedSubsets.Proofs.Types
import P1_PrescribedSubsets.Proofs.Walk
import P1_PrescribedSubsets.Proofs.WalkSum
import P1_PrescribedSubsets.Proofs.Core
import P1_PrescribedSubsets.Proofs.Endpoint
import P1_PrescribedSubsets.Proofs.FieldSteps
import P1_PrescribedSubsets.Proofs.Fresh
import P1_PrescribedSubsets.Proofs.Matroids
import P1_PrescribedSubsets.Proofs.Obstruction
import P1_PrescribedSubsets.Proofs.Ordered
import P1_PrescribedSubsets.Proofs.P1
import P1_PrescribedSubsets.Proofs.PartnerPartition
import P1_PrescribedSubsets.Proofs.RankPartition
import P1_PrescribedSubsets.Proofs.Replacement
import P1_PrescribedSubsets.Proofs.Representation
import P1_PrescribedSubsets.Proofs.Return
import P1_PrescribedSubsets.Proofs.Serial
import P1_PrescribedSubsets.Proofs.Small
import P1_PrescribedSubsets.Proofs.Sums
import P1_PrescribedSubsets.Proofs.Threshold
import P1_PrescribedSubsets.Proofs.Triples
import P1_PrescribedSubsets.Proofs.VectorMatroid

/-! Serial symmetric exchange of prescribed subsets. See README.md for coverage and hypotheses. -/

#check BasisExchange.P1.initial
#print axioms BasisExchange.P1.initial

#check BasisExchange.P1.first
#print axioms BasisExchange.P1.first

#check BasisExchange.P1.last
#print axioms BasisExchange.P1.last

#check BasisExchange.P1.no_four_trades
#print axioms BasisExchange.P1.no_four_trades

#check BasisExchange.P1.no_extended
#print axioms BasisExchange.P1.no_extended

#check BasisExchange.P1.one_return
#print axioms BasisExchange.P1.one_return

#check BasisExchange.P1.full_reversal
#print axioms BasisExchange.P1.full_reversal

#check BasisExchange.P1.bits_surjective
#print axioms BasisExchange.P1.bits_surjective

#check BasisExchange.P1.columns_sum
#print axioms BasisExchange.P1.columns_sum

#check BasisExchange.P1.unit_sum
#print axioms BasisExchange.P1.unit_sum

#check BasisExchange.P1.independent_iff_linearIndependent
#print axioms BasisExchange.P1.independent_iff_linearIndependent

#check BasisExchange.P1.valid_iff_linearIndependent
#print axioms BasisExchange.P1.valid_iff_linearIndependent

#check BasisExchange.P1.ABasis_columns
#print axioms BasisExchange.P1.ABasis_columns

#check BasisExchange.P1.BBasis_columns
#print axioms BasisExchange.P1.BBasis_columns

#check BasisExchange.P1.vectorTrail_iff
#print axioms BasisExchange.P1.vectorTrail_iff

#check BasisExchange.P1.no_vector_trail
#print axioms BasisExchange.P1.no_vector_trail

#check BasisExchange.P1.vector_full_reversal
#print axioms BasisExchange.P1.vector_full_reversal

#check BasisExchange.P1.Triples.Geometry.parallel_of_dependent
#print axioms BasisExchange.P1.Triples.Geometry.parallel_of_dependent

#check BasisExchange.P1.Triples.Geometry.crossing
#print axioms BasisExchange.P1.Triples.Geometry.crossing

#check BasisExchange.P1.Triples.Geometry.fresh_parallel
#print axioms BasisExchange.P1.Triples.Geometry.fresh_parallel

#check BasisExchange.P1.Triples.Geometry.first_final_two
#print axioms BasisExchange.P1.Triples.Geometry.first_final_two

#check BasisExchange.P1.Triples.Geometry.serial_of_replacement
#print axioms BasisExchange.P1.Triples.Geometry.serial_of_replacement

#check BasisExchange.P1.Triples.Geometry.excluded_pair_cover
#print axioms BasisExchange.P1.Triples.Geometry.excluded_pair_cover

#check BasisExchange.P1.Triples.Geometry.common_nonloop
#print axioms BasisExchange.P1.Triples.Geometry.common_nonloop

#check BasisExchange.P1.Triples.tri_fork
#print axioms BasisExchange.P1.Triples.tri_fork

#check BasisExchange.P1.Triples.symmetric_exchange
#print axioms BasisExchange.P1.Triples.symmetric_exchange

#check BasisExchange.P1.Triples.common_bases_iff
#print axioms BasisExchange.P1.Triples.common_bases_iff

#check BasisExchange.P1.Triples.no_singleton_cover
#print axioms BasisExchange.P1.Triples.no_singleton_cover

#check BasisExchange.P1.Triples.reduced_exchange
#print axioms BasisExchange.P1.Triples.reduced_exchange

#check BasisExchange.P1.Triples.tri_vertex_extend
#print axioms BasisExchange.P1.Triples.tri_vertex_extend

#check BasisExchange.P1.Triples.tri_pair_extend
#print axioms BasisExchange.P1.Triples.tri_pair_extend

#check BasisExchange.P1.Triples.closure_of_not_pair
#print axioms BasisExchange.P1.Triples.closure_of_not_pair

#check BasisExchange.P1.Triples.replacement_of_cover
#print axioms BasisExchange.P1.Triples.replacement_of_cover

#check BasisExchange.P1.Triples.replacement_of_endpoint
#print axioms BasisExchange.P1.Triples.replacement_of_endpoint

#check BasisExchange.P1.Triples.reduced_serial_of_endpoint
#print axioms BasisExchange.P1.Triples.reduced_serial_of_endpoint

#check BasisExchange.P1.Triples.prescribed_triple_of_endpoint
#print axioms BasisExchange.P1.Triples.prescribed_triple_of_endpoint

#check BasisExchange.P1.FieldSteps.annihilator_containment
#print axioms BasisExchange.P1.FieldSteps.annihilator_containment

#check BasisExchange.P1.FieldSteps.trace_cast_zero
#print axioms BasisExchange.P1.FieldSteps.trace_cast_zero

#check BasisExchange.P1.FieldSteps.Eproj_image
#print axioms BasisExchange.P1.FieldSteps.Eproj_image

#check BasisExchange.P1.FieldSteps.Fproj_image
#print axioms BasisExchange.P1.FieldSteps.Fproj_image

#check BasisExchange.P1.FieldSteps.Eproj_idempotent
#print axioms BasisExchange.P1.FieldSteps.Eproj_idempotent

#check BasisExchange.P1.FieldSteps.Fproj_idempotent
#print axioms BasisExchange.P1.FieldSteps.Fproj_idempotent

#check BasisExchange.P1.FieldSteps.difference_formula
#print axioms BasisExchange.P1.FieldSteps.difference_formula

#check BasisExchange.P1.Partition.rank_contract_add
#print axioms BasisExchange.P1.Partition.rank_contract_add

#check BasisExchange.P1.Partition.rank_submod
#print axioms BasisExchange.P1.Partition.rank_submod

#check BasisExchange.P1.Partition.partitioned_feasible
#print axioms BasisExchange.P1.Partition.partitioned_feasible

#check BasisExchange.P1.Partition.tight_parts_bases
#print axioms BasisExchange.P1.Partition.tight_parts_bases

#check BasisExchange.P1.Partition.tight_contract_feasible
#print axioms BasisExchange.P1.Partition.tight_contract_feasible

#check BasisExchange.P1.Partition.singleton_contract_feasible
#print axioms BasisExchange.P1.Partition.singleton_contract_feasible

#check BasisExchange.P1.Partition.join_tight_partitions
#print axioms BasisExchange.P1.Partition.join_tight_partitions

#check BasisExchange.P1.Partition.attach_singleton
#print axioms BasisExchange.P1.Partition.attach_singleton

#check BasisExchange.P1.Partition.partition_of_feasible
#print axioms BasisExchange.P1.Partition.partition_of_feasible

#check BasisExchange.P1.Triples.endpoint_feasible
#print axioms BasisExchange.P1.Triples.endpoint_feasible

#check BasisExchange.P1.Triples.multiple_exchange_disjoint
#print axioms BasisExchange.P1.Triples.multiple_exchange_disjoint

#check BasisExchange.P1.Triples.core_base_iff
#print axioms BasisExchange.P1.Triples.core_base_iff

#check BasisExchange.P1.Triples.contract_common_bases
#print axioms BasisExchange.P1.Triples.contract_common_bases

#check BasisExchange.P1.Triples.core_bases
#print axioms BasisExchange.P1.Triples.core_bases

#check BasisExchange.P1.Triples.lift_left
#print axioms BasisExchange.P1.Triples.lift_left

#check BasisExchange.P1.Triples.lift_right
#print axioms BasisExchange.P1.Triples.lift_right

#check BasisExchange.P1.Triples.multiple_exchange
#print axioms BasisExchange.P1.Triples.multiple_exchange

#check BasisExchange.P1.Triples.prefix_state_equalities
#print axioms BasisExchange.P1.Triples.prefix_state_equalities

#check BasisExchange.P1.Triples.prescribed_triple_disjoint_ground
#print axioms BasisExchange.P1.Triples.prescribed_triple_disjoint_ground

#check BasisExchange.P1.Triples.prescribed_triple
#print axioms BasisExchange.P1.Triples.prescribed_triple

#check BasisExchange.P1.Triples.prescribed_triple_finite
#print axioms BasisExchange.P1.Triples.prescribed_triple_finite

#check BasisExchange.P1.Serial.path_subsets
#print axioms BasisExchange.P1.Serial.path_subsets

#check BasisExchange.P1.Serial.path_cards
#print axioms BasisExchange.P1.Serial.path_cards

#check BasisExchange.P1.Serial.path_good
#print axioms BasisExchange.P1.Serial.path_good

#check BasisExchange.P1.Serial.serial_triple
#print axioms BasisExchange.P1.Serial.serial_triple

#check BasisExchange.P1.Serial.serial_empty
#print axioms BasisExchange.P1.Serial.serial_empty

#check BasisExchange.P1.Serial.serial_single
#print axioms BasisExchange.P1.Serial.serial_single

#check BasisExchange.P1.Serial.sum_path_project
#print axioms BasisExchange.P1.Serial.sum_path_project

#check BasisExchange.P1.Serial.sum_serial_project
#print axioms BasisExchange.P1.Serial.sum_serial_project

#check BasisExchange.P1.Serial.rankOne_base
#print axioms BasisExchange.P1.Serial.rankOne_base

#check BasisExchange.P1.Serial.pad_card
#print axioms BasisExchange.P1.Serial.pad_card

#check BasisExchange.P1.Serial.pad_base
#print axioms BasisExchange.P1.Serial.pad_base

#check BasisExchange.P1.Serial.serial_pair
#print axioms BasisExchange.P1.Serial.serial_pair

#check BasisExchange.P1.Serial.prescribed_at_most_three
#print axioms BasisExchange.P1.Serial.prescribed_at_most_three

#check BasisExchange.P1.Serial.prescribed_at_most_three_finite
#print axioms BasisExchange.P1.Serial.prescribed_at_most_three_finite

#check BasisExchange.P1.Serial.path_orders
#print axioms BasisExchange.P1.Serial.path_orders

#check BasisExchange.P1.Serial.next_not_mem_take
#print axioms BasisExchange.P1.Serial.next_not_mem_take

#check BasisExchange.P1.Serial.orders_path
#print axioms BasisExchange.P1.Serial.orders_path

#check BasisExchange.P1.Serial.serial_iff_ordered
#print axioms BasisExchange.P1.Serial.serial_iff_ordered

#check BasisExchange.P1.Serial.threshold_positive
#print axioms BasisExchange.P1.Serial.threshold_positive

#check BasisExchange.P1.Represented.indep_span_dim
#print axioms BasisExchange.P1.Represented.indep_span_dim

#check BasisExchange.P1.Represented.vector_augment
#print axioms BasisExchange.P1.Represented.vector_augment

#check BasisExchange.P1.Represented.vector_ground
#print axioms BasisExchange.P1.Represented.vector_ground

#check BasisExchange.P1.Represented.vector_indep_iff
#print axioms BasisExchange.P1.Represented.vector_indep_iff

#check BasisExchange.P1.Represented.vector_base_of_card
#print axioms BasisExchange.P1.Represented.vector_base_of_card

#check BasisExchange.P1.Represented.sum_column_indep
#print axioms BasisExchange.P1.Represented.sum_column_indep

#check BasisExchange.P1.Represented.vector_sum
#print axioms BasisExchange.P1.Represented.vector_sum

#check BasisExchange.P1.Obstruction.labels_disjoint
#print axioms BasisExchange.P1.Obstruction.labels_disjoint

#check BasisExchange.P1.Obstruction.left_card
#print axioms BasisExchange.P1.Obstruction.left_card

#check BasisExchange.P1.Obstruction.right_card
#print axioms BasisExchange.P1.Obstruction.right_card

#check BasisExchange.P1.Obstruction.X₀_subset
#print axioms BasisExchange.P1.Obstruction.X₀_subset

#check BasisExchange.P1.Obstruction.X₀_card
#print axioms BasisExchange.P1.Obstruction.X₀_card

#check BasisExchange.P1.Obstruction.left_indep
#print axioms BasisExchange.P1.Obstruction.left_indep

#check BasisExchange.P1.Obstruction.right_indep
#print axioms BasisExchange.P1.Obstruction.right_indep

#check BasisExchange.P1.Obstruction.M₀_left
#print axioms BasisExchange.P1.Obstruction.M₀_left

#check BasisExchange.P1.Obstruction.M₀_right
#print axioms BasisExchange.P1.Obstruction.M₀_right

#check BasisExchange.P1.Obstruction.pack_bit
#print axioms BasisExchange.P1.Obstruction.pack_bit

#check BasisExchange.P1.Obstruction.pack_mono
#print axioms BasisExchange.P1.Obstruction.pack_mono

#check BasisExchange.P1.Obstruction.pack_singleton
#print axioms BasisExchange.P1.Obstruction.pack_singleton

#check BasisExchange.P1.Obstruction.single_unit
#print axioms BasisExchange.P1.Obstruction.single_unit

#check BasisExchange.P1.Obstruction.pack_X₀
#print axioms BasisExchange.P1.Obstruction.pack_X₀

#check BasisExchange.P1.Obstruction.holding_eq_left
#print axioms BasisExchange.P1.Obstruction.holding_eq_left

#check BasisExchange.P1.Obstruction.holding_eq_right
#print axioms BasisExchange.P1.Obstruction.holding_eq_right

#check BasisExchange.P1.Obstruction.valid_of_good
#print axioms BasisExchange.P1.Obstruction.valid_of_good

#check BasisExchange.P1.Obstruction.first_prefix
#print axioms BasisExchange.P1.Obstruction.first_prefix

#check BasisExchange.P1.Obstruction.no_original_serial
#print axioms BasisExchange.P1.Obstruction.no_original_serial

#check BasisExchange.P1.Obstruction.extra_left_base
#print axioms BasisExchange.P1.Obstruction.extra_left_base

#check BasisExchange.P1.Obstruction.extra_right_base
#print axioms BasisExchange.P1.Obstruction.extra_right_base

#check BasisExchange.P1.Obstruction.expanded_binary
#print axioms BasisExchange.P1.Obstruction.expanded_binary

#check BasisExchange.P1.Obstruction.expanded_bases
#print axioms BasisExchange.P1.Obstruction.expanded_bases

#check BasisExchange.P1.Obstruction.expanded_disjoint
#print axioms BasisExchange.P1.Obstruction.expanded_disjoint

#check BasisExchange.P1.Obstruction.expanded_prescribed
#print axioms BasisExchange.P1.Obstruction.expanded_prescribed

#check BasisExchange.P1.Obstruction.expanded_marked_card
#print axioms BasisExchange.P1.Obstruction.expanded_marked_card

#check BasisExchange.P1.Obstruction.expanded_rank
#print axioms BasisExchange.P1.Obstruction.expanded_rank

#check BasisExchange.P1.Obstruction.expanded_no_serial
#print axioms BasisExchange.P1.Obstruction.expanded_no_serial

#check BasisExchange.P1.Obstruction.prescribed_counterexample
#print axioms BasisExchange.P1.Obstruction.prescribed_counterexample

#check BasisExchange.P1.Obstruction.threshold_negative
#print axioms BasisExchange.P1.Obstruction.threshold_negative

/-! Further results and explicit conditional implications. -/

#check BasisExchange.P1.Minors.read_synth
#print axioms BasisExchange.P1.Minors.read_synth

#check BasisExchange.P1.Minors.synth_out
#print axioms BasisExchange.P1.Minors.synth_out

#check BasisExchange.P1.Minors.eval_row
#print axioms BasisExchange.P1.Minors.eval_row

#check BasisExchange.P1.Minors.coordinate_identity
#print axioms BasisExchange.P1.Minors.coordinate_identity

#check BasisExchange.P1.Minors.tight_annihilator
#print axioms BasisExchange.P1.Minors.tight_annihilator

#check BasisExchange.P1.Minors.annihilator
#print axioms BasisExchange.P1.Minors.annihilator

#check BasisExchange.P1.Blocks.identity
#print axioms BasisExchange.P1.Blocks.identity

#check BasisExchange.P1.Blocks.injective
#print axioms BasisExchange.P1.Blocks.injective

#check BasisExchange.P1.Blocks.surjective
#print axioms BasisExchange.P1.Blocks.surjective

#check BasisExchange.P1.Blocks.disjoint
#print axioms BasisExchange.P1.Blocks.disjoint

#check BasisExchange.P1.Blocks.offH
#print axioms BasisExchange.P1.Blocks.offH

#check BasisExchange.P1.Blocks.offG
#print axioms BasisExchange.P1.Blocks.offG

#check BasisExchange.P1.Blocks.diagonal
#print axioms BasisExchange.P1.Blocks.diagonal

#check BasisExchange.P1.Cut.Linked.flip
#print axioms BasisExchange.P1.Cut.Linked.flip

#check BasisExchange.P1.Cut.linked_reduction
#print axioms BasisExchange.P1.Cut.linked_reduction

#check BasisExchange.P1.Cut.replace_at
#print axioms BasisExchange.P1.Cut.replace_at

#check BasisExchange.P1.Cut.positive_quota
#print axioms BasisExchange.P1.Cut.positive_quota

#check BasisExchange.P1.Cut.rank_one_replacement
#print axioms BasisExchange.P1.Cut.rank_one_replacement

#check BasisExchange.P1.Cut.spare
#print axioms BasisExchange.P1.Cut.spare

#check BasisExchange.P1.Coordinates.diagonal_zero
#print axioms BasisExchange.P1.Coordinates.diagonal_zero

#check BasisExchange.P1.Coordinates.two_traces
#print axioms BasisExchange.P1.Coordinates.two_traces

#check BasisExchange.P1.Coordinates.arithmetic
#print axioms BasisExchange.P1.Coordinates.arithmetic

#check BasisExchange.P1.Coordinates.necessary
#print axioms BasisExchange.P1.Coordinates.necessary

#check BasisExchange.P1.Compress.span_test
#print axioms BasisExchange.P1.Compress.span_test

#check BasisExchange.P1.Compress.expand_subset
#print axioms BasisExchange.P1.Compress.expand_subset

#check BasisExchange.P1.Compress.sparsify
#print axioms BasisExchange.P1.Compress.sparsify

#check BasisExchange.P1.Compress.U_entry
#print axioms BasisExchange.P1.Compress.U_entry

#check BasisExchange.P1.Compress.T_entry
#print axioms BasisExchange.P1.Compress.T_entry

#check BasisExchange.P1.Compress.small_identity
#print axioms BasisExchange.P1.Compress.small_identity

#check BasisExchange.P1.Compress.chain
#print axioms BasisExchange.P1.Compress.chain

#check BasisExchange.P1.Compress.lift_order
#print axioms BasisExchange.P1.Compress.lift_order

#check BasisExchange.P1.Compress.compression
#print axioms BasisExchange.P1.Compress.compression

#check BasisExchange.P1.Blocks.separation
#print axioms BasisExchange.P1.Blocks.separation

#check BasisExchange.P1.Blocks.construction
#print axioms BasisExchange.P1.Blocks.construction

#check BasisExchange.P1.Coordinates.coords
#print axioms BasisExchange.P1.Coordinates.coords

#check BasisExchange.P1.Coordinates.in_span
#print axioms BasisExchange.P1.Coordinates.in_span

#check BasisExchange.P1.Coordinates.base_span
#print axioms BasisExchange.P1.Coordinates.base_span

#check BasisExchange.P1.Coordinates.span_zero
#print axioms BasisExchange.P1.Coordinates.span_zero

#check BasisExchange.P1.Coordinates.swap
#print axioms BasisExchange.P1.Coordinates.swap

#check BasisExchange.P1.Coordinates.proj_apply
#print axioms BasisExchange.P1.Coordinates.proj_apply

#check BasisExchange.P1.Coordinates.proj_col
#print axioms BasisExchange.P1.Coordinates.proj_col

#check BasisExchange.P1.Coordinates.expand
#print axioms BasisExchange.P1.Coordinates.expand

#check BasisExchange.P1.Coordinates.trace_sum
#print axioms BasisExchange.P1.Coordinates.trace_sum

#check BasisExchange.P1.Obstruction.repeated_distance
#print axioms BasisExchange.P1.Obstruction.repeated_distance

#check BasisExchange.P1.Cut.obstruction
#print axioms BasisExchange.P1.Cut.obstruction

#check BasisExchange.P1.Cut.Split.flip
#print axioms BasisExchange.P1.Cut.Split.flip

#check BasisExchange.P1.Cut.tight_partition
#print axioms BasisExchange.P1.Cut.tight_partition

#check BasisExchange.P1.BinaryTypes.pool_contains
#print axioms BasisExchange.P1.BinaryTypes.pool_contains

#check BasisExchange.P1.BinaryTypes.deletion_sound
#print axioms BasisExchange.P1.BinaryTypes.deletion_sound

#check BasisExchange.P1.BinaryTypes.clique_of_run
#print axioms BasisExchange.P1.BinaryTypes.clique_of_run

#check BasisExchange.P1.BinaryTypes.failure_candidate
#print axioms BasisExchange.P1.BinaryTypes.failure_candidate

#check BasisExchange.P1.BinaryTypes.fits_separates
#print axioms BasisExchange.P1.BinaryTypes.fits_separates

#check BasisExchange.P1.BinaryTypes.separation_of_run
#print axioms BasisExchange.P1.BinaryTypes.separation_of_run

#check BasisExchange.P1.Appendix.four_of_other_characteristic
#print axioms BasisExchange.P1.Appendix.four_of_other_characteristic

#check BasisExchange.P1.Appendix.nonseparated_extension
#print axioms BasisExchange.P1.Appendix.nonseparated_extension

#check BasisExchange.P1.Appendix.triple_of_classification
#print axioms BasisExchange.P1.Appendix.triple_of_classification

#check BasisExchange.P1.Blocks.padded
#print axioms BasisExchange.P1.Blocks.padded

#check BasisExchange.P1.Cut.partition_good
#print axioms BasisExchange.P1.Cut.partition_good

#check BasisExchange.P1.Cut.invariant_cut_at
#print axioms BasisExchange.P1.Cut.invariant_cut_at

#check BasisExchange.P1.Cut.invariant_cut
#print axioms BasisExchange.P1.Cut.invariant_cut

#check BasisExchange.P1.Compress.eval_eq
#print axioms BasisExchange.P1.Compress.eval_eq

#check BasisExchange.P1.Compress.eval_unit
#print axioms BasisExchange.P1.Compress.eval_unit

#check BasisExchange.P1.Compress.left_lift
#print axioms BasisExchange.P1.Compress.left_lift

#check BasisExchange.P1.Compress.right_lift
#print axioms BasisExchange.P1.Compress.right_lift

#check BasisExchange.P1.Compress.held_card
#print axioms BasisExchange.P1.Compress.held_card

#check BasisExchange.P1.Minors.test_entry
#print axioms BasisExchange.P1.Minors.test_entry

#check BasisExchange.P1.Minors.single_minor
#print axioms BasisExchange.P1.Minors.single_minor

#check BasisExchange.P1.Minors.two_minors
#print axioms BasisExchange.P1.Minors.two_minors

#check BasisExchange.P1.Minors.outputs_indep
#print axioms BasisExchange.P1.Minors.outputs_indep

#check BasisExchange.P1.Minors.rows_indep
#print axioms BasisExchange.P1.Minors.rows_indep

#check BasisExchange.P1.Minors.first_support
#print axioms BasisExchange.P1.Minors.first_support

#check BasisExchange.P1.Appendix.in_plane_le
#print axioms BasisExchange.P1.Appendix.in_plane_le

#check BasisExchange.P1.Appendix.endpoint_count
#print axioms BasisExchange.P1.Appendix.endpoint_count

#check BasisExchange.P1.Appendix.plane_separation
#print axioms BasisExchange.P1.Appendix.plane_separation

#check BasisExchange.P1.Appendix.template_failure
#print axioms BasisExchange.P1.Appendix.template_failure

#check BasisExchange.P1.Realize.left_quota
#print axioms BasisExchange.P1.Realize.left_quota

#check BasisExchange.P1.Realize.right_detect
#print axioms BasisExchange.P1.Realize.right_detect

#check BasisExchange.P1.Realize.right_quota
#print axioms BasisExchange.P1.Realize.right_quota

#check BasisExchange.P1.Realize.separate
#print axioms BasisExchange.P1.Realize.separate

#check BasisExchange.P1.Realize.unit_apply
#print axioms BasisExchange.P1.Realize.unit_apply

#check BasisExchange.P1.Realize.units
#print axioms BasisExchange.P1.Realize.units

#check BasisExchange.P1.Realize.col_mark
#print axioms BasisExchange.P1.Realize.col_mark

#check BasisExchange.P1.Realize.col_other
#print axioms BasisExchange.P1.Realize.col_other

#check BasisExchange.P1.Realize.mark_in
#print axioms BasisExchange.P1.Realize.mark_in

#check BasisExchange.P1.Realize.other_in
#print axioms BasisExchange.P1.Realize.other_in

#check BasisExchange.P1.Realize.injM
#print axioms BasisExchange.P1.Realize.injM

#check BasisExchange.P1.Realize.injB
#print axioms BasisExchange.P1.Realize.injB

#check BasisExchange.P1.Realize.disj
#print axioms BasisExchange.P1.Realize.disj

#check BasisExchange.P1.Realize.marked
#print axioms BasisExchange.P1.Realize.marked

#check BasisExchange.P1.Realize.cardX
#print axioms BasisExchange.P1.Realize.cardX

#check BasisExchange.P1.Realize.cardB
#print axioms BasisExchange.P1.Realize.cardB

#check BasisExchange.P1.Realize.right_base
#print axioms BasisExchange.P1.Realize.right_base

#check BasisExchange.P1.Realize.left_base
#print axioms BasisExchange.P1.Realize.left_base

#check BasisExchange.P1.Realize.full_rank
#print axioms BasisExchange.P1.Realize.full_rank

#check BasisExchange.P1.Realize.base_zero
#print axioms BasisExchange.P1.Realize.base_zero

#check BasisExchange.P1.Realize.first_test
#print axioms BasisExchange.P1.Realize.first_test

#check BasisExchange.P1.Obstruction.ends
#print axioms BasisExchange.P1.Obstruction.ends

#check BasisExchange.P1.Obstruction.start_route
#print axioms BasisExchange.P1.Obstruction.start_route

#check BasisExchange.P1.Obstruction.step_route
#print axioms BasisExchange.P1.Obstruction.step_route

#check BasisExchange.P1.Obstruction.common_three
#print axioms BasisExchange.P1.Obstruction.common_three

#check BasisExchange.P1.Obstruction.five_route
#print axioms BasisExchange.P1.Obstruction.five_route

#check BasisExchange.P1.Obstruction.eight_route
#print axioms BasisExchange.P1.Obstruction.eight_route

#check BasisExchange.P1.Obstruction.reversal_ordered
#print axioms BasisExchange.P1.Obstruction.reversal_ordered

#check BasisExchange.P1.Obstruction.distance_five
#print axioms BasisExchange.P1.Obstruction.distance_five

#check BasisExchange.P1.Cut.no_order
#print axioms BasisExchange.P1.Cut.no_order

#check BasisExchange.P1.Cut.bound_of_split
#print axioms BasisExchange.P1.Cut.bound_of_split

#check BasisExchange.P1.Cut.bound_disjoint
#print axioms BasisExchange.P1.Cut.bound_disjoint

#check BasisExchange.P1.Cut.rank_bound
#print axioms BasisExchange.P1.Cut.rank_bound

#check BasisExchange.P1.Coordinates.span_count
#print axioms BasisExchange.P1.Coordinates.span_count

#check BasisExchange.P1.Coordinates.project_kill
#print axioms BasisExchange.P1.Coordinates.project_kill

#check BasisExchange.P1.Coordinates.invariant_span
#print axioms BasisExchange.P1.Coordinates.invariant_span

#check BasisExchange.P1.Coordinates.partial_trace
#print axioms BasisExchange.P1.Coordinates.partial_trace

#check BasisExchange.P1.BinaryTypes.count
#print axioms BasisExchange.P1.BinaryTypes.count

#check BasisExchange.P1.BinaryTypes.support_spans
#print axioms BasisExchange.P1.BinaryTypes.support_spans

#check BasisExchange.P1.BinaryTypes.indep_left
#print axioms BasisExchange.P1.BinaryTypes.indep_left

#check BasisExchange.P1.BinaryTypes.indep_right
#print axioms BasisExchange.P1.BinaryTypes.indep_right

#check BasisExchange.P1.BinaryTypes.pull
#print axioms BasisExchange.P1.BinaryTypes.pull

#check BasisExchange.P1.BinaryTypes.lift_types
#print axioms BasisExchange.P1.BinaryTypes.lift_types

#check BasisExchange.P1.BinaryTypes.no_type_chain
#print axioms BasisExchange.P1.BinaryTypes.no_type_chain

#check BasisExchange.P1.Serial.fresh_left
#print axioms BasisExchange.P1.Serial.fresh_left

#check BasisExchange.P1.Serial.fresh_walk
#print axioms BasisExchange.P1.Serial.fresh_walk

#check BasisExchange.P1.Serial.walk_bound
#print axioms BasisExchange.P1.Serial.walk_bound

#check BasisExchange.P1.Serial.short_walk
#print axioms BasisExchange.P1.Serial.short_walk

#check BasisExchange.P1.Serial.walk_bases
#print axioms BasisExchange.P1.Serial.walk_bases

#check BasisExchange.P1.Serial.walk_origins
#print axioms BasisExchange.P1.Serial.walk_origins

#check BasisExchange.P1.Serial.project_walk
#print axioms BasisExchange.P1.Serial.project_walk

#check BasisExchange.P1.Serial.walk_left
#print axioms BasisExchange.P1.Serial.walk_left

#check BasisExchange.P1.Serial.add_walk
#print axioms BasisExchange.P1.Serial.add_walk

#check BasisExchange.P1.Serial.add_distance
#print axioms BasisExchange.P1.Serial.add_distance

