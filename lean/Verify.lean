import ConditionalCopyRankObstructions

/-!
# Guarded Axiom Audit (`Verify.lean`)

Guards `#print axioms` via `#guard_msgs` on all 28 public theorem declarations in
`ConditionalCopyRankObstructions`:
- 17 algebraic theorems (`AbelianGroup.*`, `Char2Pairing.*`) depend on zero axioms;
- 11 rational-arithmetic theorems (`Met5Cone.*`, cubic intersections, and hierarchy)
  depend only on standard Lean 4 kernel axioms `[propext, Classical.choice, Quot.sound]`.
-/

/-- info: 'ConditionalCopyRankObstructions.AbelianGroup.zero_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConditionalCopyRankObstructions.AbelianGroup.zero_add

/-- info: 'ConditionalCopyRankObstructions.AbelianGroup.neg_add' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConditionalCopyRankObstructions.AbelianGroup.neg_add

/-- info: 'ConditionalCopyRankObstructions.AbelianGroup.add_left_cancel' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConditionalCopyRankObstructions.AbelianGroup.add_left_cancel

/-- info: 'ConditionalCopyRankObstructions.AbelianGroup.eq_sum_imp_eq_crossed_diff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConditionalCopyRankObstructions.AbelianGroup.eq_sum_imp_eq_crossed_diff

/-- info: 'ConditionalCopyRankObstructions.AbelianGroup.diffInj_equal_sum_fooling_set' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConditionalCopyRankObstructions.AbelianGroup.diffInj_equal_sum_fooling_set

/-- info: 'ConditionalCopyRankObstructions.AbelianGroup.diffInj_rectangle_sum_inj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConditionalCopyRankObstructions.AbelianGroup.diffInj_rectangle_sum_inj

/-- info: 'ConditionalCopyRankObstructions.pantano_raw_intersection_rat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConditionalCopyRankObstructions.pantano_raw_intersection_rat

/-- info: 'ConditionalCopyRankObstructions.du_iqbal_intersection_rat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConditionalCopyRankObstructions.du_iqbal_intersection_rat

/-- info: 'ConditionalCopyRankObstructions.du_pantano_raw_intersection_rat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConditionalCopyRankObstructions.du_pantano_raw_intersection_rat

/-- info: 'ConditionalCopyRankObstructions.cubic_exponent_hierarchy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConditionalCopyRankObstructions.cubic_exponent_hierarchy

/-- info: 'ConditionalCopyRankObstructions.dToHP_hpToD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConditionalCopyRankObstructions.dToHP_hpToD

/-- info: 'ConditionalCopyRankObstructions.hpToD_dToHP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConditionalCopyRankObstructions.hpToD_dToHP

/-- info: 'ConditionalCopyRankObstructions.split_eq_two_pentagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConditionalCopyRankObstructions.split_eq_two_pentagonal

/-- info: 'ConditionalCopyRankObstructions.xorRay1_is_K23_metric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConditionalCopyRankObstructions.xorRay1_is_K23_metric

/-- info: 'ConditionalCopyRankObstructions.xorRay1_fails_negative_type' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConditionalCopyRankObstructions.xorRay1_fails_negative_type

/-- info: 'ConditionalCopyRankObstructions.xorRay1_pairing_indefinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConditionalCopyRankObstructions.xorRay1_pairing_indefinite

/-- info: 'ConditionalCopyRankObstructions.rx_tripod_ray_scaled_identities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ConditionalCopyRankObstructions.rx_tripod_ray_scaled_identities

/-- info: 'ConditionalCopyRankObstructions.Char2Pairing.vadd_zero_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConditionalCopyRankObstructions.Char2Pairing.vadd_zero_right

/-- info: 'ConditionalCopyRankObstructions.Char2Pairing.kadd_zero_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConditionalCopyRankObstructions.Char2Pairing.kadd_zero_right

/-- info: 'ConditionalCopyRankObstructions.Char2Pairing.dot_zero_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConditionalCopyRankObstructions.Char2Pairing.dot_zero_right

/-- info: 'ConditionalCopyRankObstructions.Char2Pairing.dot_add_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConditionalCopyRankObstructions.Char2Pairing.dot_add_right

/-- info: 'ConditionalCopyRankObstructions.Char2Pairing.qadd_comm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConditionalCopyRankObstructions.Char2Pairing.qadd_comm

/-- info: 'ConditionalCopyRankObstructions.Char2Pairing.qadd_zero_left' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConditionalCopyRankObstructions.Char2Pairing.qadd_zero_left

/-- info: 'ConditionalCopyRankObstructions.Char2Pairing.qadd_inv_right' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConditionalCopyRankObstructions.Char2Pairing.qadd_inv_right

/-- info: 'ConditionalCopyRankObstructions.Char2Pairing.qadd_assoc' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConditionalCopyRankObstructions.Char2Pairing.qadd_assoc

/-- info: 'ConditionalCopyRankObstructions.Char2Pairing.qdouble' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConditionalCopyRankObstructions.Char2Pairing.qdouble

/-- info: 'ConditionalCopyRankObstructions.Char2Pairing.qexponent_four' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConditionalCopyRankObstructions.Char2Pairing.qexponent_four

/-- info: 'ConditionalCopyRankObstructions.Char2Pairing.affine_block_cancellation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms ConditionalCopyRankObstructions.Char2Pairing.affine_block_cancellation
