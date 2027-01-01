# Zero-Import Lean 4 Formalization (`lean/`)

Toolchain: `leanprover/lean4:v4.37.1` (zero external dependencies; uses `Init` only).

## Build and Axiom Audit

```bash
cd lean
lake build ConditionalCopyRankObstructions Verify
```

`Verify.lean` guards `#print axioms` via `#guard_msgs` on all 28 public theorem declarations, confirming:
- `0 sorry`, `0 native_decide`, `0` custom axioms;
- 17 algebraic theorems (`Char2Pairing.*` and `AbelianGroup.*`) depend on **zero** axioms;
- 11 rational-arithmetic theorems (`Met5Cone.*`, `pantano_raw_intersection_rat`, `du_iqbal_intersection_rat`, `du_pantano_raw_intersection_rat`, `cubic_exponent_hierarchy`) depend only on standard Lean 4 kernel axioms `[propext, Classical.choice, Quot.sound]`.

## Modules & Specification Status

- `ConditionalCopyRankObstructions/Met5Cone.lean`: `PairingVec`, `Dist5`, `hpToD`, `dToHP`, `split_eq_two_pentagonal`, `xorRay1_is_K23_metric`, `xorRay1_fails_negative_type`, `xorRay1_pairing_indefinite`, `rx_tripod_ray_scaled_identities`.
- `ConditionalCopyRankObstructions/QuadraticCarry.lean`: Abstract characteristic-2 `Char2Pairing` structure (`qadd`, `qzero`, `qneg`, `qsub`), commutativity, identity, inverse, associativity, `qdouble`, `qexponent_four`, and `affine_block_cancellation`.
- `ConditionalCopyRankObstructions/FoolingSetAndPantano.lean`: Minimal `AbelianGroup` interface, `zero_add`, `neg_add`, `add_left_cancel`, `eq_sum_imp_eq_crossed_diff`, `diffInj_equal_sum_fooling_set`, `diffInj_rectangle_sum_inj`, `pantano_raw_intersection_rat`, `du_iqbal_intersection_rat`, `du_pantano_raw_intersection_rat`, and `cubic_exponent_hierarchy`.

*Scope and specification status:* These 28 theorems formalize the algebraic and rational statements; the probability, realizability, and extremal-limit arguments in the manuscript remain hand proofs. All hand-made structures and definitions (`PairingVec`, `Dist5`, `hpToD`, `dToHP`, `pentSlack_*`, `Char2Pairing`, `AbelianGroup`, `DiffInj`) are **specification unreviewed** (not backed by a Mathlib or standard-library equivalence proof).
