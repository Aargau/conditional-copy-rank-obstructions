# Zero-Import Lean 4 Formalization (`lean/`)

Toolchain: `leanprover/lean4:v4.37.1` (zero external dependencies; uses `Init` only).

## Build and Axiom Audit

```bash
cd lean
lake build ConditionalCopyRankObstructions Verify
```

`Verify.lean` runs `#print axioms` on all 20 exported theorems, confirming:
- `0 sorry`, `0 native_decide`, `0` custom axioms;
- 10 algebraic theorems (`Char2Pairing.*` and `AbelianGroup.*`) depend on **zero** axioms;
- 10 rational-arithmetic theorems (`Met5Cone.*`, `pantano_raw_intersection_rat`, `du_iqbal_intersection_rat`, `cubic_exponent_hierarchy`) depend only on standard Lean 4 kernel axioms `[propext, Classical.choice, Quot.sound]`.

## Modules & Specification Status

- `ConditionalCopyRankObstructions/Met5Cone.lean`: `PairingVec`, `Dist5`, `hpToD`, `dToHP`, `split_eq_two_pentagonal`, `xorRay1_is_K23_metric`, `xorRay1_fails_negative_type`, `xorRay1_pairing_indefinite`, `rx_tripod_ray_scaled_identities`.
- `ConditionalCopyRankObstructions/QuadraticCarry.lean`: Abstract characteristic-2 `Char2Pairing` structure (`qadd`, `qzero`, `qneg`, `qsub`), commutativity, identity, inverse, associativity, `qdouble`, `qexponent_four`, and `affine_block_cancellation`.
- `ConditionalCopyRankObstructions/FoolingSetAndPantano.lean`: Minimal `AbelianGroup` interface, `eq_sum_imp_eq_crossed_diff`, `diffInj_equal_sum_fooling_set`, `diffInj_rectangle_sum_inj`, `pantano_raw_intersection_rat`, `du_iqbal_intersection_rat`, and `cubic_exponent_hierarchy`.

*Specification audit note:* All structures (`PairingVec`, `Dist5`, `Char2Pairing`, `AbelianGroup`) are lightweight concrete definitions over `Init` (awaiting independent blind specification review under Gate 2).
