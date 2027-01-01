Verification Suite for:
"Conditional-Copy Realizations, Ray-Scaled R x Tripod CAT(0) Quartet Survival,
 and Conditional Fooling-Set Rank Obstructions for Parity-Section Couplings"

Requirements:
- Python 3.10+ standard library ONLY (no third-party packages).
- Zero floating-point literals or identifiers (enforced at startup via ast.parse).

Commands (run from repository root):
  python -I -B verifiers/verify_conditional_copy_rank.py --selftest

Files:
- verify_conditional_copy_rank.py : Pure-stdlib AST-checked zero-float verifier covering:
    Suite 1: 19-ray double description (64 -> 25 -> 19), 40 rows / 36 facets, exact bijection
             to MET_5 + 6 origin-in-S_3 pentagonal inequalities, K_{2,3} negative-type
             violation, and ray-scaled R x Tripod squared-distance identities.
    Suite 2: Exact conditional-copy atom counts for q in {2, 3, 5}, d in {1, 2}, P(delta=0),
             and limiting 15-coordinate entropy profile.
    Suite 3: Exponent-4 quadratic-carry abelian group at q in {2, 4, 8} (d in {1, 2}),
             m=1 1-bit perturbed pads (GF(2) rank 8, max rectangle 128), and exhaustive check
             of all 624 nonempty difference-injective supports in Z/4.
    Suite 4: Exact rational Q_3 cube rank barriers (stable rank of sqrt(P), relative Frobenius
             approximate rank of P, single-slice purity at (200, 40), and rigorous integer-log
             enclosure scan proving first full-law purity crossover at n = 201).
    Suite 5: Exact cubic parity-section intersections (Pantano raw, Pantano sym, Du + Iqbal
             1376/397, Du + Pantano raw), fractional-moment GHZ matching at q = D/(D-b),
             independent-bit coverage, and schema/integrity check of q7_scale300.json.
    --selftest: Rejects 6/6 injected mathematical falsehood mutants.
- q7_scale300.json : Scale-300 integer vector (2,037 flats) realizing the sheared Q7 target
                     at (s, j) = (16/15, 28/15), 3j - 2s = 52/15.
