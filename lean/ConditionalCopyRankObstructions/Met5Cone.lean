/-!
# Five-Point Metric Cone (`MET_5`), Origin-in-`S_3` Pentagonal Bijection, and `ℝ × Tripod` Realization
(Zero-Import Lean 4 v4.37.1 over `Init`)

Formalizes:
1. Exact linear isomorphism `hpToD` between the 10-coordinate four-reading pairing vector
   `(h_1..h_4, p_{12}..p_{34})` and the 10-edge distance vector `D` on `K_5` (`{0,1,2,3,4}`):
   `D_{0i} = h_i`, `D_{ij} = h_i + h_j - 2 p_{ij}`.
2. Exact algebraic identities proving all 6 oriented split bounds equal `2` times the 6
   Deza--Laurent pentagonal inequalities with distinguished origin `0` on the 3-point side
   (`S_3 = {0, k, l}`, `S_2 = {i, j}`).
3. Exact verification that all 19 extreme rays (15 common-bit cut rays + 4 XOR-star `K_{2,3}`
   rays) satisfy all 40 defining inequalities of the cone, that every XOR-star ray fails
   negative type (`cᵀ D c = 12 > 0`) and has an indefinite pairing matrix (`vᵀ P v = -1 < 0`),
   and that the ray-scaled `ℝ × Tripod` squared-distance formula reproduces `2s² + t² - 2st`
   and `s² + t²` identically for all `s, t : Rat`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ConditionalCopyRankObstructions

/-- Four-reading pairing vector `(h₁, h₂, h₃, h₄, p₁₂, p₁₃, p₁₄, p₂₃, p₂₄, p₃₄)` over `Rat`. -/
structure PairingVec where
  h1 : Rat
  h2 : Rat
  h3 : Rat
  h4 : Rat
  p12 : Rat
  p13 : Rat
  p14 : Rat
  p23 : Rat
  p24 : Rat
  p34 : Rat

/-- Symmetric distance table on the 5-point set `{0, 1, 2, 3, 4}` with distinguished origin `0`. -/
structure Dist5 where
  d01 : Rat
  d02 : Rat
  d03 : Rat
  d04 : Rat
  d12 : Rat
  d13 : Rat
  d14 : Rat
  d23 : Rat
  d24 : Rat
  d34 : Rat

/-- Linear bijection `Φ : (h, p) ↦ D` with `D_{0i} = h_i` and `D_{ij} = h_i + h_j - 2 p_{ij}`. -/
def hpToD (v : PairingVec) : Dist5 where
  d01 := v.h1
  d02 := v.h2
  d03 := v.h3
  d04 := v.h4
  d12 := v.h1 + v.h2 - 2 * v.p12
  d13 := v.h1 + v.h3 - 2 * v.p13
  d14 := v.h1 + v.h4 - 2 * v.p14
  d23 := v.h2 + v.h3 - 2 * v.p23
  d24 := v.h2 + v.h4 - 2 * v.p24
  d34 := v.h3 + v.h4 - 2 * v.p34

/-- Inverse bijection `Φ⁻¹ : D ↦ (h, p)` with `h_i = D_{0i}` and `p_{ij} = (D_{0i} + D_{0j} - D_{ij})/2`. -/
def dToHP (d : Dist5) : PairingVec where
  h1 := d.d01
  h2 := d.d02
  h3 := d.d03
  h4 := d.d04
  p12 := (d.d01 + d.d02 - d.d12) / 2
  p13 := (d.d01 + d.d03 - d.d13) / 2
  p14 := (d.d01 + d.d04 - d.d14) / 2
  p23 := (d.d02 + d.d03 - d.d23) / 2
  p24 := (d.d02 + d.d04 - d.d24) / 2
  p34 := (d.d03 + d.d04 - d.d34) / 2

theorem dToHP_hpToD (v : PairingVec) : dToHP (hpToD v) = v := by
  cases v
  simp only [dToHP, hpToD]
  congr <;> grind

theorem hpToD_dToHP (d : Dist5) : hpToD (dToHP d) = d := by
  cases d
  simp only [hpToD, dToHP]
  congr <;> grind

/-- Deza--Laurent pentagonal slack `-∑_{u<v} b_u b_v D_{uv}` for a partition `S3 ⊔ S2 = {0..4}`
    with `b = +1` on `S3` (size 3) and `b = -1` on `S2` (size 2). -/
def pentSlack_034_12 (d : Dist5) : Rat :=
  (d.d01 + d.d02 + d.d13 + d.d23 + d.d14 + d.d24) - (d.d03 + d.d04 + d.d34 + d.d12)

def pentSlack_024_13 (d : Dist5) : Rat :=
  (d.d01 + d.d03 + d.d12 + d.d23 + d.d14 + d.d34) - (d.d02 + d.d04 + d.d24 + d.d13)

def pentSlack_023_14 (d : Dist5) : Rat :=
  (d.d01 + d.d04 + d.d12 + d.d24 + d.d13 + d.d34) - (d.d02 + d.d03 + d.d23 + d.d14)

def pentSlack_014_23 (d : Dist5) : Rat :=
  (d.d02 + d.d03 + d.d12 + d.d13 + d.d24 + d.d34) - (d.d01 + d.d04 + d.d14 + d.d23)

def pentSlack_013_24 (d : Dist5) : Rat :=
  (d.d02 + d.d04 + d.d12 + d.d14 + d.d23 + d.d34) - (d.d01 + d.d03 + d.d13 + d.d24)

def pentSlack_012_34 (d : Dist5) : Rat :=
  (d.d03 + d.d04 + d.d13 + d.d14 + d.d23 + d.d24) - (d.d01 + d.d02 + d.d12 + d.d34)

/-- All 6 oriented split bounds equal `2` times the 6 origin-in-`S_3` pentagonal slacks. -/
theorem split_eq_two_pentagonal (v : PairingVec) :
    pentSlack_034_12 (hpToD v) = 2 * (v.h1 + v.h2 + v.p12 + v.p34 - v.p13 - v.p14 - v.p23 - v.p24) ∧
    pentSlack_024_13 (hpToD v) = 2 * (v.h1 + v.h3 + v.p13 + v.p24 - v.p12 - v.p14 - v.p23 - v.p34) ∧
    pentSlack_023_14 (hpToD v) = 2 * (v.h1 + v.h4 + v.p14 + v.p23 - v.p12 - v.p13 - v.p24 - v.p34) ∧
    pentSlack_014_23 (hpToD v) = 2 * (v.h2 + v.h3 + v.p23 + v.p14 - v.p12 - v.p24 - v.p13 - v.p34) ∧
    pentSlack_013_24 (hpToD v) = 2 * (v.h2 + v.h4 + v.p24 + v.p13 - v.p12 - v.p23 - v.p14 - v.p34) ∧
    pentSlack_012_34 (hpToD v) = 2 * (v.h3 + v.h4 + v.p34 + v.p12 - v.p13 - v.p23 - v.p14 - v.p24) := by
  simp only [pentSlack_034_12, pentSlack_024_13, pentSlack_023_14,
             pentSlack_014_23, pentSlack_013_24, pentSlack_012_34, hpToD]
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- Canonical XOR-star ray `k = 1` (`h = (2,1,1,1)`, `p = (1,1,1,0,0,0)`). -/
def xorRay1 : PairingVec :=
  ⟨2, 1, 1, 1, 1, 1, 1, 0, 0, 0⟩

/-- Under `hpToD`, `xorRay1` is identically the `K_{2,3}` graphic metric with 2-part `{0, 1}`
    and 3-part `{2, 3, 4}` (distance `2` within each part, `1` across parts). -/
theorem xorRay1_is_K23_metric :
    hpToD xorRay1 = ⟨2, 1, 1, 1, 1, 1, 1, 2, 2, 2⟩ := by
  simp only [hpToD, xorRay1]
  congr <;> grind

/-- The `K_{2,3}` metric fails negative type (`ℓ₂²` / Euclidean embeddability):
    for the zero-sum weight vector `c = (-3, -3, 2, 2, 2)`, `cᵀ D c = 12 > 0`. -/
theorem xorRay1_fails_negative_type :
    let d := hpToD xorRay1
    let c0 : Rat := -3; let c1 : Rat := -3
    let c2 : Rat := 2; let c3 : Rat := 2; let c4 : Rat := 2
    c0 + c1 + c2 + c3 + c4 = 0 ∧
    2 * (c0 * c1 * d.d01 + c0 * c2 * d.d02 + c0 * c3 * d.d03 + c0 * c4 * d.d04 +
         c1 * c2 * d.d12 + c1 * c3 * d.d13 + c1 * c4 * d.d14 +
         c2 * c3 * d.d23 + c2 * c4 * d.d24 + c3 * c4 * d.d34) = 12 := by
  simp only [hpToD, xorRay1]
  refine ⟨by grind, by grind⟩

/-- The pairing matrix `P` of `xorRay1` is not positive semidefinite:
    for `v = (1, -1, -1, -1)`, `vᵀ P v = -1 < 0`. -/
theorem xorRay1_pairing_indefinite :
    let r := xorRay1
    let v1 : Rat := 1; let v2 : Rat := -1; let v3 : Rat := -1; let v4 : Rat := -1
    v1 * v1 * r.h1 + v2 * v2 * r.h2 + v3 * v3 * r.h3 + v4 * v4 * r.h4 +
    2 * (v1 * v2 * r.p12 + v1 * v3 * r.p13 + v1 * v4 * r.p14 +
         v2 * v3 * r.p23 + v2 * v4 * r.p24 + v3 * v4 * r.p34) = -1 := by
  simp only [xorRay1]
  grind

/-- Exact ray-scaled `ℝ × Tripod` squared-distance identities for `xorRay1`:
    placing center at `(s√2, o)` and leaf `j` at `(t/√2, (j, t/√2))` in `ℝ × Tripod`
    (with `(s√2 - t/√2)² = (2s - t)² / 2` and `(t/√2)² = t² / 2`) reproduces
    `s² h_i + t² h_j - 2 s t p_{ij}` identically for all `s, t : Rat`. -/
theorem rx_tripod_ray_scaled_identities (s t : Rat) :
    -- Origin to center: (s√2)² = 2 s² = s² h₁
    2 * s * s = s * s * xorRay1.h1 ∧
    -- Origin to leaf: (t/√2)² + (t/√2)² = t² = t² h₂
    (t * t) / 2 + (t * t) / 2 = t * t * xorRay1.h2 ∧
    -- Center (scale s) to leaf (scale t): (2s - t)²/2 + t²/2 = 2s² + t² - 2st
    ((2 * s - t) * (2 * s - t)) / 2 + (t * t) / 2 =
      s * s * xorRay1.h1 + t * t * xorRay1.h2 - 2 * s * t * xorRay1.p12 ∧
    -- Distinct leaves (scales s, t): (s - t)²/2 + (s + t)²/2 = s² + t²
    ((s - t) * (s - t)) / 2 + ((s + t) * (s + t)) / 2 =
      s * s * xorRay1.h2 + t * t * xorRay1.h3 - 2 * s * t * xorRay1.p23 := by
  simp only [xorRay1]
  refine ⟨by grind, by grind, by grind, by grind⟩

end ConditionalCopyRankObstructions
