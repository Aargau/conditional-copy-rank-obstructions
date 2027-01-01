/-!
# Difference-Injective Fooling-Set Structure and Cubic Parity-Section Intersections
(Zero-Import Lean 4 v4.37.1 over `Init`)

Formalizes:
1. Universal abelian-group crossed-difference theorem: if `a - b` is injective on a support
   `E ⊆ G × G`, then (i) sum `a + b` is injective on every complete rectangle `R × T ⊆ E`, and
   (ii) on every equal-sum fiber `F_s = {(a, b) ∈ E : a + b = s}`, no two distinct pairs
   `(a, b), (a', b') ∈ F_s` can have both crossed pairs `(a, b') ∈ E` and `(a', b) ∈ E`
   (i.e. the fiber submatrix `N` obeys the Dietzfelbinger--Hromkovič--Schnitger fooling-set
   identity `N ∘ Nᵀ = I`).
2. Exact rational linear-combination theorems (zero-import over `Rat`) for:
   - Unsymmetrized Pantano `Q7D_chained` + `8/3` unsheared Q7 intersection:
     `3J - 2L ≤ 488563632578891 / 140933047845384 * n < (52 / 15) * n`.
   - G. Du (Dec 19) asymmetric all-groups inequality + sheared Iqbal facet (`67J - 46L ≤ 76n`):
     `3J - 2L ≤ (1376 / 397) * n`, gain `4 / 5955` over `52 / 15`.
   - G. Du (Dec 19) + unsymmetrized Pantano `Q7D_chained` raw weights:
     `3J - 2L ≤ 2583644635481647 / 745430803455218 * n`.
   - Exact fractional-moment GHZ-rate matching identity at `q = D / (D - b)` for `B_q = (a + c)/(D - b)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ConditionalCopyRankObstructions

/-- Minimal abelian group interface over `Init` (no Mathlib dependency). -/
structure AbelianGroup (G : Type) where
  zero : G
  add : G → G → G
  neg : G → G
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_zero : ∀ x, add x zero = x
  add_neg : ∀ x, add x (neg x) = zero

namespace AbelianGroup

variable {G : Type} (A : AbelianGroup G)

def sub (x y : G) : G := A.add x (A.neg y)

theorem zero_add (x : G) : A.add A.zero x = x := by
  rw [A.add_comm, A.add_zero]

theorem neg_add (x : G) : A.add (A.neg x) x = A.zero := by
  rw [A.add_comm, A.add_neg]

theorem add_left_cancel {x y z : G} (h : A.add x y = A.add x z) : y = z := by
  have h1 : A.add (A.neg x) (A.add x y) = A.add (A.neg x) (A.add x z) := congrArg (A.add (A.neg x)) h
  rw [← A.add_assoc, ← A.add_assoc, A.neg_add, A.zero_add, A.zero_add] at h1
  exact h1

/-- Key abelian identity: `a + b = a' + b' → a - b' = a' - b`. -/
theorem eq_sum_imp_eq_crossed_diff {a b a' b' : G}
    (hsum : A.add a b = A.add a' b') :
    A.sub a b' = A.sub a' b := by
  -- Show `add (add b b') (sub a b') = add (add b b') (sub a' b)` and cancel `add b b'`.
  apply A.add_left_cancel (x := A.add b b')
  have lhs : A.add (A.add b b') (A.sub a b') = A.add a b := by
    simp only [sub]
    calc
      A.add (A.add b b') (A.add a (A.neg b'))
          = A.add b (A.add b' (A.add a (A.neg b'))) := by rw [A.add_assoc]
      _ = A.add b (A.add b' (A.add (A.neg b') a)) := by rw [A.add_comm a (A.neg b')]
      _ = A.add b (A.add (A.add b' (A.neg b')) a) := by rw [← A.add_assoc b' (A.neg b') a]
      _ = A.add b (A.add A.zero a) := by rw [A.add_neg]
      _ = A.add b a := by rw [A.zero_add]
      _ = A.add a b := by rw [A.add_comm]
  have rhs : A.add (A.add b b') (A.sub a' b) = A.add a' b' := by
    simp only [sub]
    calc
      A.add (A.add b b') (A.add a' (A.neg b))
          = A.add (A.add b' b) (A.add a' (A.neg b)) := by rw [A.add_comm b b']
      _ = A.add b' (A.add b (A.add a' (A.neg b))) := by rw [A.add_assoc]
      _ = A.add b' (A.add b (A.add (A.neg b) a')) := by rw [A.add_comm a' (A.neg b)]
      _ = A.add b' (A.add (A.add b (A.neg b)) a') := by rw [← A.add_assoc b (A.neg b) a']
      _ = A.add b' (A.add A.zero a') := by rw [A.add_neg]
      _ = A.add b' a' := by rw [A.zero_add]
      _ = A.add a' b' := by rw [A.add_comm]
  rw [lhs, rhs]
  exact hsum

/-- Difference injectivity predicate on a support `E : G → G → Prop`. -/
def DiffInj (E : G → G → Prop) : Prop :=
  ∀ a b a' b', E a b → E a' b' → A.sub a b = A.sub a' b' → a = a' ∧ b = b'

/-- **Fooling-set crossed-exclusion theorem (`N ∘ Nᵀ = I`):**
    If `E` is difference-injective and `(a, b), (a', b')` have the same sum `a + b = a' + b'`,
    then having both crossed pairs `(a, b') ∈ E` and `(a', b) ∈ E` forces `a = a' ∧ b = b'`. -/
theorem diffInj_equal_sum_fooling_set {E : G → G → Prop} (hdi : A.DiffInj E)
    {a b a' b' : G} (hsum : A.add a b = A.add a' b')
    (hc1 : E a b') (hc2 : E a' b) : a = a' ∧ b = b' := by
  have hcd : A.sub a b' = A.sub a' b := A.eq_sum_imp_eq_crossed_diff hsum
  have ⟨ha, hb⟩ := hdi a b' a' b hc1 hc2 hcd
  exact ⟨ha, hb.symm⟩

/-- **Rectangle sum-injectivity theorem:**
    On any complete rectangle `R × T ⊆ E` inside a difference-injective support `E`,
    sum `(a, b) ↦ a + b` is injective. -/
theorem diffInj_rectangle_sum_inj {E : G → G → Prop} {R T : G → Prop}
    (hdi : A.DiffInj E) (hrect : ∀ a b, R a → T b → E a b)
    {a b a' b' : G} (ha : R a) (hb : T b) (ha' : R a') (hb' : T b')
    (hsum : A.add a b = A.add a' b') : a = a' ∧ b = b' :=
  A.diffInj_equal_sum_fooling_set hdi hsum (hrect a b' ha hb') (hrect a' b ha' hb)

end AbelianGroup

/-! ## Exact Rational Cubic Parity-Section Intersections -/

/-- Astra's unsymmetrized Pantano `Q7D_chained` + `8/3` unsheared Q7 intersection. -/
theorem pantano_raw_intersection_rat (J L Xh Yh n : Rat)
    (hx : Xh ≤ n) (hy : Yh ≤ n)
    (h2 : 2 * J - L ≤ (8 : Rat) / 3 * n)
    (hp : 125937880980544 * J ≤
          86460421615996 * Xh + 86457781797836 * L + 56400566757181 * Yh) :
    3 * J - 2 * L ≤ (488563632578891 : Rat) / 140933047845384 * n := by
  have hk : (0 : Rat) ≤ 7497583432420 := by decide
  have hcomb :
      46977682615128 * (3 * J - 2 * L) ≤
        (7497583432420 * ((8 : Rat) / 3) + 86460421615996 + 56400566757181) * n := by
    grind
  grind

/-- Mythos's Du (Dec 19) asymmetric all-groups inequality + sheared Iqbal facet intersection:
    `11 * (67J - 46L ≤ 76n) + 2 * (227J ≤ 156 Xh + 144 L + 114 Yh)` gives `3J - 2L ≤ (1376/397) n`. -/
theorem du_iqbal_intersection_rat (J L Xh Yh n : Rat)
    (hx : Xh ≤ n) (hy : Yh ≤ n)
    (hiq : 67 * J - 46 * L ≤ 76 * n)
    (hdu : 227 * J ≤ 156 * Xh + 144 * L + 114 * Yh) :
    3 * J - 2 * L ≤ (1376 : Rat) / 397 * n := by
  grind

/-- G. Du (Dec 19) asymmetric all-groups inequality + unsymmetrized Pantano raw weights:
    `11 * (D J - b L ≤ (a + c) n) + 3748791716210 * (227 J - 144 L ≤ 270 n)`
    gives `3J - 2L ≤ (2583644635481647 / 745430803455218) * n`. -/
theorem du_pantano_raw_intersection_rat (J L Xh Yh n : Rat)
    (hx : Xh ≤ n) (hy : Yh ≤ n)
    (hp : 125937880980544 * J ≤
          86460421615996 * Xh + 86457781797836 * L + 56400566757181 * Yh)
    (hdu : 227 * J ≤ 156 * Xh + 144 * L + 114 * Yh) :
    3 * J - 2 * L ≤ (2583644635481647 : Rat) / 745430803455218 * n := by
  have hcomb :
      745430803455218 * (3 * J - 2 * L) ≤ 2583644635481647 * n := by
    grind
  grind

/-- Strict ordering of cubic exponents and exact rational gains over `52/15`,
    together with the exact fractional-moment matching identity at `q = D / (D - b)`
    for the Pantano upper bound `B_q = (a + c) / (D - b)`. -/
theorem cubic_exponent_hierarchy :
    let D : Rat := 125937880980544
    let a : Rat := 86460421615996
    let b : Rat := 86457781797836
    let c : Rat := 56400566757181
    let thetaP : Rat := (a + b + c) / D
    let qMom : Rat := D / (D - b)
    let boundQ : Rat := (a + c) / (D - b)
    -- Fractional-moment GHZ match for the upper bound B_q: 1 + (B_q - 1) / qMom = thetaP
    1 + (boundQ - 1) / qMom = thetaP ∧
    -- Strict chain: 3*thetaP - 2 < Du+Pantano_raw < 1376/397 < Pantano_raw < Pantano_sym < 52/15
    3 * thetaP - 2 < (2583644635481647 : Rat) / 745430803455218 ∧
    (2583644635481647 : Rat) / 745430803455218 < (1376 : Rat) / 397 ∧
    (1376 : Rat) / 397 < (488563632578891 : Rat) / 140933047845384 ∧
    (488563632578891 : Rat) / 140933047845384 < (488591350669571 : Rat) / 140940967299864 ∧
    (488591350669571 : Rat) / 140940967299864 < (52 : Rat) / 15 ∧
    -- Exact gains over 52/15 and exact threshold eta > (23/2)*(52/15 - (3*thetaP - 2))
    (52 : Rat) / 15 - (1376 : Rat) / 397 = (4 : Rat) / 5955 ∧
    (52 : Rat) / 15 - (488563632578891 : Rat) / 140933047845384 =
      (21333092201 : Rat) / 704665239226920 ∧
    (23 : Rat) / 2 * ((52 : Rat) / 15 - (3 * thetaP - 2)) =
      (173916402307529 : Rat) / 3778136429416320 := by
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

end ConditionalCopyRankObstructions
