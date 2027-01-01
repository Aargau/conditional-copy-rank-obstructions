/-!
# Characteristic-2 Quadratic-Carry Exponent-4 Abelian Group Law
(Zero-Import Lean 4 v4.37.1 over `Init`)

Formalizes the universal algebraic structure behind the exact conditional-copy scalar
cancellation `H(A + B) = 15m`: over any characteristic-2 commutative algebra (abstracted
via `F2Vec` / `F2Scalar` operations with XOR addition and symmetric bilinear dot product),
the quadratic-carry law `(a, c) ⊞ (u, w) = (a + u, c + w + a · u)` is an abelian group of
exponent dividing 4 whose affine block variables `A = (a, c)` and `B = (u, a · u + c)`
satisfy exact scalar cancellation `A ⊞ B = (a + u, 0)`, difference `A ⊟ B = (a + u, u · u)`,
and doubling `A ⊞ A = (0, a · a)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ConditionalCopyRankObstructions

/-- Abstract characteristic-2 vector/scalar pairing interface (`V = 𝔽_q^d`, `K = 𝔽_q`, `char = 2`). -/
structure Char2Pairing (V K : Type) where
  vzero : V
  vadd : V → V → V
  kzero : K
  kadd : K → K → K
  dot : V → V → K
  vadd_comm : ∀ x y, vadd x y = vadd y x
  vadd_assoc : ∀ x y z, vadd (vadd x y) z = vadd x (vadd y z)
  vadd_zero : ∀ x, vadd vzero x = x
  vadd_self : ∀ x, vadd x x = vzero
  kadd_comm : ∀ x y, kadd x y = kadd y x
  kadd_assoc : ∀ x y z, kadd (kadd x y) z = kadd x (kadd y z)
  kadd_zero : ∀ x, kadd kzero x = x
  kadd_self : ∀ x, kadd x x = kzero
  dot_symm : ∀ x y, dot x y = dot y x
  dot_zero_left : ∀ y, dot vzero y = kzero
  dot_add_left : ∀ x y z, dot (vadd x y) z = kadd (dot x z) (dot y z)

namespace Char2Pairing

variable {V K : Type} (P : Char2Pairing V K)

theorem vadd_zero_right (x : V) : P.vadd x P.vzero = x := by
  rw [P.vadd_comm, P.vadd_zero]

theorem kadd_zero_right (x : K) : P.kadd x P.kzero = x := by
  rw [P.kadd_comm, P.kadd_zero]

theorem dot_zero_right (x : V) : P.dot x P.vzero = P.kzero := by
  rw [P.dot_symm, P.dot_zero_left]

theorem dot_add_right (x y z : V) : P.dot x (P.vadd y z) = P.kadd (P.dot x y) (P.dot x z) := by
  rw [P.dot_symm, P.dot_add_left, P.dot_symm y x, P.dot_symm z x]

/-- Quadratic-carry group operation `(a, c) ⊞ (u, w) = (a + u, c + w + a · u)`. -/
def qadd (x y : V × K) : V × K :=
  (P.vadd x.1 y.1, P.kadd (P.kadd x.2 y.2) (P.dot x.1 y.1))

/-- Group identity `(0, 0)`. -/
def qzero : V × K := (P.vzero, P.kzero)

/-- Group inverse `-(u, w) = (u, w + u · u)`. -/
def qneg (x : V × K) : V × K :=
  (x.1, P.kadd x.2 (P.dot x.1 x.1))

/-- Group subtraction `x ⊟ y = x ⊞ (-y)`. -/
def qsub (x y : V × K) : V × K :=
  P.qadd x (P.qneg y)

theorem qadd_comm (x y : V × K) : P.qadd x y = P.qadd y x := by
  cases x with | mk a c =>
  cases y with | mk u w =>
  simp only [qadd]
  rw [P.vadd_comm a u, P.kadd_comm c w, P.dot_symm a u]

theorem qadd_zero_left (x : V × K) : P.qadd P.qzero x = x := by
  cases x with | mk u w =>
  simp only [qadd, qzero]
  rw [P.vadd_zero, P.kadd_zero, P.dot_zero_left, P.kadd_zero_right]

theorem qadd_inv_right (x : V × K) : P.qadd x (P.qneg x) = P.qzero := by
  cases x with | mk u w =>
  simp only [qadd, qneg, qzero]
  rw [P.vadd_self, ← P.kadd_assoc w w (P.dot u u), P.kadd_self, P.kadd_zero, P.kadd_self]

theorem qadd_assoc (x y z : V × K) : P.qadd (P.qadd x y) z = P.qadd x (P.qadd y z) := by
  cases x with | mk a c =>
  cases y with | mk u w =>
  cases z with | mk v t =>
  simp only [qadd]
  have h1 : P.vadd (P.vadd a u) v = P.vadd a (P.vadd u v) := P.vadd_assoc a u v
  have h2 :
      P.kadd (P.kadd (P.kadd (P.kadd c w) (P.dot a u)) t) (P.dot (P.vadd a u) v) =
      P.kadd (P.kadd c (P.kadd (P.kadd w t) (P.dot u v))) (P.dot a (P.vadd u v)) := by
    rw [P.dot_add_left, P.dot_add_right]
    -- Rearrange using commutativity and associativity of `kadd`
    calc
      P.kadd (P.kadd (P.kadd (P.kadd c w) (P.dot a u)) t) (P.kadd (P.dot a v) (P.dot u v))
          = P.kadd (P.kadd (P.kadd c w) (P.kadd (P.dot a u) t)) (P.kadd (P.dot a v) (P.dot u v)) := by
              rw [P.kadd_assoc (P.kadd c w) (P.dot a u) t]
      _ = P.kadd (P.kadd (P.kadd c w) (P.kadd t (P.dot a u))) (P.kadd (P.dot u v) (P.dot a v)) := by
              rw [P.kadd_comm (P.dot a u) t, P.kadd_comm (P.dot a v) (P.dot u v)]
      _ = P.kadd (P.kadd c (P.kadd w (P.kadd t (P.dot a u)))) (P.kadd (P.dot u v) (P.dot a v)) := by
              rw [P.kadd_assoc c w]
      _ = P.kadd (P.kadd c (P.kadd (P.kadd w t) (P.dot a u))) (P.kadd (P.dot u v) (P.dot a v)) := by
              rw [← P.kadd_assoc w t (P.dot a u)]
      _ = P.kadd c (P.kadd (P.kadd (P.kadd w t) (P.dot a u)) (P.kadd (P.dot u v) (P.dot a v))) := by
              rw [P.kadd_assoc c]
      _ = P.kadd c (P.kadd (P.kadd w t) (P.kadd (P.dot a u) (P.kadd (P.dot u v) (P.dot a v)))) := by
              rw [P.kadd_assoc (P.kadd w t)]
      _ = P.kadd c (P.kadd (P.kadd w t) (P.kadd (P.dot u v) (P.kadd (P.dot a u) (P.dot a v)))) := by
              rw [← P.kadd_assoc (P.dot a u) (P.dot u v) (P.dot a v),
                  P.kadd_comm (P.dot a u) (P.dot u v),
                  P.kadd_assoc (P.dot u v) (P.dot a u) (P.dot a v)]
      _ = P.kadd c (P.kadd (P.kadd (P.kadd w t) (P.dot u v)) (P.kadd (P.dot a u) (P.dot a v))) := by
              rw [← P.kadd_assoc (P.kadd w t) (P.dot u v)]
      _ = P.kadd (P.kadd c (P.kadd (P.kadd w t) (P.dot u v))) (P.kadd (P.dot a u) (P.dot a v)) := by
              rw [← P.kadd_assoc c]
  exact Prod.ext h1 h2

/-- Doubling formula `2x = x ⊞ x = (0, a · a)`. -/
theorem qdouble (a : V) (c : K) : P.qadd (a, c) (a, c) = (P.vzero, P.dot a a) := by
  simp only [qadd]
  rw [P.vadd_self, P.kadd_self, P.kadd_zero]

/-- Exponent-4 theorem: `4x = (2x) ⊞ (2x) = (0, 0)` for every `x`. -/
theorem qexponent_four (x : V × K) : P.qadd (P.qadd x x) (P.qadd x x) = P.qzero := by
  cases x with | mk a c =>
  rw [P.qdouble, P.qdouble, P.dot_zero_left]
  rfl

/-- Exact scalar cancellation on affine block variables `A = (a, c)` and `B = (u, a · u + c)`:
    `A ⊞ B = (a + u, 0)` and `A ⊟ B = (a + u, u · u)`. -/
theorem affine_block_cancellation (a u : V) (c : K) :
    let A := (a, c)
    let B := (u, P.kadd (P.dot a u) c)
    P.qadd A B = (P.vadd a u, P.kzero) ∧
    P.qsub A B = (P.vadd a u, P.dot u u) := by
  constructor
  · simp only [qadd]
    rw [P.kadd_comm (P.dot a u) c, ← P.kadd_assoc c c (P.dot a u),
        P.kadd_self, P.kadd_zero, P.kadd_self]
  · simp only [qsub, qadd, qneg]
    rw [P.kadd_comm (P.dot a u) c,
        P.kadd_assoc c (P.dot a u) (P.dot u u),
        ← P.kadd_assoc c c (P.kadd (P.dot a u) (P.dot u u)),
        P.kadd_self, P.kadd_zero,
        P.kadd_comm (P.dot a u) (P.dot u u),
        P.kadd_assoc (P.dot u u) (P.dot a u) (P.dot a u),
        P.kadd_self, P.kadd_zero_right]

end Char2Pairing

end ConditionalCopyRankObstructions
