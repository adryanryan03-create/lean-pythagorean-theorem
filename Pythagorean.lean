import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.InnerProductSpace.Defs

open scoped InnerProductSpace

/-!
# The Pythagorean Theorem in Lean 4

This file proves the Pythagorean theorem in two forms:

* `pythagorean_vector`: a vector form, valid in any real inner product space.
  If two vectors are perpendicular, the squared length of their difference is
  the sum of their squared lengths.
* `pythagorean`: the familiar triangle form in the Euclidean plane
  (`EuclideanSpace ℝ (Fin 2)`). If the angle at `a` is a right angle, then
  the square of the hypotenuse `dist b c` equals the sum of the squares of
  the two legs `dist a b` and `dist a c`.

The proof is a genuine calculation, not a one line alias of a library
theorem: we expand the inner product of a difference with itself, use
perpendicularity to kill the cross terms, and collect the squared lengths.
No `sorry` is used anywhere, and `#print axioms` at the end of this file
shows that only the three standard axioms are involved.
-/

/-- Vector form of the Pythagorean theorem.

If `u` and `v` are perpendicular vectors in a real inner product space,
then the squared length of `u - v` is the sum of the squared lengths of
`u` and `v`. The picture: `u`, `v` and `u - v` form a right triangle, with
`u - v` as the hypotenuse. -/
theorem pythagorean_vector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (h : ⟪u, v⟫_ℝ = 0) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  -- The inner product is symmetric, so perpendicularity works both ways.
  have hsymm : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact h
  calc ‖u - v‖ ^ 2
      -- The squared norm of a vector is its inner product with itself.
      = ⟪u - v, u - v⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
    -- Expand the inner product in its first argument.
    _ = ⟪u, u - v⟫_ℝ - ⟪v, u - v⟫_ℝ := by rw [inner_sub_left]
    -- Expand the inner product in its second argument.
    _ = (⟪u, u⟫_ℝ - ⟪u, v⟫_ℝ) - (⟪v, u⟫_ℝ - ⟪v, v⟫_ℝ) := by
        rw [inner_sub_right, inner_sub_right]
    -- The cross terms are zero by perpendicularity, and each inner
    -- product of a vector with itself is its squared length.
    _ = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
        rw [real_inner_self_eq_norm_sq u, real_inner_self_eq_norm_sq v, h, hsymm]
        ring

/-- The Pythagorean theorem for a right triangle in the Euclidean plane.

The points `a`, `b`, `c` form a triangle with a right angle at `a`, which
is the hypothesis `⟪b - a, c - a⟫_ℝ = 0`: the two legs, seen as vectors
from `a`, are perpendicular. The conclusion is the familiar equation
`(hypotenuse)^2 = (leg 1)^2 + (leg 2)^2`, written with distances. -/
theorem pythagorean {a b c : EuclideanSpace ℝ (Fin 2)}
    (h : ⟪b - a, c - a⟫_ℝ = 0) :
    dist b c ^ 2 = dist a b ^ 2 + dist a c ^ 2 := by
  -- Distances are norms of differences.
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev a b, norm_sub_rev a c]
  -- The hypotenuse vector `b - c` is the difference of the two leg vectors.
  have hsub : b - c = (b - a) - (c - a) := by abel
  rw [hsub]
  exact pythagorean_vector h

/-- The classic 3-4-5 triangle: the points (3, 0) and (0, 4) are 5 apart,
exactly as the Pythagorean theorem predicts, since 3^2 + 4^2 = 25 = 5^2. -/
example : dist (!₂[3, 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, 4] = 5 := by
  have hsum : (∑ i : Fin 2,
      dist ((!₂[3, 0] : EuclideanSpace ℝ (Fin 2)).ofLp i)
        ((!₂[0, 4] : EuclideanSpace ℝ (Fin 2)).ofLp i) ^ 2)
      = 25 := by
    rw [Fin.sum_univ_two]
    norm_num [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
  rw [EuclideanSpace.dist_eq, hsum, show (25 : ℝ) = 5 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

-- Axiom check: the proof uses only the three standard axioms of Lean's
-- classical mathematics, and in particular no `sorryAx`.
#print axioms pythagorean
