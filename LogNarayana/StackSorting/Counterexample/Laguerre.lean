/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import Mathlib

/-!
# Laguerre's inequality and nonreal zeros

If a real polynomial `p` splits over `ℝ`, then `p'(x)^2 - p(x) p''(x) ≥ 0` for every real `x`
(Laguerre's inequality). A real polynomial that does not split over `ℝ` has a nonreal complex zero.
-/

open Polynomial

namespace Polynomial

/-- **Laguerre's inequality.** If `p ∈ ℝ[X]` splits, then `p(x) p''(x) ≤ p'(x)^2` for every real
`x`. -/
public theorem Splits.eval_mul_eval_derivative_derivative_le {p : ℝ[X]} (hp : p.Splits) (x : ℝ) :
    p.eval x * (derivative (derivative p)).eval x ≤ ((derivative p).eval x) ^ 2 := by
  sorry

/-- A real polynomial that does not split over `ℝ` has a nonreal complex zero. -/
public theorem exists_im_ne_zero_aeval_eq_zero_of_not_splits {p : ℝ[X]} (hp : ¬ p.Splits) :
    ∃ z : ℂ, z.im ≠ 0 ∧ aeval z p = 0 := by
  sorry

/-- Every complex zero of a nonzero real polynomial that splits over `ℝ` is real. -/
public theorem Splits.im_eq_zero_of_aeval_eq_zero {p : ℝ[X]} (hp : p.Splits) (hp0 : p ≠ 0)
    {z : ℂ} (hz : aeval z p = 0) : z.im = 0 := by
  sorry

end Polynomial
