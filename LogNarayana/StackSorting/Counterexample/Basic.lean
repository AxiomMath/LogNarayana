/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import LogNarayana.StackSorting.Counterexample.Laguerre
public import LogNarayana.StackSorting.Counterexample.PiStar
public import LogNarayana.StackSorting.Matchings.Basic

/-!
# A counterexample to real-rootedness of fiber descent polynomials

The fiber descent polynomial `D_{π⋆}` and the matching polynomial `Γ_{π⋆}` of the permutation
`π⋆ ∈ S_281` have nonreal zeros (Proposition 9.1 of the paper and the remark after Conjecture 9.3),
while the coefficients of `Γ_{π⋆}` are log-concave.
-/

open Polynomial

namespace List

/-- **Proposition 9.1.** The fiber descent polynomial `D_{π⋆}(x)` has a nonreal zero. -/
public theorem exists_im_ne_zero_aeval_fiberDescentPolynomial_piStar_eq_zero :
    ∃ z : ℂ, z.im ≠ 0 ∧ aeval z (piStar.fiberDescentPolynomial ℝ) = 0 := by
  sorry

/-- Companion to Proposition 9.1 (the paper's "nonzero polynomial `D_π`"): `D_{π⋆} ≠ 0`, so the
nonreal zero above is not the trivial zero of the zero polynomial. -/
public theorem fiberDescentPolynomial_piStar_ne_zero :
    piStar.fiberDescentPolynomial ℝ ≠ 0 := by
  sorry

/-- Optional companion: `D_{π⋆}` is not real-rooted in the repository's sense (`Splits`, the
conclusion of Corollary 6.7). -/
public theorem not_splits_fiberDescentPolynomial_piStar :
    ¬ (piStar.fiberDescentPolynomial ℝ).Splits := by
  sorry

/-- The matching polynomial `Γ_{π⋆}(z)` has a nonreal zero. -/
public theorem exists_im_ne_zero_aeval_fiberMatchingPolynomial_piStar_eq_zero :
    ∃ z : ℂ, z.im ≠ 0 ∧ aeval z (piStar.fiberMatchingPolynomial ℝ) = 0 := by
  sorry

/-- Companion: `Γ_{π⋆} ≠ 0`. -/
public theorem fiberMatchingPolynomial_piStar_ne_zero :
    piStar.fiberMatchingPolynomial ℝ ≠ 0 := by
  sorry

/-- The coefficients of `Γ_{π⋆}(z)` satisfy the log-concavity inequalities. -/
public theorem isLogConcave_fiberMatchingPolynomial_piStar :
    (piStar.fiberMatchingPolynomial ℝ).IsLogConcave := by
  sorry

end List
