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

/-! ### Explicit polynomials from natural-number coefficient lists -/

section CoeffList

/-- The coefficient list, constant term first, of `l[i] ↦ (k + i) l[i]`: with `k = 1` applied to
the tail of `l`, the coefficient list of the derivative of `ofList l`. -/
private def derivCoeffs {R : Type*} [Semiring R] (k : ℕ) : List R → List R
  | [] => []
  | c :: l => (k : R) * c :: derivCoeffs (k + 1) l

private lemma getD_derivCoeffs {R : Type*} [Semiring R] (k : ℕ) (l : List R) (n : ℕ) :
    (derivCoeffs k l).getD n 0 = ((k + n : ℕ) : R) * l.getD n 0 := by
  induction l generalizing k n with
  | nil => simp [derivCoeffs]
  | cons c l ih =>
    cases n with
    | zero => simp [derivCoeffs]
    | succ n =>
      rw [derivCoeffs, List.getD_cons_succ, List.getD_cons_succ, ih, Nat.add_right_comm k 1 n,
        Nat.add_assoc]

private lemma derivative_ofList {R : Type*} [Semiring R] (l : List R) :
    derivative (ofList l) = ofList (derivCoeffs 1 l.tail) := by
  ext n
  rw [coeff_derivative, coeff_ofList, coeff_ofList, getD_derivCoeffs]
  cases l with
  | nil => simp
  | cons c l =>
    simp only [List.getD_cons_succ, List.tail_cons]
    push_cast
    rw [add_comm (1 : R)]
    exact_mod_cast (Nat.cast_comm (n + 1) (l.getD n 0)).symm

/-- The homogenized value `∑ i, l[i] a^i b^(|l| - 1 - i)` of the coefficient list `l` at `a / b`,
computed by Horner's rule. -/
private def homEval (a b : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: l => c * b ^ l.length + a * homEval a b l

private lemma pow_length_mul_eval_ofList {K : Type*} [Field K] (a b : ℤ) (hb : (b : K) ≠ 0)
    (l : List ℤ) :
    (b : K) ^ l.length * (ofList (l.map (Int.cast : ℤ → K))).eval ((a : K) / b) =
      b * homEval a b l := by
  induction l with
  | nil => simp [homEval]
  | cons c l ih =>
    simp only [List.map_cons, ofList_cons, eval_add, eval_C, eval_mul, eval_X, List.length_cons,
      homEval]
    push_cast
    rw [pow_succ, mul_add, show (b : K) ^ l.length * b * (a / b * _) =
      a * (b ^ l.length * (ofList (l.map (Int.cast : ℤ → K))).eval ((a : K) / b)) by field_simp,
      ih]
    ring

private lemma coeff_ofList_map_natCast {R : Type*} [Semiring R] (l : List ℕ) (n : ℕ) :
    (ofList (l.map (Nat.cast : ℕ → R))).coeff n = (l.getD n 0 : R) := by
  rw [coeff_ofList, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[n]? <;> simp

private lemma aeval_ofList_map_natCast (l : List ℕ) (z : ℂ) :
    aeval z (ofList (l.map (Nat.cast : ℕ → ℝ))) = (ofList (l.map (Nat.cast : ℕ → ℂ))).eval z := by
  rw [aeval_def, eval₂_eq_eval_map, map_ofList, List.map_map]
  congr 3

private lemma ofList_map_natCast_eq_map (l : List ℕ) :
    ofList (l.map (Nat.cast : ℕ → ℝ)) =
      (ofList (l.map (Nat.cast : ℕ → ℤ))).map (Int.castRingHom ℝ) := by
  rw [map_ofList, List.map_map]
  congr 2

end CoeffList

/-! ### The matching polynomial `Γ_{π⋆}` -/

/-- The coefficient list of `Γ_{π⋆}` over `ℤ`. -/
private def gammaInt : List ℤ := gammaPiStar.map (Nat.cast : ℕ → ℤ)

/-- The coefficient list of `Γ_{π⋆}'` over `ℤ`. -/
private def gammaInt' : List ℤ := derivCoeffs 1 gammaInt.tail

/-- The coefficient list of `Γ_{π⋆}''` over `ℤ`. -/
private def gammaInt'' : List ℤ := derivCoeffs 1 gammaInt'.tail

/-- The exact integer form of the failure of Laguerre's inequality for `Γ_{π⋆}` at `-97/2`. -/
private lemma gammaInt_laguerre_certificate :
    gammaInt.length = 141 ∧ gammaInt'.length = 140 ∧ gammaInt''.length = 139 ∧
      homEval (-97) 2 gammaInt' ^ 2 < homEval (-97) 2 gammaInt * homEval (-97) 2 gammaInt'' := by
  decide +kernel

private lemma sq_lt_mul_of_mul_eq {P P₁ P₂ E₀ E₁ E₂ t : ℝ} (ht : 0 < t)
    (h₀ : t * 4 * P = 2 * E₀) (h₁ : t * 2 * P₁ = 2 * E₁) (h₂ : t * P₂ = 2 * E₂)
    (hE : E₁ ^ 2 < E₀ * E₂) : P₁ ^ 2 < P * P₂ := by
  have e₁ : (t ^ 2 * 4) * (P * P₂) = (2 * E₀) * (2 * E₂) := by
    rw [← h₀, ← h₂]; ring
  have e₂ : (t ^ 2 * 4) * P₁ ^ 2 = (2 * E₁) ^ 2 := by
    rw [← h₁]; ring
  have key : (t ^ 2 * 4) * P₁ ^ 2 < (t ^ 2 * 4) * (P * P₂) := by
    rw [e₁, e₂]; linarith
  exact lt_of_mul_lt_mul_left key (by positivity)

/-- Laguerre's inequality fails for `Γ_{π⋆}` at `x = -97/2`. -/
private lemma sq_eval_derivative_lt_fiberMatchingPolynomial_piStar :
    ((derivative (piStar.fiberMatchingPolynomial ℝ)).eval (-97 / 2)) ^ 2 <
      (piStar.fiberMatchingPolynomial ℝ).eval (-97 / 2) *
        (derivative (derivative (piStar.fiberMatchingPolynomial ℝ))).eval (-97 / 2) := by
  obtain ⟨l₀, l₁, l₂, hE⟩ := gammaInt_laguerre_certificate
  have hP : piStar.fiberMatchingPolynomial ℝ = (ofList gammaInt).map (Int.castRingHom ℝ) := by
    rw [fiberMatchingPolynomial_piStar, ofList_map_natCast_eq_map]; rfl
  have hP₀ : piStar.fiberMatchingPolynomial ℝ = ofList (gammaInt.map (Int.cast : ℤ → ℝ)) := by
    rw [hP, map_ofList]; rfl
  have hP₁ : derivative (piStar.fiberMatchingPolynomial ℝ) =
      ofList (gammaInt'.map (Int.cast : ℤ → ℝ)) := by
    rw [hP, derivative_map, derivative_ofList, map_ofList]; rfl
  have hP₂ : derivative (derivative (piStar.fiberMatchingPolynomial ℝ)) =
      ofList (gammaInt''.map (Int.cast : ℤ → ℝ)) := by
    rw [hP, derivative_map, derivative_map, derivative_ofList, derivative_ofList, map_ofList]; rfl
  have hx : (-97 / 2 : ℝ) = ((-97 : ℤ) : ℝ) / ((2 : ℤ) : ℝ) := by norm_num
  have hb : ((2 : ℤ) : ℝ) ≠ 0 := by norm_num
  have h₀ := pow_length_mul_eval_ofList (-97) 2 hb gammaInt
  have h₁ := pow_length_mul_eval_ofList (-97) 2 hb gammaInt'
  have h₂ := pow_length_mul_eval_ofList (-97) 2 hb gammaInt''
  rw [l₀, show 141 = 139 + 2 from rfl, pow_add] at h₀
  rw [l₁, show 140 = 139 + 1 from rfl, pow_succ] at h₁
  rw [l₂] at h₂
  rw [hP₂, hP₁, hP₀, hx]
  have hE' : ((homEval (-97) 2 gammaInt' : ℤ) : ℝ) ^ 2 <
      (homEval (-97) 2 gammaInt : ℝ) * (homEval (-97) 2 gammaInt'' : ℝ) := by
    exact_mod_cast hE
  refine sq_lt_mul_of_mul_eq (t := ((2 : ℤ) : ℝ) ^ 139) (by norm_num) ?_ ?_ h₂ hE'
  · convert h₀ using 1
    push_cast
    ring
  · convert h₁ using 1

/-- `Γ_{π⋆}` is not real-rooted. -/
private lemma not_splits_fiberMatchingPolynomial_piStar :
    ¬ (piStar.fiberMatchingPolynomial ℝ).Splits := fun hs =>
  (hs.eval_mul_eval_derivative_derivative_le (-97 / 2)).not_gt
    sq_eval_derivative_lt_fiberMatchingPolynomial_piStar

/-- The coefficients `γ_j` of `Γ_{π⋆}` are log-concave. -/
private lemma getD_gammaPiStar_mul_le (j : ℕ) :
    gammaPiStar.getD j 0 * gammaPiStar.getD (j + 2) 0 ≤ gammaPiStar.getD (j + 1) 0 ^ 2 := by
  rcases lt_or_ge j 139 with hj | hj
  · exact (by decide +kernel : ∀ j < 139,
      gammaPiStar.getD j 0 * gammaPiStar.getD (j + 2) 0 ≤ gammaPiStar.getD (j + 1) 0 ^ 2) j hj
  · rw [List.getD_eq_default (n := j + 2) _ _
      (by rw [show gammaPiStar.length = 141 by decide +kernel]; omega), Nat.mul_zero]
    exact Nat.zero_le _

/-! ### Transfer to the fiber descent polynomial -/

/-- A nonreal `z` is `x / (1 + x)^2` for some nonreal `x ≠ -1`. -/
private lemma exists_im_ne_zero_div_one_add_sq_eq {z : ℂ} (hz : z.im ≠ 0) :
    ∃ x : ℂ, x.im ≠ 0 ∧ 1 + x ≠ 0 ∧ x / (1 + x) ^ 2 = z := by
  have hz0 : z ≠ 0 := fun h => hz (by simp [h])
  obtain ⟨s, hs⟩ := IsAlgClosed.isSquare (discrim z (2 * z - 1) z)
  obtain ⟨x, hx⟩ := exists_quadratic_eq_zero hz0 ⟨s, hs⟩
  have h1 : 1 + x ≠ 0 := by
    intro h
    have : x = -1 := by linear_combination h
    subst this
    exact one_ne_zero (by linear_combination hx : (1 : ℂ) = 0)
  have hq : x / (1 + x) ^ 2 = z := by
    rw [div_eq_iff (pow_ne_zero 2 h1)]
    linear_combination -hx
  refine ⟨x, ?_, h1, hq⟩
  intro hxi
  have hxr : x = (x.re : ℂ) := Complex.ext (by simp) (by simp [hxi])
  apply hz
  rw [← hq, hxr]
  norm_cast

/-- **Proposition 9.1.** The fiber descent polynomial `D_{π⋆}(x)` has a nonreal zero. -/
public theorem exists_im_ne_zero_aeval_fiberDescentPolynomial_piStar_eq_zero :
    ∃ z : ℂ, z.im ≠ 0 ∧ aeval z (piStar.fiberDescentPolynomial ℝ) = 0 := by
  obtain ⟨w, hw, hw0⟩ :=
    exists_im_ne_zero_aeval_eq_zero_of_not_splits not_splits_fiberMatchingPolynomial_piStar
  obtain ⟨x, hx, h1, hq⟩ := exists_im_ne_zero_div_one_add_sq_eq hw
  refine ⟨x, hx, ?_⟩
  rw [fiberMatchingPolynomial_piStar, aeval_ofList_map_natCast,
    ← fiberMatchingPolynomial_piStar] at hw0
  rw [fiberDescentPolynomial_piStar, aeval_ofList_map_natCast, ← fiberDescentPolynomial_piStar,
    eval_fiberDescentPolynomial_eq_pow_mul_eval_fiberMatchingPolynomial (by norm_num)
      piStar_mem_permWords h1, hq, hw0, mul_zero]

/-- Companion to Proposition 9.1 (the paper's "nonzero polynomial `D_π`"): `D_{π⋆} ≠ 0`, so the
nonreal zero above is not the trivial zero of the zero polynomial. -/
public theorem fiberDescentPolynomial_piStar_ne_zero :
    piStar.fiberDescentPolynomial ℝ ≠ 0 := by
  intro h
  have h11 := congrArg (fun p => p.coeff 11) h
  rw [fiberDescentPolynomial_piStar] at h11
  simp only [coeff_ofList_map_natCast, coeff_zero, Nat.cast_eq_zero] at h11
  exact (by decide +kernel : descentPiStar.getD 11 0 ≠ 0) h11

/-- Optional companion: `D_{π⋆}` is not real-rooted in the repository's sense (`Splits`, the
conclusion of Corollary 6.7). -/
public theorem not_splits_fiberDescentPolynomial_piStar :
    ¬ (piStar.fiberDescentPolynomial ℝ).Splits := fun hs => by
  obtain ⟨z, hz, hz0⟩ := exists_im_ne_zero_aeval_fiberDescentPolynomial_piStar_eq_zero
  exact hz (hs.im_eq_zero_of_aeval_eq_zero fiberDescentPolynomial_piStar_ne_zero hz0)

/-- The matching polynomial `Γ_{π⋆}(z)` has a nonreal zero. -/
public theorem exists_im_ne_zero_aeval_fiberMatchingPolynomial_piStar_eq_zero :
    ∃ z : ℂ, z.im ≠ 0 ∧ aeval z (piStar.fiberMatchingPolynomial ℝ) = 0 :=
  exists_im_ne_zero_aeval_eq_zero_of_not_splits not_splits_fiberMatchingPolynomial_piStar

/-- Companion: `Γ_{π⋆} ≠ 0`. -/
public theorem fiberMatchingPolynomial_piStar_ne_zero :
    piStar.fiberMatchingPolynomial ℝ ≠ 0 := by
  intro h
  have h11 := congrArg (fun p => p.coeff 11) h
  rw [fiberMatchingPolynomial_piStar] at h11
  simp only [coeff_ofList_map_natCast, coeff_zero, Nat.cast_eq_zero] at h11
  exact (by decide +kernel : gammaPiStar.getD 11 0 ≠ 0) h11

/-- The coefficients of `Γ_{π⋆}(z)` satisfy the log-concavity inequalities. -/
public theorem isLogConcave_fiberMatchingPolynomial_piStar :
    (piStar.fiberMatchingPolynomial ℝ).IsLogConcave := by
  rw [fiberMatchingPolynomial_piStar]
  refine ⟨fun j => by rw [coeff_ofList_map_natCast]; positivity, fun j => ?_⟩
  simp only [coeff_ofList_map_natCast]
  exact_mod_cast getD_gammaPiStar_mul_le j

end List
