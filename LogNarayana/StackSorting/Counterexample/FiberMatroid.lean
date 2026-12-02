/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import LogNarayana.StackSorting.Counterexample.Basic
public import LogNarayana.StackSorting.FiberMatroid.Basic
public import LogNarayana.StackSorting.FiberPolynomials.Basic

/-!
# The fiber matroid of `π⋆` is not real-stable

Every matroid on `{x, y} × [281]` whose basis generating polynomial is the fiber top polynomial
`𝒟_{π⋆}` has a basis generating polynomial that is not real-stable: substituting `x_a = w u` and
`y_b = u` turns `𝒟_{π⋆}` into `u^{280} D_{π⋆}(w)`, which vanishes at a nonreal zero `w` of
`D_{π⋆}`, and `u` can be chosen with `u` and `w u` in the upper half-plane. Together with
Theorem 1.2, the laminar fiber matroid of `π⋆` has a Lorentzian, non-real-stable basis generating
polynomial (§9.2 of the paper).
-/

open MvPolynomial

namespace List

/-- Every member of the stack-sorting fiber of `π` has length `π.length` and at most
`π.length - 1` descents. -/
private lemma numDescents_le_of_mem_stackFiber {π σ : List ℕ} (hσ : σ ∈ stackFiber π) :
    σ.numDescents ≤ π.length - 1 := by
  have hp : σ.Perm (idPermWord π.length) := by
    simpa [stackFiber] using (Finset.mem_filter.1 hσ).1
  have hlen : σ.length = π.length := by simp [hp.length_eq, idPermWord]
  rw [← hlen]
  unfold numDescents descentSet
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Substituting `x_a = w u` and `y_b = u` in the fiber top polynomial `𝒟_π` gives
`u^{n-1} D_π(w)`, where `n = π.length`. -/
private lemma aeval_fiberTopPolynomial_mul (π : List ℕ) (w u : ℂ) :
    aeval (fun j : Bool × ℕ => if j.1 then w * u else u) (fiberTopPolynomial ℝ π) =
      u ^ (π.length - 1) * Polynomial.aeval w (fiberDescentPolynomial ℝ π) := by
  have h := congrArg (aeval ![w * u, u]) (rename_fiberTopPolynomial ℝ π)
  rw [aeval_rename] at h
  rw [show (fun j : Bool × ℕ => if j.1 then w * u else u) =
      ![w * u, u] ∘ fun p : Bool × ℕ ↦ if p.1 then (0 : Fin 2) else 1 by
    funext j; rcases j with ⟨_ | _, _⟩ <;> simp, h]
  simp only [fiberHomogPolynomial, fiberDescentPolynomial, map_sum, map_mul, map_pow, aeval_X,
    Polynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hle := numDescents_le_of_mem_stackFiber hσ
  rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hle, mul_comm]

/-- `D_{π⋆}` has a zero in the open upper half-plane. -/
private lemma exists_im_pos_aeval_fiberDescentPolynomial_piStar_eq_zero :
    ∃ z : ℂ, 0 < z.im ∧ Polynomial.aeval z (piStar.fiberDescentPolynomial ℝ) = 0 := by
  obtain ⟨z, hz, h⟩ := exists_im_ne_zero_aeval_fiberDescentPolynomial_piStar_eq_zero
  rcases hz.lt_or_gt with hlt | hgt
  · refine ⟨Complex.conjAe z, by simpa using hlt, ?_⟩
    rw [Polynomial.aeval_algHom_apply, h, map_zero]
  · exact ⟨z, hgt, h⟩

/-- `𝒟_{π⋆}` vanishes at a point with every coordinate in the open upper half-plane. -/
private lemma exists_aeval_fiberTopPolynomial_piStar_eq_zero :
    ∃ ζ : Bool × ℕ → ℂ, (∀ i, 0 < (ζ i).im) ∧ aeval ζ (fiberTopPolynomial ℝ piStar) = 0 := by
  obtain ⟨w, hw, h⟩ := exists_im_pos_aeval_fiberDescentPolynomial_piStar_eq_zero
  set c : ℝ := |w.re| / w.im + 1 with hc
  have hcw : c * w.im = |w.re| + w.im := by rw [hc]; field_simp
  set u : ℂ := ⟨c, 1⟩
  have hu : 0 < u.im := by simp [u]
  have hwu : 0 < (w * u).im := by
    simp only [Complex.mul_im, u]
    nlinarith [neg_abs_le w.re]
  refine ⟨fun j => if j.1 then w * u else u, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs
    exacts [hwu, hu]
  · rw [aeval_fiberTopPolynomial_mul, h, mul_zero]

open MvPolynomial in
/-- **§9.2.** No matroid on `{x, y} × [281]` whose basis generating polynomial is the fiber top
polynomial `𝒟_{π⋆}` (such as the laminar fiber matroid of Theorem 1.2) has a real-stable basis
generating polynomial. -/
public theorem not_isRealStable_basisGeneratingPolynomial_of_rename_eq_fiberTopPolynomial_piStar
    (M : Matroid ↥(Finset.univ ×ˢ Finset.Icc 1 281 : Finset (Bool × ℕ)))
    (hM : rename Subtype.val (M.basisGeneratingPolynomial ℝ) = fiberTopPolynomial ℝ piStar) :
    ¬ (M.basisGeneratingPolynomial ℝ).IsRealStable := by
  intro hs
  obtain ⟨ζ, hζ, h⟩ := exists_aeval_fiberTopPolynomial_piStar_eq_zero
  refine hs (ζ ∘ Subtype.val) (fun i => hζ i) ?_
  rw [← aeval_rename, hM, h]

open MvPolynomial in
/-- **§9.2**, in the paper's words: the fiber matroid of `π⋆` (a laminar matroid on
`{x, y} × [281]` whose basis generating polynomial is `𝒟_{π⋆}`) has a basis generating polynomial
that is Lorentzian but not real-stable, given the Brändén–Huh theorem on M-convex sets (the
hypothesis Theorem 1.2's Lorentzian half takes). -/
public theorem exists_isLaminar_isLorentzian_not_isRealStable_basisGeneratingPolynomial_piStar
    (hBH : NormalizedSupportPolyLorentzianOfMConvex
      ↥(Finset.univ ×ˢ Finset.Icc 1 281 : Finset (Bool × ℕ))) :
    ∃ M : Matroid ↥(Finset.univ ×ˢ Finset.Icc 1 281 : Finset (Bool × ℕ)),
      M.E = Set.univ ∧ M.IsLaminar ∧
      rename Subtype.val (M.basisGeneratingPolynomial ℝ) = fiberTopPolynomial ℝ piStar ∧
      (M.basisGeneratingPolynomial ℝ).IsLorentzian ∧
      ¬ (M.basisGeneratingPolynomial ℝ).IsRealStable := by
  have hfib : (stackFiber piStar).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact fiberDescentPolynomial_piStar_ne_zero (by simp [fiberDescentPolynomial, h])
  obtain ⟨M, hE, hlam, -, hM⟩ :=
    exists_isLaminar_basisGeneratingPolynomial_eq_fiberTopPolynomial (by norm_num)
      piStar_mem_permWords hfib
  obtain ⟨p, hp, hpL⟩ := isLorentzian_fiberTopPolynomial (by norm_num) piStar_mem_permWords hBH
  have hpM : p = M.basisGeneratingPolynomial ℝ :=
    rename_injective _ Subtype.val_injective (hp.trans hM.symm)
  rw [hpM] at hpL
  exact ⟨M, hE, hlam, hM, hpL,
    not_isRealStable_basisGeneratingPolynomial_of_rename_eq_fiberTopPolynomial_piStar M hM⟩

end List
