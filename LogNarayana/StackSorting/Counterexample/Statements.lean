/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import LogNarayana.Definitions

/-!
# A counterexample to real-rootedness of fiber descent polynomials (statement proposal)

PROPOSAL ONLY: the statements of §9.1-§9.3 of the paper (v2) about the permutation
`π⋆ ∈ S_281`, each left as `sorry` for the user's sign-off. Not imported by the umbrella.
-/

open Polynomial

/-- The permutation
`π⋆ = ι_{249,269} ι_{228,248} 270 ι_{207,227} 271 ι_{186,206} 272 ι_{165,185} 273 ι_{144,164}
ι_{274,277} ι_{116,138} ι_{93,115} 139 ι_{70,92} 140 ι_{47,69} 141 ι_{24,46} 142 ι_{1,23} 143
ι_{278,281} ∈ S_281`, where `ι_{a,b} = a (a+1) ⋯ b = List.range' a (b - a + 1)`. -/
@[expose]
public def piStar : List ℕ :=
  List.range' 249 (269 - 249 + 1) ++ List.range' 228 (248 - 228 + 1) ++ [270] ++
    List.range' 207 (227 - 207 + 1) ++ [271] ++ List.range' 186 (206 - 186 + 1) ++ [272] ++
    List.range' 165 (185 - 165 + 1) ++ [273] ++ List.range' 144 (164 - 144 + 1) ++
    List.range' 274 (277 - 274 + 1) ++ List.range' 116 (138 - 116 + 1) ++
    List.range' 93 (115 - 93 + 1) ++ [139] ++ List.range' 70 (92 - 70 + 1) ++ [140] ++
    List.range' 47 (69 - 47 + 1) ++ [141] ++ List.range' 24 (46 - 24 + 1) ++ [142] ++
    List.range' 1 (23 - 1 + 1) ++ [143] ++ List.range' 278 (281 - 278 + 1)

namespace List

/-! ### Item 1: `π⋆ ∈ S_281` and `des(π⋆) = 11` -/

/-- `π⋆` is a permutation of `[281]`. -/
public theorem piStar_mem_permWords : piStar ∈ permWords 281 := by
  sorry

/-- `π⋆` has `11` descents. -/
public theorem numDescents_piStar : piStar.numDescents = 11 := by
  sorry

/-! ### Item 2: Proposition 9.1 -/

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

/-! ### Item 3: the remark after Conjecture 9.3 -/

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

/-! ### Item 5(a): degree and number of real zeros of `D_{π⋆}` -/

/-- `D_{π⋆}(x)` has degree `269`. -/
public theorem natDegree_fiberDescentPolynomial_piStar :
    (piStar.fiberDescentPolynomial ℝ).natDegree = 269 := by
  sorry

/-- `D_{π⋆}(x)` has exactly `265` real zeros, counted with multiplicity. -/
public theorem card_roots_fiberDescentPolynomial_piStar :
    (piStar.fiberDescentPolynomial ℝ).roots.card = 265 := by
  sorry

/-! ### Item 5(b): §9.2, the fiber matroid of `π⋆` is not real-stable -/

open MvPolynomial in
/-- **§9.2.** No matroid on `{x, y} × [281]` whose basis generating polynomial is the fiber top
polynomial `𝒟_{π⋆}` (such as the laminar fiber matroid of Theorem 1.2) has a real-stable basis
generating polynomial. -/
public theorem not_isRealStable_basisGeneratingPolynomial_of_rename_eq_fiberTopPolynomial_piStar
    (M : Matroid ↥(Finset.univ ×ˢ Finset.Icc 1 281 : Finset (Bool × ℕ)))
    (hM : rename Subtype.val (M.basisGeneratingPolynomial ℝ) = fiberTopPolynomial ℝ piStar) :
    ¬ (M.basisGeneratingPolynomial ℝ).IsRealStable := by
  sorry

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
  sorry

/-- **§9.2**, for the fiber top polynomial itself: `𝒟_{π⋆}` is not real-stable. -/
public theorem not_isRealStable_fiberTopPolynomial_piStar :
    ¬ (fiberTopPolynomial ℝ piStar).IsRealStable := by
  sorry

end List

/-! ### Item 4: §9.3, an integral binary nestohedron with a non-real-rooted Narayana sum -/

/-- **§9.3.** There is an integral binary nestohedron `P ⊆ ℝ_{>0}^{12}` whose Narayana sum
`∑_{q ∈ P ∩ ℤ^12} ∏_i N_{q_i}(x)` has a nonreal zero. -/
public theorem
    exists_isIntegralBinaryNestohedron_im_ne_zero_aeval_finsum_latticePoints_prod_narayanaPolynomial_eq_zero :
    ∃ P : Set (Fin 12 → ℝ), IsIntegralBinaryNestohedron ℝ P ∧ (∀ q ∈ P, ∀ i, 0 < q i) ∧
      ∃ z : ℂ, z.im ≠ 0 ∧
        aeval z (∑ᶠ q ∈ P.latticePoints, ∏ i, narayanaPolynomial ⌊q i⌋₊) = 0 := by
  sorry
