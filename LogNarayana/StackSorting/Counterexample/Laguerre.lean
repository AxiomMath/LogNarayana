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
  revert x
  induction hp using Submonoid.closure_induction with
  | mem f hf =>
    rcases hf with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> intro x <;> simp
  | one => intro x; simp
  | mul f g _ _ hf hg =>
    intro x
    have h1 := mul_nonneg (sq_nonneg (g.eval x)) (sub_nonneg.2 (hf x))
    have h2 := mul_nonneg (sq_nonneg (f.eval x)) (sub_nonneg.2 (hg x))
    simp only [derivative_mul, derivative_add, eval_add, eval_mul]
    nlinarith [h1, h2]

/-- A real polynomial that does not split over `ℝ` has a nonreal complex zero. -/
public theorem exists_im_ne_zero_aeval_eq_zero_of_not_splits {p : ℝ[X]} (hp : ¬ p.Splits) :
    ∃ z : ℂ, z.im ≠ 0 ∧ aeval z p = 0 := by
  by_contra! h
  apply hp
  set q := p.map (algebraMap ℝ ℂ)
  have hinj : Function.Injective (algebraMap ℝ ℂ) := (algebraMap ℝ ℂ).injective
  have hcard : q.roots.card = p.natDegree := by
    rw [← natDegree_map (algebraMap ℝ ℂ), ← splits_iff_card_roots]
    exact IsAlgClosed.splits q
  have hle : q.roots ≤ p.roots.map (algebraMap ℝ ℂ) := by
    rw [Multiset.le_iff_count]
    intro z
    by_cases hz : z.im = 0
    · have hz' : z = algebraMap ℝ ℂ z.re := by
        apply Complex.ext <;> simp [hz]
      rw [hz', Multiset.count_map_eq_count' _ _ hinj, count_roots, count_roots,
        ← eq_rootMultiplicity_map hinj]
    · have hz' : ¬ q.IsRoot z := fun hr => h z hz (by rwa [aeval_def, eval₂_eq_eval_map])
      rw [count_roots, rootMultiplicity_eq_zero hz']
      exact Nat.zero_le _
  have hcard' := Multiset.card_le_card hle
  rw [Multiset.card_map, hcard] at hcard'
  rw [splits_iff_card_roots]
  exact le_antisymm (card_roots' p) hcard'

/-- Every complex zero of a nonzero real polynomial that splits over `ℝ` is real. -/
public theorem Splits.im_eq_zero_of_aeval_eq_zero {p : ℝ[X]} (hp : p.Splits) (hp0 : p ≠ 0)
    {z : ℂ} (hz : aeval z p = 0) : z.im = 0 := by
  rw [aeval_def, eval₂_eq_eval_map] at hz
  obtain ⟨x, rfl⟩ := hp.mem_range_of_isRoot hp0 (i := algebraMap ℝ ℂ) hz
  simp

end Polynomial
