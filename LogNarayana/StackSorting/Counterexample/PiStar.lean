/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import LogNarayana.Definitions
public import LogNarayana.Polynomial.CoeffList.Basic
public import LogNarayana.StackSorting.Counterexample.Data
public import LogNarayana.StackSorting.Counterexample.ForestTerm

/-!
# The permutation `π⋆` and its matching polynomial

The permutation `π⋆ ∈ S_281` of `piStar`, its descents, and the explicit coefficient lists of its
matching polynomial `Γ_{π⋆}` and fiber descent polynomial `D_{π⋆}`.
-/

open Polynomial

namespace List

/-- A Boolean test for adoptability of `(a, b)` with respect to a word `π`, see
`List.isAdoptablePair_iff_adoptableB`. -/
def adoptableB (π : List ℕ) (a b : ℕ) : Bool :=
  decide (1 ≤ a) && decide (a < b) && decide (b < π.length) &&
    (List.range' (a + 1) (b - a)).all (fun i => decide (π.getD (i - 1) 0 ≤ π.getD (b - 1) 0)) &&
    (List.range' a (b - a + 1)).all (fun i => decide (π.getD (i - 1) 0 < π.getD b 0))

theorem isAdoptablePair_iff_adoptableB (π : List ℕ) (a b : ℕ) :
    π.IsAdoptablePair a b ↔ π.adoptableB a b = true := by
  simp only [adoptableB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range'_1]
  constructor
  · rintro ⟨h1, h2, hb, hmax, hlt⟩
    refine ⟨⟨⟨⟨h1, h2⟩, hb⟩, fun i hi => ?_⟩, fun i hi => ?_⟩
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      exact hmax i (by omega) (by omega)
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hb]
      exact hlt i (by omega) (by omega)
  · rintro ⟨⟨⟨⟨h1, h2⟩, hb⟩, hmax⟩, hlt⟩
    refine ⟨h1, h2, hb, fun i hai hib => ?_, fun i hai hib => ?_⟩
    · have := hmax i (by omega)
      rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
    · have := hlt i (by omega)
      rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hb] at this

open Classical in
/-- `ℓ_b = c` as soon as `(c, b)` is adoptable (or `c = b`) and `(c - 1, b)` is not (or
`c = 1`). -/
theorem adoptableLeftBound_eq_of {α : Type*} [Preorder α] {π : List α} {b c : ℕ}
    (hc : 1 ≤ c) (hcb : c ≤ b) (hadopt : c < b → π.IsAdoptablePair c b)
    (hnot : 1 < c → ¬ π.IsAdoptablePair (c - 1) b) : π.adoptableLeftBound b = c := by
  have hfilt := filter_isAdoptablePair_Ico_eq_Ico π b
  have hle : π.adoptableLeftBound b ≤ c := by
    rcases hcb.lt_or_eq with h | rfl
    · have hmem : c ∈ (Finset.Ico 1 b).filter (fun a => π.IsAdoptablePair a b) :=
        Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hc, h⟩, hadopt h⟩
      rw [hfilt] at hmem
      exact (Finset.mem_Ico.1 hmem).1
    · unfold adoptableLeftBound
      exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have hmem : c - 1 ∈ Finset.Ico (π.adoptableLeftBound b) b :=
    Finset.mem_Ico.2 ⟨by omega, by omega⟩
  rw [← hfilt, Finset.mem_filter, Finset.mem_Ico] at hmem
  exact hnot (by omega) hmem.2

end List

namespace MarkedForestTerm

/-- A block `root (𝒮 ⊔ path)`: an unmarked root over a marked leaf followed by a path of `n`
unmarked vertices. -/
def markedBlock (n : ℕ) : MarkedForestTerm :=
  root (concat marked (chain n))

/-- The adoptable forest of `π⋆`, with the descents of `π⋆` as marked leaves. -/
def piStarForest : MarkedForestTerm :=
  root (root (root (concat
    (root (root (root (concat (concat (concat (concat (concat (chain 20) (markedBlock 20))
      (markedBlock 20)) (markedBlock 20)) (markedBlock 20)) (markedBlock 20)))))
    (root (concat (concat (concat (concat (concat (concat marked (chain 22)) (markedBlock 22))
      (markedBlock 22)) (markedBlock 22)) (markedBlock 22)) (markedBlock 22))))))

theorem size_piStarForest : piStarForest.size = 280 := by
  decide +kernel

/-- The Boolean certificate that `low b` of `piStarForest` is the left bound `ℓ_b` of `π⋆`. -/
theorem piStarForest_low_certificate :
    (List.range' 1 280).all (fun b =>
      decide (1 ≤ piStarForest.low b) && decide (piStarForest.low b ≤ b) &&
        (!decide (piStarForest.low b < b) || piStar.adoptableB (piStarForest.low b) b) &&
        (!decide (1 < piStarForest.low b) || !piStar.adoptableB (piStarForest.low b - 1) b)) =
      true := by
  decide +kernel

theorem markedSet_piStarForest : piStarForest.markedSet = piStar.descentSet := by
  decide +kernel

theorem truncList_piStarForest : piStarForest.truncList 1 = [List.gammaPiStar] := by
  decide +kernel

end MarkedForestTerm

namespace List

/-- `π⋆` is a permutation of `[281]`. -/
public theorem piStar_mem_permWords : piStar ∈ permWords 281 :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- `π⋆` has `11` descents. -/
public theorem numDescents_piStar : piStar.numDescents = 11 := by
  decide +kernel

theorem length_piStar : piStar.length = 281 :=
  piStar_mem_permWords.2.1

open MarkedForestTerm

/-- The left bounds `ℓ_b` of `π⋆` are the least vertices of the subtrees of `piStarForest`. -/
theorem adoptableLeftBound_piStar {b : ℕ} (hb₁ : 1 ≤ b) (hb : b ≤ 280) :
    piStar.adoptableLeftBound b = piStarForest.low b := by
  have h := List.all_eq_true.1 piStarForest_low_certificate b
    (List.mem_range'_1.2 ⟨hb₁, by omega⟩)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine adoptableLeftBound_eq_of h1 h2 (fun hlt => ?_) (fun hlt => ?_)
  · rcases h3 with h3 | h3
    · omega
    · exact (isAdoptablePair_iff_adoptableB _ _ _).2 h3
  · rcases h4 with h4 | h4
    · omega
    · rw [isAdoptablePair_iff_adoptableB, h4]
      exact Bool.false_ne_true

/-- The strict-ancestor relation of the adoptable forest of `π⋆` is that of `piStarForest`. -/
theorem isStrictAncestor_adoptableForest_piStar_iff (a b : ℕ) :
    IsStrictAncestor piStar.adoptableForest b a ↔ IsStrictAncestor piStarForest.parent b a := by
  classical
  rw [← isAdoptablePair_iff_isStrictAncestor, isStrictAncestor_parent_iff, size_piStarForest]
  constructor
  · intro h
    obtain ⟨h1, h2, hb, -⟩ := id h
    rw [length_piStar] at hb
    have hmem : a ∈ (Finset.Ico 1 b).filter (fun a => piStar.IsAdoptablePair a b) :=
      Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, h2⟩, h⟩
    rw [filter_isAdoptablePair_Ico_eq_Ico, adoptableLeftBound_piStar (by omega) (by omega)]
      at hmem
    have := Finset.mem_Ico.1 hmem
    exact ⟨h1, by omega, this.1, h2⟩
  · rintro ⟨h1, hb, hl, hab⟩
    have hmem : a ∈ Finset.Ico (piStar.adoptableLeftBound b) b := by
      rw [adoptableLeftBound_piStar (by omega) hb]
      exact Finset.mem_Ico.2 ⟨hl, hab⟩
    rw [← filter_isAdoptablePair_Ico_eq_Ico] at hmem
    exact (Finset.mem_filter.1 hmem).2

/-- The matchings of `π⋆` are the admissible matchings of `piStarForest`. -/
theorem fiberMatchings_piStar :
    piStar.fiberMatchings =
      {M | IsAdmissibleMatching piStarForest.size piStarForest.parent piStarForest.markedSet
        M} := by
  rw [fiberMatchings_eq_setOf_isAdmissibleMatching piStar_mem_permWords, size_piStarForest,
    markedSet_piStarForest]
  ext M
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h => ⟨h.1, fun p hp => (isStrictAncestor_adoptableForest_piStar_iff _ _).1 (h.2 p hp),
      h.3⟩,
    fun h => ⟨h.1, fun p hp => (isStrictAncestor_adoptableForest_piStar_iff _ _).2 (h.2 p hp),
      h.3⟩⟩

/-- The image of a coefficient list in `ℤ[z]` under `z ↦ X`. -/
theorem aeval_evalZ (c : List ℕ) :
    MvPolynomial.aeval (fun _ : Unit => (X : ℤ[X])) (evalZ c) = ofList (c.map Nat.cast) := by
  induction c with
  | nil => simp [evalZ]
  | cons a c ih =>
    simp only [evalZ, CoeffList.eval_cons, map_add, map_mul, map_natCast,
      MvPolynomial.aeval_X, List.map_cons, ofList_cons] at ih ⊢
    rw [ih, ← map_natCast C]

/-- `Γ_{π⋆}` over `ℤ`. -/
theorem fiberMatchingPolynomial_int_piStar :
    piStar.fiberMatchingPolynomial ℤ = ofList (gammaPiStar.map (Nat.cast : ℕ → ℤ)) := by
  classical
  set N := piStarForest.size
  have hS : piStar.fiberMatchings = ↑((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).powerset.filter
      (fun M : Finset (ℕ × ℕ) =>
        IsAdmissibleMatching piStarForest.size piStarForest.parent piStarForest.markedSet M)) := by
    rw [fiberMatchings_piStar]
    ext M
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_powerset]
    refine ⟨fun h => ⟨fun p hp => ?_, h⟩, fun h => h.2⟩
    have := h.1
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨this.one_le_fst p hp, (this.fst_lt_snd p hp).le.trans (this.snd_le p hp)⟩,
      ⟨(this.one_le_fst p hp).trans (this.fst_lt_snd p hp).le, this.snd_le p hp⟩⟩
  rw [fiberMatchingPolynomial, hS, finsum_mem_coe_finset]
  have h := congrArg (MvPolynomial.aeval (fun _ : Unit => (X : ℤ[X])))
    (sum_admissibleMatching_X_pow_card truncList_piStarForest)
  simp only [map_sum, map_pow, MvPolynomial.aeval_X] at h
  rw [aeval_evalZ] at h
  convert h

/-- `Γ_π` over `S` is the image of `Γ_π` over `R` under a ring homomorphism `R → S`. -/
theorem map_fiberMatchingPolynomial {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (π : List ℕ) :
    (π.fiberMatchingPolynomial R).map f = π.fiberMatchingPolynomial S := by
  rw [fiberMatchingPolynomial, fiberMatchingPolynomial,
    finsum_mem_eq_finite_toFinset_sum _ (fiberMatchings_finite π),
    finsum_mem_eq_finite_toFinset_sum _ (fiberMatchings_finite π), Polynomial.map_sum]
  simp

/-- The matching polynomial of `π⋆` has coefficient list `gammaPiStar`. -/
public theorem fiberMatchingPolynomial_piStar (R : Type*) [CommSemiring R] :
    piStar.fiberMatchingPolynomial R = ofList (gammaPiStar.map (Nat.cast : ℕ → R)) := by
  have hℕ : piStar.fiberMatchingPolynomial ℕ = ofList gammaPiStar := by
    refine Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective ?_
    rw [map_fiberMatchingPolynomial, fiberMatchingPolynomial_int_piStar, map_ofList]
    rfl
  rw [← map_fiberMatchingPolynomial (Nat.castRingHom R), hℕ, map_ofList]
  rfl

/-- For `π ∈ S_n`, `D_π = ∑_{j < n} γ_j x^j (1 + x)^{n - 1 - 2j}`, where `γ_j` is the
coefficient of `z^j` in `Γ_π`. -/
theorem fiberDescentPolynomial_eq_sum_coeff_fiberMatchingPolynomial {n : ℕ} (hn : 1 ≤ n)
    {π : List ℕ} (hπ : π ∈ permWords n) :
    π.fiberDescentPolynomial ℕ = ∑ j ∈ Finset.range n,
      (π.fiberMatchingPolynomial ℕ).coeff j • ((X : ℕ[X]) ^ j * (1 + X) ^ (n - 1 - 2 * j)) := by
  classical
  rw [fiberDescentPolynomial_eq_finsum_fiberMatchings ℕ hn hπ, fiberMatchingPolynomial,
    finsum_mem_eq_finite_toFinset_sum _ (fiberMatchings_finite π),
    finsum_mem_eq_finite_toFinset_sum _ (fiberMatchings_finite π)]
  set S := (fiberMatchings_finite π).toFinset
  have hmaps : ∀ M ∈ S, M.card ∈ Finset.range n := by
    intro M hM
    have hc := ((Set.Finite.mem_toFinset _).1 hM).1.card_unmatchedVertices_add_two_mul_card
    rw [hπ.2.1] at hc
    exact Finset.mem_range.2 (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_boole, Finset.sum_congr rfl fun M hM => by rw [(Finset.mem_filter.1 hM).2],
    Finset.sum_const]
  congr 1
  simp only [Nat.cast_id]
  congr 1
  ext M
  simp [eq_comm]

/-- The homogeneous Horner scheme for `Y = (1 + X)^2`: for a coefficient list `l`, the pair
`(∑_j l_j X^j Y^{|l| - 1 - j}, Y^{|l|})` of coefficient lists. -/
def homogHorner : List ℕ → List ℕ × List ℕ
  | [] => ([], [1])
  | a :: l =>
    ((CoeffList.add (· + ·) ((homogHorner l).2.map (a * ·)) (0 :: (homogHorner l).1)),
      mulZ [1, 2, 1] (homogHorner l).2)

theorem eval_homogHorner (l : List ℕ) :
    CoeffList.eval (fun n : ℕ => (n : ℕ[X])) X (homogHorner l).1 =
        ∑ j ∈ Finset.range l.length,
          (l.getD j 0 : ℕ[X]) * X ^ j * ((1 + X) ^ 2) ^ (l.length - 1 - j) ∧
      CoeffList.eval (fun n : ℕ => (n : ℕ[X])) X (homogHorner l).2 = ((1 + X) ^ 2) ^ l.length := by
  have hadd : ∀ a b : ℕ, ((a + b : ℕ) : ℕ[X]) = a + b := fun a b => by push_cast; rfl
  have hmul : ∀ a b : ℕ, ((a * b : ℕ) : ℕ[X]) = a * b := fun a b => by push_cast; rfl
  induction l with
  | nil => simp [homogHorner]
  | cons a l ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, ?_⟩
    · simp only [homogHorner]
      rw [CoeffList.eval_add _ _ hadd, CoeffList.eval_map_mul _ _ hmul, CoeffList.eval_cons, ih1,
        ih2, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
      simp only [List.getD_cons_succ, List.getD_cons_zero, Nat.cast_zero, zero_add, pow_zero,
        mul_one, Nat.add_sub_cancel]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [show l.length - (j + 1) = l.length - 1 - j by omega]
      ring
    · simp only [homogHorner]
      rw [CoeffList.eval_mul _ _ (by simp) hadd hmul, ih2]
      simp [pow_succ]
      ring

/-- Padding a coefficient list with zeros does not change its polynomial. -/
theorem ofList_append_replicate_zero {R : Type*} [Semiring R] (l : List R) (k : ℕ) :
    ofList (l ++ List.replicate k 0) = ofList l := by
  induction l with
  | nil =>
    rw [List.nil_append]
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, ofList_cons, ih]; simp
  | cons a l ih => simp [ih]

theorem homogHorner_gammaPiStar :
    (homogHorner gammaPiStar).1 = descentPiStar ++ List.replicate 11 0 := by
  decide +kernel

/-- `D_π` over `S` is the image of `D_π` over `R` under a ring homomorphism `R → S`. -/
theorem map_fiberDescentPolynomial {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (π : List ℕ) : (π.fiberDescentPolynomial R).map f = π.fiberDescentPolynomial S := by
  simp [fiberDescentPolynomial, Polynomial.map_sum]

/-- The fiber descent polynomial of `π⋆` has coefficient list `descentPiStar`. -/
public theorem fiberDescentPolynomial_piStar (R : Type*) [CommSemiring R] :
    piStar.fiberDescentPolynomial R = ofList (descentPiStar.map (Nat.cast : ℕ → R)) := by
  have hid : ∀ l : List ℕ, l.map (Nat.cast : ℕ → ℕ) = l := fun l => List.map_id' l
  have hℕ : piStar.fiberDescentPolynomial ℕ = ofList descentPiStar := by
    rw [fiberDescentPolynomial_eq_sum_coeff_fiberMatchingPolynomial (by norm_num)
      piStar_mem_permWords, fiberMatchingPolynomial_piStar, ← ofList_append_replicate_zero
      descentPiStar 11, ← homogHorner_gammaPiStar]
    have h := (eval_homogHorner gammaPiStar).1
    rw [CoeffList.eval_natCast_X, hid] at h
    rw [h, show gammaPiStar.length = 141 by decide +kernel, ← Finset.sum_range_add_sum_Ico _
      (show 141 ≤ 281 by norm_num)]
    rw [Finset.sum_eq_zero (s := Finset.Ico 141 281) fun j hj => ?_, add_zero]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [coeff_ofList, hid, nsmul_eq_mul, ← pow_mul,
        show 2 * (141 - 1 - j) = 281 - 1 - 2 * j by have := Finset.mem_range.1 hj; omega,
        mul_assoc]
    · rw [coeff_ofList, hid, List.getD_eq_default _ _ (by
        rw [show gammaPiStar.length = 141 by decide +kernel]; exact (Finset.mem_Ico.1 hj).1),
        zero_smul]
  rw [← map_fiberDescentPolynomial (Nat.castRingHom R), hℕ, map_ofList]
  rfl

end List
