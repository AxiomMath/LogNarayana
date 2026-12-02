/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import LogNarayana.StackSorting.Counterexample.Basic

/-!
# An integral binary nestohedron with a non-real-rooted Narayana sum

Section 9.3 of the paper: for the binary building set on `[12]` consisting of the singletons and
the intervals `[1, 6]` and `[1, 12]`, the nestohedron
`P = ∑_{i ≤ 6} 21 Δ_{i} + ∑_{i > 6} 23 Δ_{i} + 3 Δ_{[1,6]} + 3 Δ_{[1,12]}`
is an integral binary nestohedron in `ℝ_{>0}^{12}` whose Narayana sum
`∑_{q ∈ P ∩ ℤ^12} ∏_i N_{q_i}(x)` equals `x D_{π⋆}(x)`, so it has a nonreal zero.

The lattice points of `P` are the vectors `(21^6, 23^6) + α` with `α ∈ ℕ^12`, `|α| = 6` and
`α_1 + ⋯ + α_6 ≥ 3`. Splitting `α` into its two halves turns the Narayana sum into
`∑_{s=3}^{6} T_{21}(6, s) T_{23}(6, 6 - s)`, where `T_b(k, s) = ∑_{|β| = s} ∏_{i<k} N_{b+β_i}`.
These polynomials are computed on coefficient lists of natural numbers and compared with
`x D_{π⋆}(x)` by kernel reduction.
-/

open Polynomial Finset
open scoped Pointwise

namespace NestohedronCounterexample

/-! ### Polynomial arithmetic on coefficient lists -/

/-- Coefficientwise sum of two coefficient lists. -/
def addL : List ℕ → List ℕ → List ℕ
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: addL l m

/-- Product of two coefficient lists. -/
def mulL : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: l, m => addL (m.map (a * ·)) (0 :: mulL l m)

theorem ofList_addL : ∀ l m : List ℕ, (ofList (addL l m) : ℕ[X]) = ofList l + ofList m
  | [], m => by simp [addL]
  | a :: l, [] => by simp [addL]
  | a :: l, b :: m => by
    simp only [addL, ofList_cons, ofList_addL l m, C_add]
    ring

theorem ofList_map_mul (a : ℕ) :
    ∀ m : List ℕ, (ofList (m.map (a * ·)) : ℕ[X]) = C a * ofList m
  | [] => by simp
  | b :: m => by
    simp only [List.map_cons, ofList_cons, ofList_map_mul a m, C_mul]
    ring

theorem ofList_mulL : ∀ l m : List ℕ, (ofList (mulL l m) : ℕ[X]) = ofList l * ofList m
  | [], m => by simp [mulL]
  | a :: l, m => by
    simp only [mulL, ofList_addL, ofList_map_mul, ofList_cons, ofList_mulL l m, map_zero,
      zero_add]
    ring

theorem ofList_foldr_addL :
    ∀ L : List (List ℕ), (ofList (L.foldr addL []) : ℕ[X]) = (L.map ofList).sum
  | [] => by simp
  | l :: L => by simp [ofList_addL, ofList_foldr_addL L]

/-! ### Narayana polynomials as coefficient lists -/

/-- The binomial coefficient through factorials, which the kernel evaluates quickly. -/
def chooseF (n k : ℕ) : ℕ := n.factorial / (k.factorial * (n - k).factorial)

/-- The coefficient list of the Narayana polynomial `N_q`, for `q ≥ 1`. -/
def narL (q : ℕ) : List ℕ :=
  (List.range (q + 1)).map fun j => if j = 0 then 0 else chooseF q j * chooseF q (j - 1) / q

theorem narayanaPolynomial_eq_map_ofList_narL {q : ℕ} (hq : 0 < q)
    (hdvd : ∀ j, 1 ≤ j → j ≤ q → q ∣ chooseF q j * chooseF q (j - 1)) :
    narayanaPolynomial q = (ofList (narL q)).map (Nat.castRingHom ℝ) := by
  have hchoose : ∀ j, j ≤ q → chooseF q j = q.choose j := fun j hj =>
    (Nat.choose_eq_factorial_div_factorial hj).symm
  ext n
  rw [narayanaPolynomial, ite_eq_right hq.ne', coeff_map, coeff_ofList, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_Icc, narL, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hn : 1 ≤ n ∧ n ≤ q
  · rw [ite_eq_left hn, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some, ite_eq_right (show n ≠ 0 by omega)]
    rw [eq_natCast, Nat.cast_div (hdvd n hn.1 hn.2) (by exact_mod_cast hq.ne'), Nat.cast_mul,
      hchoose n hn.2, hchoose (n - 1) (by omega)]
    field_simp
  · rw [ite_eq_right hn]
    by_cases h0 : n = 0
    · subst h0
      simp
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp

/-- The Narayana polynomials `N_{21}, …, N_{29}` have coefficient lists `narL q`. -/
theorem narayanaPolynomial_eq_map_ofList_narL_of_mem {q : ℕ} (h1 : 21 ≤ q) (h2 : q ≤ 29) :
    narayanaPolynomial q = (ofList (narL q)).map (Nat.castRingHom ℝ) := by
  have hcheck : (List.range' 21 9).all (fun q =>
      (List.range' 1 q).all fun j => chooseF q j * chooseF q (j - 1) % q == 0) = true := by
    decide +kernel
  refine narayanaPolynomial_eq_map_ofList_narL (by omega) fun j hj1 hj2 => ?_
  simp only [List.all_eq_true, List.mem_range'_1, beq_iff_eq] at hcheck
  exact Nat.dvd_of_mod_eq_zero (hcheck q ⟨h1, by omega⟩ j ⟨hj1, by omega⟩)

/-! ### Sums over compositions -/

theorem sum_antidiagonalTuple_succ {M : Type*} [AddCommMonoid M] (k s : ℕ)
    (g : (Fin (k + 1) → ℕ) → M) :
    ∑ x ∈ Nat.antidiagonalTuple (k + 1) s, g x =
      ∑ p ∈ antidiagonal s, ∑ y ∈ Nat.antidiagonalTuple k p.2, g (Fin.cons p.1 y) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨(x 0, s - x 0), Fin.tail x⟩)
    (fun p => Fin.cons p.1.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Nat.mem_antidiagonalTuple, Fin.sum_univ_succ] at hx
    simp only [Finset.mem_sigma, HasAntidiagonal.mem_antidiagonal,
      Nat.mem_antidiagonalTuple]
    refine ⟨by omega, ?_⟩
    simp only [Fin.tail]
    omega
  · rintro ⟨⟨a, t⟩, y⟩ hp
    simp only [Finset.mem_sigma, HasAntidiagonal.mem_antidiagonal,
      Nat.mem_antidiagonalTuple] at hp
    simp only [Nat.mem_antidiagonalTuple, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
    omega
  · intro x _
    simp
  · rintro ⟨⟨a, t⟩, y⟩ hp
    simp only [Finset.mem_sigma, HasAntidiagonal.mem_antidiagonal,
      Nat.mem_antidiagonalTuple] at hp
    have ht : s - a = t := by omega
    subst ht
    simp
  · intro x _
    simp

theorem sum_antidiagonalTuple_succ_prod {R : Type*} [CommSemiring R] (f : ℕ → R) (k s : ℕ) :
    ∑ x ∈ Nat.antidiagonalTuple (k + 1) s, ∏ i, f (x i) =
      ∑ a ∈ Finset.range (s + 1),
        f a * ∑ y ∈ Nat.antidiagonalTuple k (s - a), ∏ i, f (y i) := by
  rw [sum_antidiagonalTuple_succ, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fin.prod_univ_succ]
  simp

/-- One step of the recursion `T_b(k + 1, s) = ∑_{a ≤ s} N_{b+a} T_b(k, s - a)`, for `s ≤ 6`. -/
def rowStep (b : ℕ) (row : List (List ℕ)) : List (List ℕ) :=
  (List.range 7).map fun s =>
    ((List.range (s + 1)).map fun a => mulL (narL (b + a)) (row.getD (s - a) [])).foldr addL []

/-- The coefficient lists of `T_b(k, 0), …, T_b(k, 6)`. -/
def rows (b : ℕ) : ℕ → List (List ℕ)
  | 0 => [[1], [], [], [], [], [], []]
  | k + 1 => rowStep b (rows b k)

theorem list_sum_map_range {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem map_ofList_rows {b : ℕ} (hb1 : 21 ≤ b) (hb2 : b ≤ 23) (k : ℕ) :
    ∀ s ≤ 6, (ofList ((rows b k).getD s [])).map (Nat.castRingHom ℝ) =
      ∑ x ∈ Nat.antidiagonalTuple k s, ∏ i, narayanaPolynomial (b + x i) := by
  induction k with
  | zero =>
    intro s hs
    interval_cases s <;> simp [rows, Nat.antidiagonalTuple_zero_zero,
      Nat.antidiagonalTuple_zero_succ]
  | succ k ih =>
    intro s hs
    rw [sum_antidiagonalTuple_succ_prod (fun a => narayanaPolynomial (b + a))]
    simp only [rows, rowStep, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (show s < 7 by omega), Option.map_some, Option.getD_some]
    rw [ofList_foldr_addL, List.map_map, ← Polynomial.coe_mapRingHom, map_list_sum, List.map_map,
      list_sum_map_range]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha' : a ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    simp only [Function.comp_apply, ofList_mulL, Polynomial.coe_mapRingHom, Polynomial.map_mul]
    rw [narayanaPolynomial_eq_map_ofList_narL_of_mem (by omega) (by omega),
      ← ih (s - a) (by omega), List.getD_eq_getElem?_getD]

/-! ### The Narayana sum as a coefficient list -/

set_option maxRecDepth 100000 in
theorem foldr_addL_rows :
    ((List.range 4).map fun t =>
      mulL ((rows 21 6).getD (t + 3) []) ((rows 23 6).getD (3 - t) [])).foldr addL [] =
      0 :: List.descentPiStar := by
  decide +kernel

theorem sum_rows_eq :
    ∑ s ∈ Finset.Icc 3 6, (ofList ((rows 21 6).getD s []) : ℕ[X]) *
      ofList ((rows 23 6).getD (6 - s) []) = X * ofList List.descentPiStar := by
  have h := congrArg (ofList : List ℕ → ℕ[X]) foldr_addL_rows
  rw [ofList_foldr_addL, ofList_cons, map_zero, zero_add, List.map_map, list_sum_map_range] at h
  rw [← h]
  simp [Finset.sum_range_succ, ofList_mulL, show Finset.Icc 3 6 = {3, 4, 5, 6} by rfl]
  ring

/-! ### Coordinate simplices and extreme points -/

section Simplex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mem_coordSimplex_iff (J : Finset ι) (v : ι → ℝ) :
    v ∈ coordSimplex ℝ (J : Set ι) ↔ (∀ i, 0 ≤ v i) ∧ (∀ i ∉ J, v i = 0) ∧ ∑ i, v i = 1 := by
  constructor
  · intro hv
    suffices h : coordSimplex ℝ (J : Set ι) ⊆
        {v : ι → ℝ | (∀ i, 0 ≤ v i) ∧ (∀ i ∉ J, v i = 0) ∧ ∑ i, v i = 1} from h hv
    refine convexHull_min ?_ ?_
    · rintro _ ⟨j, hj, rfl⟩
      refine ⟨fun i => ?_, fun i hi => ?_, ?_⟩
      · dsimp only
        rw [Pi.single_apply]
        split_ifs <;> norm_num
      · dsimp only
        rw [Pi.single_apply, ite_eq_right]
        rintro rfl
        exact hi hj
      · simp
    · intro x hx y hy a b ha hb hab
      refine ⟨fun i => ?_, fun i hi => ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
      · simp [hx.2.1 i hi, hy.2.1 i hi]
      · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2.2, hy.2.2, hab]
  · rintro ⟨h0, hz, h1⟩
    have hv : v = ∑ j ∈ J, v j • (Pi.single j 1 : ι → ℝ) := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq]
      split_ifs with hi
      · rfl
      · exact hz i hi
    rw [hv]
    refine (convex_convexHull ℝ _).sum_mem (fun j _ => h0 j) ?_
      fun j hj => subset_convexHull ℝ _ ⟨j, hj, rfl⟩
    rw [← h1]
    exact Finset.sum_subset (Finset.subset_univ J) fun i _ hi => hz i hi

theorem mem_smul_coordSimplex_iff (J : Finset ι) {t : ℝ} (ht : 0 < t) (v : ι → ℝ) :
    v ∈ t • coordSimplex ℝ (J : Set ι) ↔
      (∀ i, 0 ≤ v i) ∧ (∀ i ∉ J, v i = 0) ∧ ∑ i, v i = t := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne', mem_coordSimplex_iff]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  have hti : 0 < t⁻¹ := inv_pos.2 ht
  refine and_congr (forall_congr' fun i => mul_nonneg_iff_of_pos_left hti)
    (and_congr (forall₂_congr fun i _ => by simp [ht.ne']) ?_)
  rw [inv_mul_eq_one₀ ht.ne', eq_comm]

end Simplex

section Extreme

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {A B : Set E} {x : E}

theorem exists_add_eq_of_mem_extremePoints_add (hx : x ∈ (A + B).extremePoints ℝ) :
    ∃ a ∈ A.extremePoints ℝ, ∃ b ∈ B.extremePoints ℝ, a + b = x := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1 hx.1
  rw [mem_extremePoints_iff_left] at hx
  refine ⟨a, mem_extremePoints_iff_left.2 ⟨ha, fun a₁ ha₁ a₂ ha₂ hseg => ?_⟩, b,
    mem_extremePoints_iff_left.2 ⟨hb, fun b₁ hb₁ b₂ hb₂ hseg => ?_⟩, rfl⟩
  · refine add_right_cancel (hx.2 (a₁ + b) (Set.add_mem_add ha₁ hb) (a₂ + b)
      (Set.add_mem_add ha₂ hb) ?_)
    rw [add_comm a₁, add_comm a₂, add_comm a]
    exact (mem_openSegment_translate ℝ b).2 hseg
  · exact add_left_cancel (hx.2 (a + b₁) (Set.add_mem_add ha hb₁) (a + b₂)
      (Set.add_mem_add ha hb₂) ((mem_openSegment_translate ℝ a).2 hseg))

theorem exists_smul_eq_of_mem_extremePoints_smul {t : ℝ} (ht : t ≠ 0)
    (hx : x ∈ (t • A).extremePoints ℝ) : ∃ a ∈ A.extremePoints ℝ, t • a = x := by
  obtain ⟨a, ha, rfl⟩ := Set.mem_smul_set.1 hx.1
  rw [mem_extremePoints_iff_left] at hx
  refine ⟨a, mem_extremePoints_iff_left.2 ⟨ha, fun a₁ ha₁ a₂ ha₂ hseg => ?_⟩, rfl⟩
  refine smul_right_injective E ht (hx.2 (t • a₁) (Set.smul_mem_smul_set ha₁) (t • a₂)
    (Set.smul_mem_smul_set ha₂) ?_)
  obtain ⟨p, q, hp, hq, hpq, h⟩ := hseg
  exact ⟨p, q, hp, hq, hpq, by rw [smul_comm p t a₁, smul_comm q t a₂, ← smul_add, h]⟩

end Extreme

/-! ### The nestohedron -/

/-- The interval `[0, 5]` of `Fin 12`. -/
abbrev intervalLow : Finset (Fin 12) := Finset.Icc 0 5

/-- The interval `[0, 11] = Fin 12`. -/
abbrev intervalAll : Finset (Fin 12) := Finset.Icc 0 11

/-- The base point `(21^6, 23^6)` of the nestohedron. -/
def baseN : Fin 12 → ℕ := Fin.append (fun _ : Fin 6 => 21) (fun _ : Fin 6 => 23)

/-- The base point `(21^6, 23^6)`, as a real vector. -/
noncomputable def base : Fin 12 → ℝ := fun i => (baseN i : ℝ)

/-- The binary building set on `Fin 12`: the singletons, `[0, 5]` and `[0, 11]`. -/
def buildingSet : Finset (Finset (Fin 12)) :=
  insert intervalLow (insert intervalAll (Finset.univ.image fun i => {i}))

/-- The dilation factors: `3` on the two intervals, `21` on the singletons of `[0, 5]` and `23`
on the other singletons. -/
noncomputable def dilation (J : Finset (Fin 12)) : ℝ :=
  if J = intervalLow ∨ J = intervalAll then 3 else if J ⊆ intervalLow then 21 else 23

/-- The nestohedron `Nest_𝓑(c)` of the counterexample. -/
noncomputable def nestoP : Set (Fin 12 → ℝ) := nestohedron ℝ buildingSet dilation

theorem isBinaryBuildingSet_buildingSet : IsBinaryBuildingSet buildingSet where
  exists_eq_Icc := by
    intro J hJ
    simp only [buildingSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hJ
    rcases hJ with rfl | rfl | ⟨i, rfl⟩
    · exact ⟨0, 5, by decide, rfl⟩
    · exact ⟨0, 11, by decide, rfl⟩
    · exact ⟨i, i, le_rfl, (Finset.Icc_self i).symm⟩
  singleton_mem i := by simp [buildingSet]
  disjoint_or_subset_or_subset := by
    have hlow : ∀ i : Fin 12, Disjoint {i} intervalLow ∨ {i} ⊆ intervalLow := by decide +kernel
    have hall : ∀ i : Fin 12, {i} ⊆ intervalAll := by decide +kernel
    have hla : intervalLow ⊆ intervalAll := by decide +kernel
    intro J hJ K hK
    simp only [buildingSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      at hJ hK
    rcases hJ with rfl | rfl | ⟨i, rfl⟩ <;> rcases hK with rfl | rfl | ⟨j, rfl⟩
    · exact Or.inr (Or.inl le_rfl)
    · exact Or.inr (Or.inl hla)
    · rcases hlow j with h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inr hla)
    · exact Or.inr (Or.inl le_rfl)
    · exact Or.inr (Or.inr (hall j))
    · rcases hlow i with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inl (hall i))
    · by_cases hij : i = j
      · subst hij
        exact Or.inr (Or.inl le_rfl)
      · exact Or.inl (Finset.disjoint_singleton.2 hij)

theorem dilation_pos : ∀ J ∈ buildingSet, 0 < dilation J := by
  intro J _
  unfold dilation
  split_ifs <;> norm_num

theorem nestoP_eq :
    nestoP = (3 : ℝ) • coordSimplex ℝ (intervalLow : Set (Fin 12)) +
      ((3 : ℝ) • coordSimplex ℝ (intervalAll : Set (Fin 12)) + {base}) := by
  have h1 : intervalLow ∉ insert intervalAll
      (Finset.univ.image fun i : Fin 12 => ({i} : Finset (Fin 12))) := by decide +kernel
  have h2 : intervalAll ∉ Finset.univ.image fun i : Fin 12 => ({i} : Finset (Fin 12)) := by
    decide +kernel
  have hne : ∀ i : Fin 12, ¬(({i} : Finset (Fin 12)) = intervalLow ∨ {i} = intervalAll) := by
    decide +kernel
  have hb : ∀ i : Fin 12, baseN i = if ({i} : Finset (Fin 12)) ⊆ intervalLow then 21 else 23 := by
    decide +kernel
  have hsing : ∀ i : Fin 12, dilation {i} = baseN i := by
    intro i
    rw [dilation, ite_eq_right (hne i), hb i]
    split_ifs <;> norm_num
  have hl : dilation intervalLow = 3 := by simp [dilation]
  have ha : dilation intervalAll = 3 := by simp [dilation]
  rw [nestoP, nestohedron, buildingSet, Finset.sum_insert h1, Finset.sum_insert h2,
    Finset.sum_image fun i _ j _ h => Finset.singleton_injective h, hl, ha]
  congr 2
  calc ∑ i, dilation {i} • coordSimplex ℝ ((({i} : Finset (Fin 12))) : Set (Fin 12))
      = ∑ i, ({dilation {i} • (Pi.single i 1 : Fin 12 → ℝ)} : Set (Fin 12 → ℝ)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [coordSimplex, Finset.coe_singleton, Set.image_singleton, convexHull_singleton,
          Set.smul_set_singleton]
    _ = {∑ i, dilation {i} • (Pi.single i 1 : Fin 12 → ℝ)} := Set.finsetSum_singleton _ _
    _ = {base} := by
        congr 1
        ext k
        simp [Finset.sum_apply, Pi.single_apply, hsing, base]

theorem exists_of_mem_nestoP {v : Fin 12 → ℝ} (hv : v ∈ nestoP) :
    ∃ u w : Fin 12 → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ i ∉ intervalLow, u i = 0) ∧ ∑ i, u i = 3 ∧
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 3 ∧ v = u + (w + base) := by
  rw [nestoP_eq] at hv
  obtain ⟨u, hu, y, hy, rfl⟩ := Set.mem_add.1 hv
  obtain ⟨w, hw, b, hb, rfl⟩ := Set.mem_add.1 hy
  rw [Set.mem_singleton_iff] at hb
  subst hb
  rw [mem_smul_coordSimplex_iff _ (by norm_num)] at hu hw
  exact ⟨u, w, hu.1, hu.2.1, hu.2.2, hw.1, hw.2.2, rfl⟩

theorem add_base_mem_nestoP {d : Fin 12 → ℝ} (hd : ∀ i, 0 ≤ d i) (hsum : ∑ i, d i = 6)
    (hlow : 3 ≤ ∑ i ∈ intervalLow, d i) : d + base ∈ nestoP := by
  set s := ∑ i ∈ intervalLow, d i with hs
  have hs0 : 0 < s := by linarith
  set u : Fin 12 → ℝ := fun i => if i ∈ intervalLow then 3 / s * d i else 0 with hu
  have hsu : ∑ i, u i = 3 := by
    rw [hu, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, ← hs]
    field_simp
  have hall : ∀ i : Fin 12, i ∈ intervalAll := by decide +kernel
  rw [nestoP_eq]
  refine Set.mem_add.2 ⟨u, ?_, d - u + base, Set.mem_add.2 ⟨d - u, ?_, base, rfl, rfl⟩, ?_⟩
  · rw [mem_smul_coordSimplex_iff _ (by norm_num)]
    refine ⟨fun i => ?_, fun i hi => by simp only [hu, ite_eq_right hi], hsu⟩
    simp only [hu]
    split_ifs
    · exact mul_nonneg (by positivity) (hd i)
    · exact le_rfl
  · rw [mem_smul_coordSimplex_iff _ (by norm_num)]
    refine ⟨fun i => ?_, fun i hi => (hi (hall i)).elim, ?_⟩
    · simp only [Pi.sub_apply, hu]
      split_ifs
      · have h31 : 3 / s ≤ 1 := by rw [div_le_one hs0]; exact hlow
        nlinarith [hd i]
      · simpa using hd i
    · simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsum, hsu]
      norm_num
  · abel

theorem positive_of_mem_nestoP : ∀ q ∈ nestoP, ∀ i, 0 < q i := by
  intro q hq i
  obtain ⟨u, w, hu0, -, -, hw0, -, rfl⟩ := exists_of_mem_nestoP hq
  have h21 : ∀ i, 21 ≤ baseN i := by decide +kernel
  have : (21 : ℝ) ≤ baseN i := by exact_mod_cast h21 i
  simp only [Pi.add_apply, base]
  linarith [hu0 i, hw0 i]

theorem extremePoints_nestoP_subset : nestoP.extremePoints ℝ ⊆ nestoP.latticePoints := by
  intro x hx
  have hxP := extremePoints_subset hx
  rw [nestoP_eq] at hx
  obtain ⟨a, ha, y, hy, rfl⟩ := exists_add_eq_of_mem_extremePoints_add hx
  obtain ⟨b, hb, c, hc, rfl⟩ := exists_add_eq_of_mem_extremePoints_add hy
  obtain ⟨a', ha', rfl⟩ := exists_smul_eq_of_mem_extremePoints_smul (by norm_num) ha
  obtain ⟨b', hb', rfl⟩ := exists_smul_eq_of_mem_extremePoints_smul (by norm_num) hb
  rw [extremePoints_singleton, Set.mem_singleton_iff] at hc
  subst hc
  simp only [coordSimplex] at ha' hb'
  obtain ⟨i, -, rfl⟩ := extremePoints_convexHull_subset ha'
  obtain ⟨j, -, rfl⟩ := extremePoints_convexHull_subset hb'
  refine ⟨hxP, fun k => ⟨((3 * (if k = i then 1 else 0) + (3 * (if k = j then 1 else 0) +
    baseN k) : ℕ) : ℤ), ?_⟩⟩
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, base]
  split_ifs <;> push_cast <;> ring

/-! ### Lattice points -/

theorem fin12_cases (i : Fin 12) :
    (∃ j : Fin 6, i = Fin.castAdd 6 j) ∨ ∃ j : Fin 6, i = Fin.natAdd 6 j := by
  revert i
  decide +kernel

theorem sum_intervalLow (f : Fin 12 → ℝ) :
    ∑ i ∈ intervalLow, f i = ∑ j : Fin 6, f (Fin.castAdd 6 j) := by
  have h : intervalLow = Finset.univ.map (Fin.castAddEmb 6) := by decide +kernel
  rw [h, Finset.sum_map]
  rfl

/-- The pairs `(β, γ) ∈ ℕ^6 × ℕ^6` with `|β| + |γ| = 6` and `|β| ≥ 3`. -/
def latticeIndex : Finset ((Fin 6 → ℕ) × (Fin 6 → ℕ)) :=
  (Finset.Icc 3 6).biUnion fun s => Nat.antidiagonalTuple 6 s ×ˢ Nat.antidiagonalTuple 6 (6 - s)

/-- The lattice point `(21^6, 23^6) + (β, γ)`. -/
noncomputable def latticeMap (p : (Fin 6 → ℕ) × (Fin 6 → ℕ)) : Fin 12 → ℝ :=
  fun i => ((Fin.append (fun j => 21 + p.1 j) (fun j => 23 + p.2 j) i : ℕ) : ℝ)

theorem latticeMap_eq (p : (Fin 6 → ℕ) × (Fin 6 → ℕ)) :
    latticeMap p = (fun i => ((Fin.append p.1 p.2 i : ℕ) : ℝ)) + base := by
  ext i
  rcases fin12_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [latticeMap, base, baseN, Pi.add_apply, Fin.append_left, Fin.append_right] <;>
    push_cast <;> ring

theorem latticeMap_injective : Function.Injective latticeMap := by
  intro p p' h
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · have := congrFun h (Fin.castAdd 6 j)
    simp only [latticeMap, Fin.append_left, Nat.cast_inj] at this
    omega
  · have := congrFun h (Fin.natAdd 6 j)
    simp only [latticeMap, Fin.append_right, Nat.cast_inj] at this
    omega

set_option maxRecDepth 20000 in
theorem latticePoints_nestoP : nestoP.latticePoints = ↑(latticeIndex.image latticeMap) := by
  ext v
  simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨hv, hint⟩
    choose m hm using hint
    obtain ⟨u, w, hu0, hulow, hu, hw0, hw, rfl⟩ := exists_of_mem_nestoP hv
    set α : Fin 12 → ℕ := fun i => (m i - baseN i).toNat with hαdef
    have hα : ∀ i, (α i : ℝ) = u i + w i := by
      intro i
      have hvi := hm i
      simp only [Pi.add_apply, base] at hvi
      have hnn : (0 : ℤ) ≤ m i - baseN i := by
        have : (0 : ℝ) ≤ ((m i - baseN i : ℤ) : ℝ) := by
          push_cast
          linarith [hu0 i, hw0 i]
        exact_mod_cast this
      have h1 : ((α i : ℕ) : ℤ) = m i - baseN i := Int.toNat_of_nonneg hnn
      have h2 : ((α i : ℕ) : ℝ) = (m i : ℝ) - baseN i := by
        rw [← Int.cast_natCast, h1]
        push_cast
        ring
      linarith
    have hsplit := Fin.sum_univ_add (a := 6) (b := 6) fun i => (α i : ℝ)
    have hall : (∑ j : Fin 6, (α (Fin.castAdd 6 j) : ℝ)) +
        ∑ j : Fin 6, (α (Fin.natAdd 6 j) : ℝ) = 6 := by
      rw [← hsplit]
      simp only [hα, Finset.sum_add_distrib, hu, hw]
      norm_num
    have hlow : (3 : ℝ) ≤ ∑ j : Fin 6, (α (Fin.castAdd 6 j) : ℝ) := by
      rw [← sum_intervalLow fun i => (α i : ℝ)]
      simp only [hα, Finset.sum_add_distrib]
      have hul : ∑ i ∈ intervalLow, u i = 3 := by
        rw [← hu]
        exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hulow i hi
      have hwl : 0 ≤ ∑ i ∈ intervalLow, w i := Finset.sum_nonneg fun i _ => hw0 i
      linarith
    have hallN : (∑ j : Fin 6, α (Fin.castAdd 6 j)) + ∑ j : Fin 6, α (Fin.natAdd 6 j) = 6 := by
      exact_mod_cast hall
    have hlowN : 3 ≤ ∑ j : Fin 6, α (Fin.castAdd 6 j) := by exact_mod_cast hlow
    refine ⟨(fun j => α (Fin.castAdd 6 j), fun j => α (Fin.natAdd 6 j)), ?_, ?_⟩
    · rw [latticeIndex, Finset.mem_biUnion]
      refine ⟨∑ j : Fin 6, α (Fin.castAdd 6 j), Finset.mem_Icc.2 ⟨hlowN, by omega⟩, ?_⟩
      simp only [Finset.mem_product, Nat.mem_antidiagonalTuple]
      exact ⟨trivial, Nat.eq_sub_of_add_eq' hallN⟩
    · rw [latticeMap_eq]
      ext i
      have key : Fin.append (fun j => α (Fin.castAdd 6 j)) (fun j => α (Fin.natAdd 6 j)) i =
          α i := by
        rcases fin12_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
          simp only [Fin.append_left, Fin.append_right]
      simp only [Pi.add_apply, key, hα]
      ring
  · rintro ⟨p, hp, rfl⟩
    refine ⟨?_, fun i =>
      ⟨(Fin.append (fun j => 21 + p.1 j) (fun j => 23 + p.2 j) i : ℕ), Int.cast_natCast _⟩⟩
    rw [latticeIndex, Finset.mem_biUnion] at hp
    obtain ⟨s, hs, hp⟩ := hp
    simp only [Finset.mem_product, Nat.mem_antidiagonalTuple] at hp
    rw [Finset.mem_Icc] at hs
    rw [latticeMap_eq]
    have hsplit := Fin.sum_univ_add (a := 6) (b := 6) fun i => ((Fin.append p.1 p.2 i : ℕ) : ℝ)
    simp only [Fin.append_left, Fin.append_right] at hsplit
    apply add_base_mem_nestoP
    · exact fun i => Nat.cast_nonneg _
    · rw [hsplit, ← Nat.cast_sum, ← Nat.cast_sum, hp.1, hp.2]
      have : s + (6 - s) = 6 := by omega
      exact_mod_cast this
    · rw [sum_intervalLow]
      simp only [Fin.append_left]
      rw [← Nat.cast_sum, hp.1]
      exact_mod_cast hs.1

/-! ### The Narayana sum -/

theorem finsum_latticePoints_nestoP :
    ∑ᶠ q ∈ nestoP.latticePoints, ∏ i, narayanaPolynomial ⌊q i⌋₊ =
      X * piStar.fiberDescentPolynomial ℝ := by
  have hdisj : (Finset.Icc 3 6 : Set ℕ).PairwiseDisjoint fun s =>
      Nat.antidiagonalTuple 6 s ×ˢ Nat.antidiagonalTuple 6 (6 - s) := by
    intro s _ s' _ hss'
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hp'
    rw [Finset.mem_product, Nat.mem_antidiagonalTuple] at hp hp'
    exact hss' (hp.1.symm.trans hp'.1)
  have hterm : ∀ p : (Fin 6 → ℕ) × (Fin 6 → ℕ), ∏ i, narayanaPolynomial ⌊latticeMap p i⌋₊ =
      (∏ j, narayanaPolynomial (21 + p.1 j)) * ∏ j, narayanaPolynomial (23 + p.2 j) := by
    intro p
    simp only [latticeMap, Nat.floor_natCast]
    rw [Fin.prod_univ_add (a := 6) (b := 6)]
    simp only [Fin.append_left, Fin.append_right]
  rw [latticePoints_nestoP, finsum_mem_coe_finset,
    Finset.sum_image fun p _ p' _ h => latticeMap_injective h, latticeIndex,
    Finset.sum_biUnion hdisj]
  simp_rw [hterm, Finset.sum_product, ← Finset.sum_mul_sum]
  rw [List.fiberDescentPolynomial_piStar, ← Nat.coe_castRingHom, ← map_ofList, ← Polynomial.map_X
    (Nat.castRingHom ℝ), ← Polynomial.map_mul, ← sum_rows_eq, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_Icc] at hs
  rw [Polynomial.map_mul, map_ofList_rows (by norm_num) (by norm_num) 6 s (by omega),
    map_ofList_rows (by norm_num) (by norm_num) 6 (6 - s) (by omega)]

end NestohedronCounterexample

set_option linter.style.longLine false in
open NestohedronCounterexample in
/-- **§9.3.** There is an integral binary nestohedron `P ⊆ ℝ_{>0}^{12}` whose Narayana sum
`∑_{q ∈ P ∩ ℤ^12} ∏_i N_{q_i}(x)` has a nonreal zero. -/
public theorem
    exists_isIntegralBinaryNestohedron_im_ne_zero_aeval_finsum_latticePoints_prod_narayanaPolynomial_eq_zero :
    ∃ P : Set (Fin 12 → ℝ), IsIntegralBinaryNestohedron ℝ P ∧ (∀ q ∈ P, ∀ i, 0 < q i) ∧
      ∃ z : ℂ, z.im ≠ 0 ∧
        aeval z (∑ᶠ q ∈ P.latticePoints, ∏ i, narayanaPolynomial ⌊q i⌋₊) = 0 := by
  refine ⟨nestoP, ⟨⟨buildingSet, isBinaryBuildingSet_buildingSet, dilation, dilation_pos, rfl⟩,
    extremePoints_nestoP_subset⟩, positive_of_mem_nestoP, ?_⟩
  obtain ⟨z, hz, h0⟩ := List.exists_im_ne_zero_aeval_fiberDescentPolynomial_piStar_eq_zero
  exact ⟨z, hz, by rw [finsum_latticePoints_nestoP, map_mul, h0, mul_zero]⟩
