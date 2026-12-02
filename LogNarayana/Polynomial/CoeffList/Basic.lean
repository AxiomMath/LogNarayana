/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import Mathlib

/-!
# Polynomials from coefficient lists

`Polynomial.ofList l` is the polynomial `∑ i, l[i] X^i` whose coefficients are listed, from the
constant term up, by `l`. It is defined by Horner's rule, `ofList (a :: l) = C a + X * ofList l`,
so that statements about an explicit polynomial reduce to computations on its coefficient list.

## Main definitions

* `CoeffList.add`, `CoeffList.mul`: sum and product of coefficient lists, for given operations on
  the coefficients.
* `CoeffList.eval φ x l`: the value `∑ i, φ (l[i]) x^i` of a coefficient list.
* `Polynomial.ofList l`: the polynomial with coefficient list `l`.

## Main statements

* `Polynomial.coeff_ofList`: `(ofList l).coeff n = l.getD n 0`.
* `Polynomial.eval_ofList`: evaluation is Horner's rule on the list.
* `Polynomial.map_ofList`: `ofList` commutes with ring homomorphisms.
-/

@[expose] public section

namespace CoeffList

variable {α S : Type*}

/-- Coefficientwise sum of two coefficient lists, for the addition `plus` of coefficients. -/
def add (plus : α → α → α) : List α → List α → List α
  | [], l => l
  | a :: l, [] => a :: l
  | a :: l, b :: m => plus a b :: add plus l m

/-- Product of two coefficient lists, for the operations `zero`, `plus`, `times` of
coefficients. -/
def mul (zero : α) (plus times : α → α → α) : List α → List α → List α
  | [], _ => []
  | a :: l, m => add plus (m.map (times a)) (zero :: mul zero plus times l m)

/-- The value `∑ i, φ (l[i]) x^i` of a coefficient list `l`. -/
noncomputable def eval [CommSemiring S] (φ : α → S) (x : S) : List α → S
  | [] => 0
  | a :: l => φ a + x * eval φ x l

variable [CommSemiring S] (φ : α → S) (x : S)

@[simp]
theorem eval_nil : eval φ x [] = 0 := rfl

@[simp]
theorem eval_cons (a : α) (l : List α) :
    eval φ x (a :: l) = φ a + x * eval φ x l := rfl

theorem eval_add {plus : α → α → α} (hplus : ∀ a b, φ (plus a b) = φ a + φ b)
    (l m : List α) : eval φ x (add plus l m) = eval φ x l + eval φ x m := by
  induction l generalizing m with
  | nil => simp [add]
  | cons a l ih =>
    cases m with
    | nil => simp [add]
    | cons b m => simp only [add, eval_cons, hplus, ih]; ring

theorem eval_map_mul {times : α → α → α} (htimes : ∀ a b, φ (times a b) = φ a * φ b) (a : α)
    (m : List α) : eval φ x (m.map (times a)) = φ a * eval φ x m := by
  induction m with
  | nil => simp
  | cons b m ih => simp only [List.map_cons, eval_cons, htimes, ih]; ring

theorem eval_mul {zero : α} {plus times : α → α → α} (hzero : φ zero = 0)
    (hplus : ∀ a b, φ (plus a b) = φ a + φ b) (htimes : ∀ a b, φ (times a b) = φ a * φ b)
    (l m : List α) :
    eval φ x (mul zero plus times l m) = eval φ x l * eval φ x m := by
  induction l with
  | nil => simp [mul]
  | cons a l ih =>
    simp only [mul, eval_add φ x hplus, eval_map_mul φ x htimes, eval_cons, hzero, ih]
    ring

theorem eval_eq_take_add (l : List α) (k : ℕ) :
    eval φ x l = eval φ x (l.take k) + x ^ k * eval φ x (l.drop k) := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp
    | cons a l => simp only [List.take_succ_cons, List.drop_succ_cons, eval_cons, ih l]; ring

end CoeffList

namespace Polynomial

variable {R S : Type*} [Semiring R] [Semiring S]

/-- The polynomial `∑ i, l[i] X^i` with coefficient list `l`, constant term first. -/
noncomputable def ofList : List R → R[X]
  | [] => 0
  | a :: l => C a + X * ofList l

@[simp]
theorem ofList_nil : ofList ([] : List R) = 0 := rfl

@[simp]
theorem ofList_cons (a : R) (l : List R) : ofList (a :: l) = C a + X * ofList l := rfl

/-- The coefficients of `ofList l` are the entries of `l`, and `0` past its end. -/
@[simp]
theorem coeff_ofList (l : List R) (n : ℕ) : (ofList l).coeff n = l.getD n 0 := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    cases n with
    | zero => simp
    | succ n => simp [coeff_X_mul, ih]

/-- The degree of `ofList l` is less than the length of `l`. -/
theorem natDegree_ofList_lt {l : List R} (hl : l ≠ []) : (ofList l).natDegree < l.length := by
  refine lt_of_le_of_lt (natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_)
    (Nat.sub_lt (List.length_pos_of_ne_nil hl) one_pos)
  rw [coeff_ofList, List.getD_eq_default]
  exact Nat.le_of_pred_lt (by exact_mod_cast hn)

/-- `ofList l` is the sum `∑_{i < |l|} C l[i] X^i`. -/
theorem ofList_eq_sum (l : List R) :
    ofList l = ∑ i ∈ Finset.range l.length, C (l.getD i 0) * X ^ i := by
  ext n
  simp only [coeff_ofList, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · exact List.getD_eq_default _ _ (by omega)

/-- `ofList` commutes with ring homomorphisms. -/
theorem map_ofList (f : R →+* S) (l : List R) : (ofList l).map f = ofList (l.map f) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- Evaluating `ofList l` is Horner's rule on `l`. -/
theorem eval_ofList {R : Type*} [CommSemiring R] (x : R) (l : List R) :
    (ofList l).eval x = l.foldr (fun a acc => a + x * acc) 0 := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- `CoeffList.eval` with `φ = Nat.cast` and `x = X` is `ofList`. -/
theorem _root_.CoeffList.eval_natCast_X {R : Type*} [CommSemiring R] (l : List ℕ) :
    CoeffList.eval (fun n : ℕ => (n : R[X])) X l = ofList (l.map Nat.cast) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [CoeffList.eval_cons, ih, map_natCast]

end Polynomial

end
