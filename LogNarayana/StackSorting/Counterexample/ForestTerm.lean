/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import LogNarayana.Forest.LaminarMatroid.Basic
public import LogNarayana.Forest.OpenPairPolynomial.Basic
public import LogNarayana.Forest.Operations.Basic
public import LogNarayana.Polynomial.CoeffList.Basic

/-!
# Marked forests given by terms, and their admissible-matching polynomial

A `MarkedForestTerm` describes a marked forest built from the empty forest and the marked
singleton by concatenation and by adjoining an unmarked root. Its parent map and marked set are
those of the corresponding operations of `LogNarayana.Forest.Operations`.

For such a forest, the strict-ancestor relation is read off from the least vertex `low b` of each
subtree, and the generating polynomial `∑_M z^{|M|}` of the admissible matchings is computed by
the recurrences of the open-pair polynomial: `1` for the empty forest, `t` for the marked
singleton, products for concatenations, `P ↦ (1 + t) P + z δ_t P` for adjoining a root, and the
value at `t = 0` at the end. The recurrence is carried out on coefficient lists, truncated in `t`,
so that it can be evaluated by kernel reduction.

## Main definitions

* `MarkedForestTerm`: terms for marked forests.
* `MarkedForestTerm.low`: the least vertex of the subtree rooted at a vertex.
* `MarkedForestTerm.matchingList`: the coefficient list of `∑_M z^{|M|}`, computed by the
  truncated recurrence.

## Main statements

* `MarkedForestTerm.isStrictAncestor_parent_iff`: `b` is a strict ancestor of `a` iff
  `1 ≤ a`, `b ≤ N`, `low b ≤ a` and `a < b`.
* `MarkedForestTerm.sum_admissibleMatching_X_pow_card`: the admissible-matching polynomial is the
  polynomial with coefficient list `matchingList`.
-/

open MvPolynomial

@[expose] public section

/-- Terms for marked forests: the empty forest, the marked singleton, adjoining an unmarked root
to a forest, and concatenating two forests. -/
inductive MarkedForestTerm
  /-- The empty forest on `[0]`. -/
  | nil
  /-- The marked singleton on `[1]`. -/
  | marked
  /-- The tree obtained from a forest by adjoining an unmarked root. -/
  | root (F : MarkedForestTerm)
  /-- The concatenation of two forests. -/
  | concat (F G : MarkedForestTerm)

namespace MarkedForestTerm

/-- The number of vertices of a marked forest term. -/
def size : MarkedForestTerm → ℕ
  | nil => 0
  | marked => 1
  | root F => F.size + 1
  | concat F G => F.size + G.size

/-- The parent map of a marked forest term. -/
def parent : MarkedForestTerm → ℕ → Option ℕ
  | nil => fun _ => none
  | marked => markedSingleton.1
  | root F => forestAdjoinRootParent F.size F.parent
  | concat F G => forestConcatParent F.size F.parent G.parent

/-- The marked set of a marked forest term. -/
def markedSet : MarkedForestTerm → Finset ℕ
  | nil => ∅
  | marked => markedSingleton.2
  | root F => F.markedSet
  | concat F G => forestConcatMarked F.size F.markedSet G.markedSet

/-- The least vertex `low b` of the subtree rooted at the vertex `b` (meaningful for vertices
`b ∈ [size]`; it is `1` elsewhere in the base cases). -/
def low : MarkedForestTerm → ℕ → ℕ
  | nil => fun _ => 1
  | marked => fun _ => 1
  | root F => fun b => if b = F.size + 1 then 1 else F.low b
  | concat F G => fun b => if b ≤ F.size then F.low b else F.size + G.low (b - F.size)

/-- The path `root (root (⋯ (root nil)))` with `n` unmarked vertices. -/
def chain : ℕ → MarkedForestTerm
  | 0 => nil
  | n + 1 => root (chain n)

theorem one_le_low (F : MarkedForestTerm) (b : ℕ) : 1 ≤ F.low b := by
  induction F generalizing b with
  | nil => exact le_rfl
  | marked => exact le_rfl
  | root F ih =>
    simp only [low]
    split_ifs
    exacts [le_rfl, ih b]
  | concat F G ihF ihG =>
    simp only [low]
    split_ifs
    exacts [ihF b, le_add_left (ihG _)]

theorem isParentMap_parent (F : MarkedForestTerm) : IsParentMap F.size F.parent := by
  induction F with
  | nil => intro v p hp; simp [parent] at hp
  | marked => intro v p hp; simp [parent, markedSingleton] at hp
  | root F ih =>
    intro v p hp
    simp only [parent, forestAdjoinRootParent] at hp
    split_ifs at hp with hv
    · cases hq : F.parent v with
      | none => simp [hq] at hp; simp only [size]; omega
      | some q => simp [hq] at hp; have := ih v q hq; simp only [size]; omega
  | concat F G ihF ihG =>
    intro v p hp
    simp only [parent, forestConcatParent] at hp
    split_ifs at hp with hv
    · have := ihF v p hp; simp only [size]; omega
    · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
      have := ihG _ _ hq; simp only [size]; omega

theorem markedSet_subset (F : MarkedForestTerm) : F.markedSet ⊆ Finset.Icc 1 F.size := by
  induction F with
  | nil => simp [markedSet]
  | marked => simp [markedSet, markedSingleton, size]
  | root F ih => exact ih.trans (Finset.Icc_subset_Icc le_rfl (Nat.le_succ _))
  | concat F G ihF ihG =>
    intro v hv
    simp only [markedSet, forestConcatMarked, Finset.mem_union, Finset.mem_map,
      addLeftEmbedding_apply] at hv
    simp only [size, Finset.mem_Icc]
    rcases hv with hv | ⟨u, hu, rfl⟩
    · have := Finset.mem_Icc.1 (ihF hv); omega
    · have := Finset.mem_Icc.1 (ihG hu); omega

/-- A vertex whose parent is undefined has no strict ancestor. -/
theorem not_isStrictAncestor_of_eq_none {par : ℕ → Option ℕ} {a : ℕ} (ha : par a = none)
    (b : ℕ) : ¬ IsStrictAncestor par b a := by
  rintro ⟨⟨k, hk⟩, hne⟩
  cases k with
  | zero => exact hne (Option.some_injective _ hk).symm
  | succ k =>
    rw [Function.iterate_succ_apply, Option.bind_some, ha] at hk
    have : ∀ j, (fun o : Option ℕ => o.bind par)^[j] none = none := by
      intro j; induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply']; simp [ih]
    rw [this] at hk
    cases hk

/-- In a marked forest term, `b` is a strict ancestor of `a` iff `a` lies in the subtree
`[low b, b - 1]` of a vertex `b`. -/
theorem isStrictAncestor_parent_iff (F : MarkedForestTerm) (a b : ℕ) :
    IsStrictAncestor F.parent b a ↔ 1 ≤ a ∧ b ≤ F.size ∧ F.low b ≤ a ∧ a < b := by
  induction F generalizing a b with
  | nil =>
    simp only [size, low]
    exact ⟨fun h => absurd h (not_isStrictAncestor_of_eq_none rfl b), by omega⟩
  | marked =>
    simp only [size, low]
    exact ⟨fun h => absurd h (not_isStrictAncestor_of_eq_none rfl b), by omega⟩
  | root F ih =>
    simp only [size, low]
    by_cases ha : a ∈ Finset.Icc 1 F.size
    · simp only [parent]
      rw [isStrictAncestor_forestAdjoinRootParent_iff F.isParentMap_parent ha, ih]
      have := Finset.mem_Icc.1 ha
      split_ifs with hb <;> omega
    · have hnone : (root F).parent a = none := by
        simp only [parent, forestAdjoinRootParent]
        rw [ite_eq_right_iff.2 fun h => absurd (Finset.mem_Icc.2 h) ha]
      refine ⟨fun h => absurd h (not_isStrictAncestor_of_eq_none hnone b), fun h => ?_⟩
      simp only [Finset.mem_Icc] at ha
      split_ifs at h <;> omega
  | concat F G ihF ihG =>
    simp only [parent]
    rw [isStrictAncestor_forestConcatParent_iff F.isParentMap_parent
      G.isParentMap_parent, ihF, ihG]
    simp only [size, low, Finset.mem_Icc]
    have h1 := G.one_le_low (b - F.size)
    split_ifs with hb <;> omega

/-! ### The open-pair polynomial of a term -/

/-- The open-pair recurrence on `ℤ[z, t]` (`t = X none`, `z = X (some ())`): `1` for the empty
forest, `t` for the marked singleton, `(1 + t) P + z δ_t P` for adjoining a root and products for
concatenations. -/
noncomputable def openPairPoly : MarkedForestTerm → MvPolynomial (Option Unit) ℤ
  | nil => 1
  | marked => X none
  | root F => (1 + X none) * F.openPairPoly + X (some ()) * divX none F.openPairPoly
  | concat F G => F.openPairPoly * G.openPairPoly

/-- The vertex-weighted open-pair polynomial of the empty forest is `1`. -/
theorem vertexWeightedOpenPairPolynomial_zero {R σ : Type*} [CommSemiring R]
    (par : ℕ → Option ℕ) (A B : ℕ → MvPolynomial σ R) :
    vertexWeightedOpenPairPolynomial 0 par ∅ A B = 1 := by
  classical
  rw [vertexWeightedOpenPairPolynomial, Finset.sum_eq_single_of_mem (∅, ∅)]
  · simp [Finset.unmatchedVertices]
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    refine ⟨⟨Finset.empty_subset _, Finset.empty_subset _⟩, ?_⟩
    exact ⟨⟨by simp, by simp, by simp, by simp, by simp⟩, by simp, by simp, by simp, by simp⟩
  · rintro ⟨M, O⟩ h hne
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at h
    have hM : M = ∅ := Finset.subset_empty.1 (h.1.1.trans (by simp))
    have hO : O = ∅ := Finset.subset_empty.1 (h.1.2.trans (by simp))
    exact absurd (by rw [hM, hO]) hne

/-- The vertex-weighted open-pair polynomial of a term, with weights `A = 1` and `B = z`, is
`openPairPoly`. -/
theorem vertexWeightedOpenPairPolynomial_eq_openPairPoly (F : MarkedForestTerm) :
    vertexWeightedOpenPairPolynomial F.size F.parent F.markedSet
      (fun _ => (1 : MvPolynomial Unit ℤ)) (fun _ => X ()) = F.openPairPoly := by
  induction F with
  | nil => exact vertexWeightedOpenPairPolynomial_zero _ _ _
  | marked => exact vertexWeightedOpenPairPolynomial_markedSingleton _ _
  | root F ih =>
    rw [size, parent, markedSet, vertexWeightedOpenPairPolynomial_forestAdjoinRoot
      F.isParentMap_parent F.markedSet_subset, ih, openPairPoly]
    simp
  | concat F G ihF ihG =>
    rw [size, parent, markedSet, vertexWeightedOpenPairPolynomial_forestConcat
      F.isParentMap_parent F.markedSet_subset G.isParentMap_parent G.markedSet_subset]
    exact congrArg₂ _ ihF ihG

/-- Setting `t = 0` in the weighted open-pair polynomial leaves the sum of `B^{|M|} A^{N - 2|M|}`
over the admissible matchings `M`. -/
theorem aeval_elim_weightedOpenPairPolynomial {R σ : Type*} [CommSemiring R] (N : ℕ)
    (par : ℕ → Option ℕ) (L : Finset ℕ) (A B : MvPolynomial σ R) :
    aeval (fun i : Option σ => i.elim (0 : MvPolynomial σ R) X)
        (weightedOpenPairPolynomial N par L A B) =
      open scoped Classical in
      ∑ M ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).powerset.filter
        (fun M : Finset (ℕ × ℕ) => IsAdmissibleMatching N par L M),
      B ^ M.card * A ^ (N - 2 * M.card) := by
  classical
  simp only [weightedOpenPairPolynomial, vertexWeightedOpenPairPolynomial, map_sum, map_mul,
    map_pow, aeval_rename, Function.comp_def, Option.elim_some, aeval_X_left_apply,
    aeval_X, Option.elim_none, Finset.prod_const]
  rw [Finset.sum_filter, Finset.sum_product, Finset.sum_filter]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [Finset.sum_eq_single (∅ : Finset ℕ)]
  · simp only [Finset.card_empty, pow_zero, one_mul, Finset.sdiff_empty,
      isOpenPair_empty_iff_isAdmissibleMatching]
    split_ifs with h
    · have hc := h.isNoncrossingPartialMatching.card_unmatchedVertices_add_two_mul_card
      congr 2
      omega
    · rfl
  · intro O _ hO
    split_ifs <;> simp [zero_pow (Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hO))]
  · simp

/-! ### Coefficient lists -/

/-- The coefficient list of a polynomial in `z`, as a polynomial in `MvPolynomial Unit ℤ`. -/
noncomputable abbrev evalZ : List ℕ → MvPolynomial Unit ℤ :=
  CoeffList.eval (fun n : ℕ => (n : MvPolynomial Unit ℤ)) (X ())

/-- A coefficient list in `t` of coefficient lists in `z`, as a polynomial in `ℤ[z, t]`. -/
noncomputable abbrev evalZT : List (List ℕ) → MvPolynomial (Option Unit) ℤ :=
  CoeffList.eval (fun p => rename some (evalZ p)) (X none)

/-- Sum of polynomials in `z`. -/
abbrev addZ : List ℕ → List ℕ → List ℕ := CoeffList.add (· + ·)

/-- Product of polynomials in `z`. -/
abbrev mulZ : List ℕ → List ℕ → List ℕ := CoeffList.mul 0 (· + ·) (· * ·)

/-- Sum of polynomials in `z` and `t`. -/
abbrev addZT : List (List ℕ) → List (List ℕ) → List (List ℕ) := CoeffList.add addZ

/-- Product of polynomials in `z` and `t`. -/
abbrev mulZT : List (List ℕ) → List (List ℕ) → List (List ℕ) := CoeffList.mul [] addZ mulZ

theorem evalZ_addZ (p q : List ℕ) : evalZ (addZ p q) = evalZ p + evalZ q :=
  CoeffList.eval_add _ _ (fun a b => by push_cast; rfl) p q

theorem evalZ_mulZ (p q : List ℕ) : evalZ (mulZ p q) = evalZ p * evalZ q :=
  CoeffList.eval_mul _ _ (by simp) (fun a b => by push_cast; rfl) (fun a b => by push_cast; rfl) p q

theorem evalZT_addZT (P Q : List (List ℕ)) : evalZT (addZT P Q) = evalZT P + evalZT Q :=
  CoeffList.eval_add _ _ (fun a b => by rw [evalZ_addZ, map_add]) P Q

theorem evalZT_mulZT (P Q : List (List ℕ)) : evalZT (mulZT P Q) = evalZT P * evalZT Q :=
  CoeffList.eval_mul _ _ (by simp) (fun a b => by rw [evalZ_addZ, map_add])
    (fun a b => by rw [evalZ_mulZ, map_mul]) P Q

/-- The root step `P ↦ (1 + t) P + z δ_t P` on coefficient lists. -/
def rootStep (P : List (List ℕ)) : List (List ℕ) :=
  addZT (addZT P ([] :: P)) (P.tail.map (0 :: ·))

/-- `δ_t` is additive. -/
theorem divX_add {σ R : Type*} [CommSemiring R] (t : σ) (f g : MvPolynomial σ R) :
    divX t (f + g) = divX t f + divX t g :=
  add_divMonomial _ _ _

/-- `δ_t (t f) = f`. -/
theorem divX_X_mul {σ R : Type*} [CommSemiring R] (t : σ) (f : MvPolynomial σ R) :
    divX t (X t * f) = f := by
  rw [divX, X]
  exact divMonomial_monomial_mul _ _

/-- `δ_t (t f) = f`, for `t = X none`. -/
theorem divX_none_X_mul (f : MvPolynomial (Option Unit) ℤ) : divX none (X none * f) = f :=
  divX_X_mul _ _

/-- `δ_t` kills polynomials free of `t`. -/
theorem divX_none_rename_some (g : MvPolynomial Unit ℤ) :
    divX none (rename (some : Unit → Option Unit) g) = 0 := by
  ext s
  rw [divX, coeff_divMonomial, coeff_rename_eq_zero]
  · simp
  · intro u hu
    have := congrArg (fun f => f none) hu
    simp only [Finsupp.mapDomain_of_notMem_range _ _ (by simp : none ∉ Set.range some),
      Finsupp.add_apply, Finsupp.single_eq_same] at this
    omega

theorem divX_none_evalZT (P : List (List ℕ)) : divX none (evalZT P) = evalZT P.tail := by
  cases P with
  | nil => simp [divX]
  | cons p P =>
    change divX none (rename some (evalZ p) + X none * evalZT P) = evalZT P
    rw [divX_add, divX_none_rename_some, zero_add, divX_none_X_mul]

theorem evalZT_rootStep (P : List (List ℕ)) :
    evalZT (rootStep P) = (1 + X none) * evalZT P + X (some ()) * divX none (evalZT P) := by
  have hz : ∀ Q : List (List ℕ), evalZT (Q.map (0 :: ·)) = X (some ()) * evalZT Q := by
    intro Q
    induction Q with
    | nil => simp
    | cons c Q ih =>
      simp only [List.map_cons, CoeffList.eval_cons, ih, Nat.cast_zero, zero_add, map_mul, rename_X]
      ring
  rw [rootStep, evalZT_addZT, evalZT_addZT, hz, divX_none_evalZT]
  simp only [CoeffList.eval_cons, CoeffList.eval_nil, map_zero, zero_add]
  ring

/-- The open-pair recurrence on coefficient lists, truncated below `t^k`. -/
def truncList : MarkedForestTerm → ℕ → List (List ℕ)
  | nil, k => [[1]].take k
  | marked, k => [[], [1]].take k
  | root F, k => (rootStep (F.truncList (k + 1))).take k
  | concat F G, k => (mulZT (F.truncList k) (G.truncList k)).take k

theorem dvd_sub_evalZT_take (P : List (List ℕ)) (k : ℕ) :
    X none ^ k ∣ evalZT P - evalZT (P.take k) :=
  ⟨evalZT (P.drop k), by
    change CoeffList.eval _ _ P - _ = _
    rw [CoeffList.eval_eq_take_add _ _ P k]; ring⟩

/-- The truncated list recurrence agrees with `openPairPoly` below `t^k`. -/
theorem dvd_openPairPoly_sub_evalZT_truncList (F : MarkedForestTerm) (k : ℕ) :
    X none ^ k ∣ F.openPairPoly - evalZT (F.truncList k) := by
  induction F generalizing k with
  | nil =>
    have := dvd_sub_evalZT_take [[1]] k
    simpa [openPairPoly, truncList] using this
  | marked =>
    have := dvd_sub_evalZT_take [[], [1]] k
    simpa [openPairPoly, truncList] using this
  | root F ih =>
    obtain ⟨h, hh⟩ := ih (k + 1)
    have hdiv : divX none F.openPairPoly - divX none (evalZT (F.truncList (k + 1))) =
        X none ^ k * h := by
      rw [sub_eq_iff_eq_add] at hh
      rw [hh, divX_add, pow_succ', mul_assoc, divX_none_X_mul]
      ring
    have key : X none ^ k ∣ (root F).openPairPoly - evalZT (rootStep (F.truncList (k + 1))) := by
      rw [evalZT_rootStep, openPairPoly]
      refine ⟨(1 + X none) * X none * h + X (some ()) * h, ?_⟩
      rw [sub_eq_iff_eq_add] at hh hdiv
      rw [hdiv, hh]
      ring
    have := dvd_add key (dvd_sub_evalZT_take (rootStep (F.truncList (k + 1))) k)
    rwa [sub_add_sub_cancel] at this
  | concat F G ihF ihG =>
    obtain ⟨hF, hhF⟩ := ihF k
    obtain ⟨hG, hhG⟩ := ihG k
    have key : X none ^ k ∣
        (concat F G).openPairPoly - evalZT (mulZT (F.truncList k) (G.truncList k)) := by
      rw [evalZT_mulZT, openPairPoly]
      rw [sub_eq_iff_eq_add] at hhF hhG
      refine ⟨F.openPairPoly * hG + hF * evalZT (G.truncList k), ?_⟩
      rw [hhF, hhG]
      ring
    have := dvd_add key (dvd_sub_evalZT_take (mulZT (F.truncList k) (G.truncList k)) k)
    rwa [sub_add_sub_cancel] at this

open scoped Classical in
/-- If the truncated recurrence below `t^1` returns the single coefficient list `c`, then the
generating polynomial `∑_M z^{|M|}` of the admissible matchings of `F` has coefficient list
`c`. -/
theorem sum_admissibleMatching_X_pow_card {F : MarkedForestTerm} {c : List ℕ}
    (hc : F.truncList 1 = [c]) :
    ∑ M ∈ (Finset.Icc 1 F.size ×ˢ Finset.Icc 1 F.size).powerset.filter
        (fun M : Finset (ℕ × ℕ) => IsAdmissibleMatching F.size F.parent F.markedSet M),
      (X () : MvPolynomial Unit ℤ) ^ M.card = evalZ c := by
  have h := aeval_elim_weightedOpenPairPolynomial (R := ℤ) F.size F.parent F.markedSet 1 (X ())
  simp only [one_pow, mul_one] at h
  rw [← h, weightedOpenPairPolynomial, vertexWeightedOpenPairPolynomial_eq_openPairPoly]
  obtain ⟨g, hg⟩ := F.dvd_openPairPoly_sub_evalZT_truncList 1
  rw [sub_eq_iff_eq_add, hc, pow_one] at hg
  rw [hg]
  simp only [evalZT, CoeffList.eval_cons, CoeffList.eval_nil, mul_zero, add_zero, map_add, map_mul,
    aeval_X, Option.elim_none, zero_mul, zero_add, aeval_rename]
  convert aeval_X_left_apply (evalZ c)
  rfl

end MarkedForestTerm

end
