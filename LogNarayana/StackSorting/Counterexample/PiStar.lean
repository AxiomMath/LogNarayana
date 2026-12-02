/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/
module

public import LogNarayana.Definitions
public import LogNarayana.Polynomial.CoeffList.Basic
public import LogNarayana.StackSorting.Counterexample.Data

/-!
# The permutation `π⋆` and its matching polynomial

The permutation `π⋆ ∈ S_281` of `piStar`, its descents, and the explicit coefficient lists of its
matching polynomial `Γ_{π⋆}` and fiber descent polynomial `D_{π⋆}`.
-/

open Polynomial

namespace List

/-- `π⋆` is a permutation of `[281]`. -/
public theorem piStar_mem_permWords : piStar ∈ permWords 281 :=
  ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- `π⋆` has `11` descents. -/
public theorem numDescents_piStar : piStar.numDescents = 11 := by
  decide +kernel

/-- The matching polynomial of `π⋆` has coefficient list `gammaPiStar`. -/
public theorem fiberMatchingPolynomial_piStar (R : Type*) [CommSemiring R] :
    piStar.fiberMatchingPolynomial R = ofList (gammaPiStar.map (Nat.cast : ℕ → R)) := by
  sorry

/-- The fiber descent polynomial of `π⋆` has coefficient list `descentPiStar`. -/
public theorem fiberDescentPolynomial_piStar (R : Type*) [CommSemiring R] :
    piStar.fiberDescentPolynomial R = ofList (descentPiStar.map (Nat.cast : ℕ → R)) := by
  sorry

end List
