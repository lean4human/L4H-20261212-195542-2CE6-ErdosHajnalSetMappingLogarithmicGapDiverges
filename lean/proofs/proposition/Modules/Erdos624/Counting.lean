-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/Counting.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Erdos624.Disproof

open Finset

variable {I Ω : Type*} [Fintype I] [Fintype Ω] [DecidableEq Ω]

/-- A finite union bound, stated directly in cardinalities. -/
theorem exists_avoiding_events (bad : I → Finset Ω)
    (h : ∑ i, (bad i).card < Fintype.card Ω) :
    ∃ x : Ω, ∀ i, x ∉ bad i := by
  classical
  by_contra! hn
  have hcover : Finset.univ.biUnion bad = (Finset.univ : Finset Ω) := by
    apply Finset.eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := hn x
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
  have hcard := Finset.card_biUnion_le (s := (Finset.univ : Finset I)) (t := bad)
  rw [hcover, Finset.card_univ] at hcard
  exact (not_lt_of_ge hcard) h

/-- Independent coordinate constraints multiply their numbers of choices. -/
theorem card_coordinate_constraints [DecidableEq I] {A : I → Type*} [∀ i, Fintype (A i)]
    (bad : ∀ i, Finset (A i)) :
    (Fintype.piFinset bad).card = ∏ i, (bad i).card :=
  Fintype.card_piFinset bad

/-- A small average cost on the whole space leaves a low-cost point outside a small bad set. -/
theorem exists_outside_with_small_value (bad : Finset Ω) (cost : Ω → ℕ) (a b : ℕ)
    (h : a * (∑ x, cost x) < b * (Fintype.card Ω - bad.card)) :
    ∃ x, x ∉ bad ∧ a * cost x < b := by
  classical
  by_contra! hn
  let good := (Finset.univ : Finset Ω) \ bad
  have hpoint : ∀ x ∈ good, b ≤ a * cost x := by
    intro x hx
    exact hn x (Finset.mem_sdiff.mp hx).2
  have hgood : good.card = Fintype.card Ω - bad.card := by
    simp [good, Finset.card_sdiff_of_subset (Finset.subset_univ bad)]
  have hle : b * (Fintype.card Ω - bad.card) ≤ a * (∑ x, cost x) := by
    calc
      b * (Fintype.card Ω - bad.card) = ∑ _x ∈ good, b := by simp [hgood, Nat.mul_comm]
      _ ≤ ∑ x ∈ good, a * cost x := Finset.sum_le_sum hpoint
      _ = a * (∑ x ∈ good, cost x) := (Finset.mul_sum _ _ _).symm
      _ ≤ a * (∑ x, cost x) := Nat.mul_le_mul_left a
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by simp))
  exact (not_lt_of_ge hle) h

end Erdos624.Disproof
