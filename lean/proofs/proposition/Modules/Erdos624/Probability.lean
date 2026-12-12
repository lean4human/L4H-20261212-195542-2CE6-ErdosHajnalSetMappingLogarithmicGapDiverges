-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/Probability.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Exp

namespace Erdos624.Disproof

open Finset

section UnionBound

variable {Ω R : Type*} [Fintype Ω] [Fintype R]

theorem weighted_union_bound (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (event : Finset Ω) (bad : R → Finset Ω)
    (hcover : ∀ x ∈ event, ∃ r, x ∈ bad r) :
    ∑ x ∈ event, w x ≤ ∑ r, ∑ x ∈ bad r, w x := by
  classical
  have hpoint (x : Ω) : (if x ∈ event then w x else 0) ≤
      ∑ r, if x ∈ bad r then w x else 0 := by
    by_cases hx : x ∈ event
    · obtain ⟨r, hr⟩ := hcover x hx
      rw [ite_eq_left hx]
      calc
        w x = if x ∈ bad r then w x else 0 := by simp [hr]
        _ ≤ ∑ s, if x ∈ bad s then w x else 0 :=
          Finset.single_le_sum (f := fun s => if x ∈ bad s then w x else 0)
            (fun s _ => by split <;> simp_all) (Finset.mem_univ r)
    · rw [ite_eq_right hx]
      exact Finset.sum_nonneg fun r _ => by split <;> simp_all
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => hpoint x)
  rw [Finset.sum_comm] at hsum
  simpa only [← Finset.sum_filter, Finset.filter_univ_mem] using hsum

/-- The union bound for nonnegative weights on a finite sample space. -/
theorem exists_avoiding_weighted_events (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (bad : R → Finset Ω)
    (h : ∑ r, ∑ x ∈ bad r, w x < ∑ x, w x) :
    ∃ x, ∀ r, x ∉ bad r := by
  classical
  by_contra! hn
  have hpoint (x : Ω) : w x ≤ ∑ r, if x ∈ bad r then w x else 0 := by
    obtain ⟨r, hr⟩ := hn x
    calc
      w x = if x ∈ bad r then w x else 0 := by simp [hr]
      _ ≤ ∑ s, if x ∈ bad s then w x else 0 :=
        Finset.single_le_sum (f := fun s => if x ∈ bad s then w x else 0)
          (fun s _ => by split <;> simp_all) (Finset.mem_univ r)
  have hle : ∑ x, w x ≤ ∑ r, ∑ x ∈ bad r, w x := by
    calc
      ∑ x, w x ≤ ∑ x, ∑ r, if x ∈ bad r then w x else 0 :=
        Finset.sum_le_sum fun x _ => hpoint x
      _ = ∑ r, ∑ x ∈ bad r, w x := by
        rw [Finset.sum_comm]
        congr 1 with r
        rw [← Finset.sum_filter]
        simp
  exact (not_lt_of_ge hle) h

end UnionBound

section IndependentChoices

variable {I : Type*} [Fintype I] [DecidableEq I]
  {A : I → Type*}

/-- Summing product weights over coordinatewise constraints factors exactly. -/
theorem restricted_product_weight (w : ∀ i, A i → ℝ) (allowed : ∀ i, Finset (A i)) :
    ∑ x ∈ Fintype.piFinset allowed, ∏ i, w i (x i) =
      ∏ i, ∑ a ∈ allowed i, w i a := by
  classical
  exact (Finset.prod_univ_sum allowed w).symm

theorem total_product_weight [∀ i, Fintype (A i)] (w : ∀ i, A i → ℝ)
    (htotal : ∀ i, ∑ a, w i a = 1) :
    ∑ x : ∀ i, A i, ∏ i, w i (x i) = 1 := by
  classical
  rw [← Fintype.prod_sum]
  simp [htotal]

/-- Independent failures are exponentially unlikely when enough trials are available. -/
theorem independent_miss_weight_le [∀ i, Fintype (A i)]
    (w : ∀ i, A i → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (htotal : ∀ i, ∑ a, w i a = 1) (bad : ∀ i, Finset (A i))
    (trials : Finset I) (p : ℝ) (hp : p ≤ 1)
    (htrial : ∀ i ∈ trials, ∑ a ∈ bad i, w i a ≤ 1 - p) :
    ∑ x ∈ Fintype.piFinset bad, ∏ i, w i (x i) ≤
      Real.exp (-p * trials.card) := by
  classical
  have hnonneg (i : I) : 0 ≤ ∑ a ∈ bad i, w i a :=
    Finset.sum_nonneg fun a _ => hw i a
  have hle (i : I) : ∑ a ∈ bad i, w i a ≤ 1 := by
    rw [← htotal i]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => hw i a)
  calc
    ∑ x ∈ Fintype.piFinset bad, ∏ i, w i (x i) =
        ∏ i, ∑ a ∈ bad i, w i a := restricted_product_weight w bad
    _ ≤ ∏ _i ∈ trials, (1 - p) :=
      Finset.prod_mono_of_subset_of_le_one₀ (Finset.subset_univ _)
        (fun i _ => hnonneg i) htrial (fun i _ _ => hle i)
    _ = (1 - p) ^ trials.card := by simp
    _ ≤ (Real.exp (-p)) ^ trials.card :=
      pow_le_pow_left₀ (sub_nonneg.mpr hp) (Real.one_sub_le_exp_neg p) _
    _ = Real.exp (-p * trials.card) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- A finite family of requests can all succeed under independent choices. -/
theorem exists_simultaneous_coordinate_success [∀ i, Fintype (A i)]
    {R : Type*} [Fintype R]
    (w : ∀ i, A i → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (htotal : ∀ i, ∑ a, w i a = 1) (bad : R → ∀ i, Finset (A i))
    (h : ∑ r, ∏ i, ∑ a ∈ bad r i, w i a < 1) :
    ∃ x : ∀ i, A i, ∀ r, ∃ i, x i ∉ bad r i := by
  classical
  have hav := exists_avoiding_weighted_events (fun x : ∀ i, A i => ∏ i, w i (x i))
    (fun x => Finset.prod_nonneg fun i _ => hw i (x i))
    (fun r => Fintype.piFinset (bad r))
    (by simpa only [restricted_product_weight, total_product_weight w htotal] using h)
  obtain ⟨x, hx⟩ := hav
  refine ⟨x, fun r => ?_⟩
  have hr := hx r
  simpa only [Fintype.mem_piFinset, not_forall] using hr

end IndependentChoices

end Erdos624.Disproof
