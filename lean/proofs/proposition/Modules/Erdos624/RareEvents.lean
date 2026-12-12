-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/RareEvents.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Erdos624.Probability

namespace Erdos624.Disproof

open Finset

theorem weighted_markov {Ω : Type*} [Fintype Ω]
    (w value : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (hvalue : ∀ x, 0 ≤ value x)
    (event : Finset Ω) (t : ℝ) (ht : 0 < t) (hevent : ∀ x ∈ event, t ≤ value x) :
    ∑ x ∈ event, w x ≤ (∑ x, w x * value x) / t := by
  apply (le_div_iff₀ ht).mpr
  calc
    (∑ x ∈ event, w x) * t = ∑ x ∈ event, w x * t := Finset.sum_mul _ _ _
    _ ≤ ∑ x ∈ event, w x * value x :=
      Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hevent x hx) (hw x)
    _ ≤ ∑ x, w x * value x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun x _ _ => mul_nonneg (hw x) (hvalue x))

theorem event_exponential_moment {A : Type*} [Fintype A] [DecidableEq A]
    (w : A → ℝ) (htotal : ∑ a, w a = 1) (event : Finset A) (t : ℝ) :
    ∑ a, w a * (if a ∈ event then t else 1) =
      1 + (t - 1) * ∑ a ∈ event, w a := by
  have hpoint (a : A) : w a * (if a ∈ event then t else 1) =
      w a + (t - 1) * (if a ∈ event then w a else 0) := by
    split <;> ring
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, htotal, ← Finset.sum_filter]
  simp

section IndependentEvents

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}
  [∀ i, DecidableEq (A i)]

def appearanceCount (event : ∀ i, Finset (A i)) (x : ∀ i, A i) : ℕ :=
  (Finset.univ.filter fun i => x i ∈ event i).card

omit [DecidableEq I] in
theorem appearanceCount_power (event : ∀ i, Finset (A i)) (x : ∀ i, A i) (t : ℝ) :
    t ^ appearanceCount event x = ∏ i, if x i ∈ event i then t else 1 := by
  simp [appearanceCount, Finset.prod_ite]

theorem independent_exponential_moment [∀ i, Fintype (A i)]
    (w : ∀ i, A i → ℝ) (htotal : ∀ i, ∑ a, w i a = 1)
    (event : ∀ i, Finset (A i)) (t : ℝ) :
    ∑ x : ∀ i, A i, (∏ i, w i (x i)) * t ^ appearanceCount event x =
      ∏ i, (1 + (t - 1) * ∑ a ∈ event i, w i a) := by
  simp_rw [appearanceCount_power, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => w i a * if a ∈ event i then t else 1)]
  apply Finset.prod_congr rfl
  intro i _
  exact event_exponential_moment (w i) (htotal i) (event i) t

/-- Exponential Markov bounds the chance that many independent rare events occur. -/
theorem independent_many_events_bound [∀ i, Fintype (A i)]
    (w : ∀ i, A i → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (htotal : ∀ i, ∑ a, w i a = 1) (event : ∀ i, Finset (A i))
    (r : ℕ) (t : ℝ) (ht : 1 ≤ t) :
    ∑ x ∈ Finset.univ.filter (fun x : ∀ i, A i => r ≤ appearanceCount event x),
      (∏ i, w i (x i)) ≤
      Real.exp ((t - 1) * ∑ i, ∑ a ∈ event i, w i a) / t ^ r := by
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hmarkov := weighted_markov (fun x : ∀ i, A i => ∏ i, w i (x i))
    (fun x => t ^ appearanceCount event x)
    (fun x => Finset.prod_nonneg fun i _ => hw i (x i))
    (fun _ => pow_nonneg htpos.le _)
    (Finset.univ.filter fun x : ∀ i, A i => r ≤ appearanceCount event x) (t ^ r)
    (pow_pos htpos _) (fun x hx => pow_le_pow_right₀ ht (Finset.mem_filter.mp hx).2)
  apply hmarkov.trans
  apply div_le_div_of_nonneg_right _ (pow_nonneg htpos.le _)
  rw [independent_exponential_moment w htotal event t]
  calc
    ∏ i, (1 + (t - 1) * ∑ a ∈ event i, w i a) ≤
        Real.exp (∑ i, (t - 1) * ∑ a ∈ event i, w i a) :=
      Real.prod_one_add_le_exp_sum Finset.univ
        (fun i => mul_nonneg (sub_nonneg.mpr ht) (Finset.sum_nonneg fun a _ => hw i a))
    _ = Real.exp ((t - 1) * ∑ i, ∑ a ∈ event i, w i a) := by rw [Finset.mul_sum]

theorem independent_many_events_small_sum [∀ i, Fintype (A i)]
    (w : ∀ i, A i → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (htotal : ∀ i, ∑ a, w i a = 1) (event : ∀ i, Finset (A i))
    (r : ℕ) (t : ℝ) (ht : 1 ≤ t)
    (hsum : (∑ i, ∑ a ∈ event i, w i a) ≤ t⁻¹) :
    ∑ x ∈ Finset.univ.filter (fun x : ∀ i, A i => r ≤ appearanceCount event x),
      (∏ i, w i (x i)) ≤ Real.exp 1 / t ^ r := by
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hnonneg : 0 ≤ ∑ i, ∑ a ∈ event i, w i a :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => hw i a
  have hmul : t * (∑ i, ∑ a ∈ event i, w i a) ≤ 1 := by
    calc
      t * (∑ i, ∑ a ∈ event i, w i a) ≤ t * t⁻¹ :=
        mul_le_mul_of_nonneg_left hsum htpos.le
      _ = 1 := mul_inv_cancel₀ htpos.ne'
  have hexp : (t - 1) * (∑ i, ∑ a ∈ event i, w i a) ≤ 1 := by nlinarith
  apply (independent_many_events_bound w hw htotal event r t ht).trans
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hexp) (pow_nonneg htpos.le _)

/-- One product-space choice simultaneously keeps every requested event count small. -/
theorem exists_uniformly_few_events [∀ i, Fintype (A i)]
    {R : Type*} [Fintype R]
    (w : ∀ i, A i → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (htotal : ∀ i, ∑ a, w i a = 1) (events : R → ∀ i, Finset (A i))
    (m : ℕ) (t : ℝ) (ht : 1 ≤ t)
    (hsum : ∀ r, (∑ i, ∑ a ∈ events r i, w i a) ≤ t⁻¹)
    (hbudget : (Fintype.card R : ℝ) * (Real.exp 1 / t ^ m) < 1) :
    ∃ x : ∀ i, A i, ∀ r, appearanceCount (events r) x < m := by
  classical
  let bad (r : R) : Finset (∀ i, A i) :=
    Finset.univ.filter fun x => m ≤ appearanceCount (events r) x
  have hprob (r : R) : (∑ x ∈ bad r, ∏ i, w i (x i)) ≤ Real.exp 1 / t ^ m :=
    independent_many_events_small_sum w hw htotal (events r) m t ht (hsum r)
  have htotalBad : (∑ r, ∑ x ∈ bad r, ∏ i, w i (x i)) < 1 := by
    apply lt_of_le_of_lt (Finset.sum_le_sum (fun r _ => hprob r))
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hbudget
  obtain ⟨x, hx⟩ := exists_avoiding_weighted_events (fun x : ∀ i, A i => ∏ i, w i (x i))
    (fun x => Finset.prod_nonneg fun i _ => hw i (x i)) bad
    (by simpa only [total_product_weight w htotal] using htotalBad)
  refine ⟨x, ?_⟩
  intro r
  have hnot : ¬ m ≤ appearanceCount (events r) x := by
    simpa only [bad, Finset.mem_filter, Finset.mem_univ, true_and] using hx r
  omega

end IndependentEvents

end Erdos624.Disproof
