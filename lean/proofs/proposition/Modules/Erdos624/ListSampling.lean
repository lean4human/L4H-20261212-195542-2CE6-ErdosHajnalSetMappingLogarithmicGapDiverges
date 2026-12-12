-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/ListSampling.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Erdos624.Probability
import Mathlib.Tactic.Linarith

namespace Erdos624.Disproof

open Finset

variable {C : Type*} [DecidableEq C]

/-- Uniform sampling from a finite list, with a fixed value for an empty list. -/
noncomputable def uniformListWeight (fallback : C) (s : Finset C) (c : C) : ℝ :=
  if s.Nonempty then
    if c ∈ s then (s.card : ℝ)⁻¹ else 0
  else if c = fallback then 1 else 0

theorem uniformListWeight_nonneg (fallback : C) (s : Finset C) (c : C) :
    0 ≤ uniformListWeight fallback s c := by
  unfold uniformListWeight
  split <;> split <;> positivity

theorem uniformListWeight_total [Fintype C] (fallback : C) (s : Finset C) :
    ∑ c, uniformListWeight fallback s c = 1 := by
  classical
  by_cases hs : s.Nonempty
  · have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
    simp [uniformListWeight, hs, hcard]
  · simp [uniformListWeight, hs]

/-- The repair chooses either list with equal probability. -/
noncomputable def twoListWeight (fallback : C) (s t : Finset C) (c : C) : ℝ :=
  (uniformListWeight fallback s c + uniformListWeight fallback t c) / 2

theorem twoListWeight_nonneg (fallback : C) (s t : Finset C) (c : C) :
    0 ≤ twoListWeight fallback s t c := by
  exact div_nonneg (add_nonneg (uniformListWeight_nonneg _ _ _)
    (uniformListWeight_nonneg _ _ _)) (by norm_num)

theorem twoListWeight_total [Fintype C] (fallback : C) (s t : Finset C) :
    ∑ c, twoListWeight fallback s t c = 1 := by
  simp only [twoListWeight, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
    uniformListWeight_total]
  norm_num

theorem twoListWeight_ge_left (fallback : C) (s t : Finset C) (c : C)
    (hc : c ∈ s) (M : ℕ) (hM : s.card ≤ M) :
    (2 * (M : ℝ))⁻¹ ≤ twoListWeight fallback s t c := by
  have hs : s.Nonempty := ⟨c, hc⟩
  have hspos : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hMcast : (s.card : ℝ) ≤ M := by exact_mod_cast hM
  have hinv : (M : ℝ)⁻¹ ≤ (s.card : ℝ)⁻¹ := inv_anti₀ hspos hMcast
  have ht := uniformListWeight_nonneg fallback t c
  have hleft : uniformListWeight fallback s c = (s.card : ℝ)⁻¹ := by
    simp [uniformListWeight, hs, hc]
  rw [twoListWeight, hleft, mul_inv_rev]
  norm_num
  linarith

theorem twoListWeight_ge_right (fallback : C) (s t : Finset C) (c : C)
    (hc : c ∈ t) (M : ℕ) (hM : t.card ≤ M) :
    (2 * (M : ℝ))⁻¹ ≤ twoListWeight fallback s t c := by
  have h := twoListWeight_ge_left fallback t s c hc M hM
  simpa only [twoListWeight, add_comm] using h

end Erdos624.Disproof
