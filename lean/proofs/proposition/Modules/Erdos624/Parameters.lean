-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/Parameters.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Erdos624.Probability
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Erdos624.Disproof

theorem inner_marker_size (k u s : ℕ) (hk : 2000 ≤ k) (hu : u ≤ 100 * k + 1217)
    (hs : 31 * s ≤ 16 * u) : s ≤ 53 * k := by omega

theorem outer_marker_size (k u s : ℕ) (hk : 2000 ≤ k) (hu : u ≤ 100 * k + 1217)
    (hs : 10 * s ≤ 9 * u) : s ≤ 91 * k := by omega

theorem inner_extension_parameters (k u s : ℕ) (hu : 100 * k + 17 ≤ u) (hs : s ≤ 53 * k) :
    s + 2 * (22 * k) + 1 ≤ u ∧ s + 22 * k + 1 ≤ 75 * k + 1 := by omega

theorem outer_extension_parameters (k u s : ℕ) (hu : 100 * k + 17 ≤ u) (hs : s ≤ 91 * k) :
    s + 2 * (4 * k) + 1 ≤ u ∧ s + 4 * k + 1 ≤ 100 * k + 1217 := by omega

theorem first_group_nat_bound (k u : ℕ) (hk : 1 ≤ k) (hu : u ≤ 75 * k + 1) :
    ((2 : ℕ) ^ u + 2 ^ (60 * k) * 2 ^ k) * 2 ^ (3 * k) ≤ 2 ^ (80 * k) := by
  have h1 : (2 : ℕ) ^ u * 2 ^ (3 * k) ≤ 2 ^ (78 * k + 1) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : ((2 : ℕ) ^ (60 * k) * 2 ^ k) * 2 ^ (3 * k) ≤ 2 ^ (78 * k + 1) := by
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    ((2 : ℕ) ^ u + 2 ^ (60 * k) * 2 ^ k) * 2 ^ (3 * k) ≤
        2 ^ (78 * k + 1) + 2 ^ (78 * k + 1) := by
      rw [add_mul]
      exact Nat.add_le_add h1 h2
    _ = 2 ^ ((78 * k + 1) + 1) := by
      exact (by omega : 2 ^ (78 * k + 1) + 2 ^ (78 * k + 1) = 2 ^ (78 * k + 1) * 2).trans
        (pow_succ (2 : ℕ) (78 * k + 1)).symm
    _ ≤ 2 ^ (80 * k) := Nat.pow_le_pow_right (by decide) (by omega)

theorem first_group_real_bound (k u : ℕ) (hk : 1 ≤ k) (hu : u ≤ 75 * k + 1) :
    (((2 : ℕ) ^ u + 2 ^ (60 * k) * 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ (80 * k) ≤
      ((2 : ℝ) ^ (3 * k))⁻¹ := by
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simp only [one_mul]
  exact_mod_cast first_group_nat_bound k u hk hu

theorem second_group_nat_bound (k : ℕ) :
    (((2 : ℕ) ^ (60 * k) * 2 ^ (3 * k)) * 2 ^ (40 * k)) * 2 ^ (3 * k) ≤ 2 ^ (120 * k) := by
  rw [← pow_add, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem second_group_real_bound (k : ℕ) :
    ((((2 : ℕ) ^ (60 * k) * 2 ^ (3 * k)) * 2 ^ (40 * k) : ℕ) : ℝ) /
      (2 : ℝ) ^ (120 * k) ≤ ((2 : ℝ) ^ (3 * k))⁻¹ := by
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simp only [one_mul]
  exact_mod_cast second_group_nat_bound k

theorem bad_branch_nat_bound (k u : ℕ) (hk : 2000 ≤ k) (hu : u ≤ 100 * k + 1217) :
    (2 : ℕ) ^ ((k + 1) * u) * 2 ^ (10 * k * k) ≤ 2 ^ ((k + 1) * (120 * k)) := by
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hgap : u + 10 * k ≤ 120 * k := by omega
  have hmul := Nat.mul_le_mul_left (k + 1) hgap
  nlinarith

theorem bad_branch_real_bound (k u : ℕ) (hk : 2000 ≤ k) (hu : u ≤ 100 * k + 1217) :
    (2 : ℝ) ^ ((k + 1) * u) / (2 : ℝ) ^ ((k + 1) * (120 * k)) ≤
      ((2 : ℝ) ^ (10 * k * k))⁻¹ := by
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  simp only [one_mul]
  exact_mod_cast bad_branch_nat_bound k u hk hu

theorem outer_union_exponent (k : ℕ) (hk : 2000 ≤ k) :
    100 * k * (100 * k + 1217) < 1200 * (10 * k * k) := by
  have hkpos : 0 < k := by omega
  have hmul := Nat.mul_le_mul_right k hk
  nlinarith

theorem inner_union_exponent (k : ℕ) (hk : 2000 ≤ k) :
    200 * k + 100 * k * (100 * k + 1217) + 3 < (3 * k) * (10000 * k) := by
  have hkpos : 0 < k := by omega
  have hmul := Nat.mul_le_mul_right k hk
  nlinarith

theorem small_mask_factor_bound (k : ℕ) (hk : 2000 ≤ k) :
    (100 * k + 1218) * ((2 : ℕ) ^ (100 * k)) ^ (100 * k + 1217) ≤
      2 ^ (200 * k + 100 * k * (100 * k + 1217)) := by
  have hlinear : 100 * k + 1218 ≤ 200 * k := by omega
  have hpow : 200 * k ≤ (2 : ℕ) ^ (200 * k) := Nat.le_of_lt Nat.lt_two_pow_self
  calc
    (100 * k + 1218) * ((2 : ℕ) ^ (100 * k)) ^ (100 * k + 1217) ≤
        2 ^ (200 * k) * ((2 : ℕ) ^ (100 * k)) ^ (100 * k + 1217) :=
      Nat.mul_le_mul_right _ (hlinear.trans hpow)
    _ = 2 ^ (200 * k + 100 * k * (100 * k + 1217)) := by rw [← pow_mul, ← pow_add]

theorem inner_union_budget (k n : ℕ) (hk : 2000 ≤ k)
    (hn : n ≤ (100 * k + 1218) * ((2 : ℕ) ^ (100 * k)) ^ (100 * k + 1217)) :
    ((2 * n : ℕ) : ℝ) * (Real.exp 1 / ((2 : ℝ) ^ (3 * k)) ^ (10000 * k)) < 1 := by
  let E := 200 * k + 100 * k * (100 * k + 1217)
  have hn' : n ≤ (2 : ℕ) ^ E := hn.trans (small_mask_factor_bound k hk)
  have h2n : ((2 * n : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ E := by exact_mod_cast Nat.mul_le_mul_left 2 hn'
  have hexp : Real.exp 1 ≤ 4 := Real.exp_one_lt_three.le.trans (by norm_num)
  have hnum : ((2 * n : ℕ) : ℝ) * Real.exp 1 ≤ 8 * (2 : ℝ) ^ E := by
    calc
      ((2 * n : ℕ) : ℝ) * Real.exp 1 ≤ (2 * (2 : ℝ) ^ E) * Real.exp 1 :=
        mul_le_mul_of_nonneg_right h2n (Real.exp_nonneg _)
      _ ≤ (2 * (2 : ℝ) ^ E) * 4 := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 8 * (2 : ℝ) ^ E := by ring
  calc
    ((2 * n : ℕ) : ℝ) * (Real.exp 1 / ((2 : ℝ) ^ (3 * k)) ^ (10000 * k)) =
        (((2 * n : ℕ) : ℝ) * Real.exp 1) / (2 : ℝ) ^ ((3 * k) * (10000 * k)) := by
      rw [← pow_mul]
      ring
    _ ≤ (8 * (2 : ℝ) ^ E) / (2 : ℝ) ^ ((3 * k) * (10000 * k)) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = (2 : ℝ) ^ (E + 3) / (2 : ℝ) ^ ((3 * k) * (10000 * k)) := by
      rw [pow_add]
      norm_num
      ring
    _ < 1 := by
      apply (div_lt_one (by positivity)).mpr
      exact pow_lt_pow_right₀ (by norm_num) (inner_union_exponent k hk)

end Erdos624.Disproof
