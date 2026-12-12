-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/RepairBounds.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Erdos624.Parameters

namespace Erdos624.Disproof

theorem exponential_dominates_linear (k : ℕ) (hk : 16 ≤ k) :
    40000 * k ≤ (2 : ℕ) ^ (3 * k) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hpow : (2 : ℕ) ^ (3 * (n + 1)) = 8 * 2 ^ (3 * n) := by
      rw [show 3 * (n + 1) = 3 * n + 3 by omega, pow_add]
      norm_num
      omega
    rw [hpow]
    nlinarith

theorem exponential_dominates_quadratic (k : ℕ) (hk : 32 ≤ k) :
    40000 * k * k ≤ (2 : ℕ) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

theorem first_repair_trials (k N : ℕ) (hk : 2000 ≤ k)
    (hN : (2 : ℕ) ^ (44 * k) ≤ 2 * N) :
    (2 * (10000 * k) * 2 ^ (40 * k)) * 2 ^ k ≤ N := by
  have hg := exponential_dominates_linear k (by omega)
  have hmul := Nat.mul_le_mul_right ((2 : ℕ) ^ (41 * k)) hg
  have hpow : (2 : ℕ) ^ (3 * k) * 2 ^ (41 * k) = 2 ^ (44 * k) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow] at hmul
  have hfactor : 2 * ((2 * (10000 * k) * (2 : ℕ) ^ (40 * k)) * 2 ^ k) =
      40000 * k * 2 ^ (41 * k) := by
    rw [show 41 * k = 40 * k + k by omega, pow_add]
    ring
  rw [← hfactor] at hmul
  omega

theorem second_repair_trials (k N : ℕ) (hk : 2000 ≤ k)
    (hN : (2 : ℕ) ^ (8 * k) ≤ 2 * N) :
    (2 * (10000 * k) * 2 ^ k) * 2 ^ k ≤ N := by
  have hg := exponential_dominates_linear k (by omega)
  have hmul := Nat.mul_le_mul_right ((2 : ℕ) ^ (2 * k)) hg
  have hpow : (2 : ℕ) ^ (3 * k) * 2 ^ (2 * k) = 2 ^ (5 * k) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow] at hmul
  have h58 : (2 : ℕ) ^ (5 * k) ≤ 2 ^ (8 * k) := Nat.pow_le_pow_right (by decide) (by omega)
  have hfactor : 2 * ((2 * (10000 * k) * (2 : ℕ) ^ k) * 2 ^ k) =
      40000 * k * 2 ^ (2 * k) := by
    rw [show 2 * k = k + k by omega, pow_add]
    ring
  rw [← hfactor] at hmul
  omega

theorem first_repair_expectation (k N : ℕ) (hk : 2000 ≤ k)
    (hN : (2 : ℕ) ^ (44 * k) ≤ 2 * N) :
    (2 : ℝ) ^ k ≤ (2 * (10000 * k) * ((2 : ℝ) ^ (40 * k)))⁻¹ * N := by
  have hkpos : 0 < k := by omega
  apply (le_inv_mul_iff₀ (by positivity)).mpr
  exact_mod_cast first_repair_trials k N hk hN

theorem second_repair_expectation (k N : ℕ) (hk : 2000 ≤ k)
    (hN : (2 : ℕ) ^ (8 * k) ≤ 2 * N) :
    (2 : ℝ) ^ k ≤ (2 * (10000 * k) * ((2 : ℝ) ^ k))⁻¹ * N := by
  have hkpos : 0 < k := by omega
  apply (le_inv_mul_iff₀ (by positivity)).mpr
  exact_mod_cast second_repair_trials k N hk hN

theorem repair_request_count_bound (k n : ℕ) (hk : 2000 ≤ k)
    (hn : n ≤ (100 * k + 1218) * ((2 : ℕ) ^ (100 * k)) ^ (100 * k + 1217) * 2 ^ (100 * k)) :
    n ≤ (2 : ℕ) ^ (20000 * k * k) := by
  have hbase := Nat.mul_le_mul_right ((2 : ℕ) ^ (100 * k)) (small_mask_factor_bound k hk)
  have hmul := Nat.mul_le_mul_right k hk
  apply hn.trans (hbase.trans ?_)
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

theorem repair_union_budget (k n : ℕ) (hk : 2000 ≤ k) (hn : n ≤ (2 : ℕ) ^ (20000 * k * k)) :
    (n : ℝ) * Real.exp (-(2 : ℝ) ^ k) < 1 := by
  let M := 20000 * k * k
  have hlarge : (M : ℝ) < (2 : ℝ) ^ k := by
    have h := exponential_dominates_quadratic k (by omega)
    have hc : ((40000 * k * k : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast h
    dsimp [M]
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    push_cast at hc ⊢
    nlinarith
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hpow : (2 : ℝ) ^ M ≤ Real.exp (M : ℝ) := by
    calc
      (2 : ℝ) ^ M ≤ (Real.exp 1) ^ M := pow_le_pow_left₀ (by norm_num) htwo M
      _ = Real.exp (M : ℝ) := by rw [← Real.exp_nat_mul]; simp
  have hn' : (n : ℝ) ≤ Real.exp (M : ℝ) := by
    apply le_trans _ hpow
    exact_mod_cast hn
  calc
    (n : ℝ) * Real.exp (-(2 : ℝ) ^ k) ≤ Real.exp (M : ℝ) * Real.exp (-(2 : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_right hn' (Real.exp_nonneg _)
    _ = Real.exp ((M : ℝ) - (2 : ℝ) ^ k) := by rw [← Real.exp_add, sub_eq_add_neg]
    _ < 1 := Real.exp_lt_one_iff.mpr (by linarith)

end Erdos624.Disproof
