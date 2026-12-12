-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/RepairSelection.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Erdos624.Probability

namespace Erdos624.Disproof

open Finset

theorem exists_hitting_assignment {J C R : Type*} [Fintype J] [DecidableEq J]
    [Fintype C] [DecidableEq C] [Fintype R]
    (w : J → C → ℝ) (hw : ∀ j c, 0 ≤ w j c) (htotal : ∀ j, ∑ c, w j c = 1)
    (trials : R → Finset J) (target : R → C) (p : R → ℝ) (E : ℝ) (hE : 0 < E)
    (htrial : ∀ r j, j ∈ trials r → p r ≤ w j (target r))
    (hexpect : ∀ r, E ≤ p r * (trials r).card)
    (hbudget : (Fintype.card R : ℝ) * Real.exp (-E) < 1) :
    ∃ choice : J → C, ∀ r, ∃ j ∈ trials r, choice j = target r := by
  classical
  let bad (r : R) (j : J) : Finset C :=
    if j ∈ trials r then Finset.univ.erase (target r) else Finset.univ
  have hweight_le_one (j : J) (c : C) : w j c ≤ 1 := by
    rw [← htotal j]
    exact Finset.single_le_sum (fun d _ => hw j d) (Finset.mem_univ c)
  have hp (r : R) : p r ≤ 1 := by
    have hcard : 0 < (trials r).card := by
      by_contra hn
      have hzero : (trials r).card = 0 := by omega
      have he := hexpect r
      rw [hzero, Nat.cast_zero, mul_zero] at he
      linarith
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hcard
    exact (htrial r j hj).trans (hweight_le_one j (target r))
  have hmiss (r : R) (j : J) (hj : j ∈ trials r) :
      ∑ c ∈ bad r j, w j c ≤ 1 - p r := by
    have hsum := Finset.sum_erase_add Finset.univ (w j) (Finset.mem_univ (target r))
    rw [htotal j] at hsum
    simp only [bad, hj, ↓reduceIte]
    linarith [htrial r j hj]
  have hprob (r : R) : (∏ j, ∑ c ∈ bad r j, w j c) ≤ Real.exp (-E) := by
    rw [← restricted_product_weight w (bad r)]
    apply (independent_miss_weight_le w hw htotal (bad r) (trials r) (p r) (hp r) (hmiss r)).trans
    exact Real.exp_le_exp.mpr (by linarith [hexpect r])
  have hsum : (∑ r, ∏ j, ∑ c ∈ bad r j, w j c) < 1 := by
    apply lt_of_le_of_lt (Finset.sum_le_sum (fun r _ => hprob r))
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hbudget
  obtain ⟨choice, hchoice⟩ := exists_simultaneous_coordinate_success w hw htotal bad hsum
  refine ⟨choice, ?_⟩
  intro r
  obtain ⟨j, hj⟩ := hchoice r
  have hmem : j ∈ trials r := by
    by_contra hnot
    simp [bad, hnot] at hj
  refine ⟨j, hmem, ?_⟩
  simpa [bad, hmem] using hj

end Erdos624.Disproof
