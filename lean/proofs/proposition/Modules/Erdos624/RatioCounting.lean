-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/RatioCounting.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Erdos624.PairLabels

namespace Erdos624.Disproof

open Finset

/-- Each vector with a nonzero denominator specifies one group. A common zero allows all groups. -/
theorem ratio_group_count_bound {X F : Type*} [Fintype X] [Field F] [Fintype F] [DecidableEq F]
    (U V : X → F) :
    ∑ a : F, (Finset.univ.filter fun x : X => U x = a * V x).card ≤
      Fintype.card X + Fintype.card F *
        (Finset.univ.filter fun x : X => U x = 0 ∧ V x = 0).card := by
  classical
  have hpoint (x : X) : (Finset.univ.filter fun a : F => U x = a * V x).card ≤
      1 + if U x = 0 ∧ V x = 0 then Fintype.card F else 0 := by
    by_cases hV : V x = 0
    · by_cases hU : U x = 0 <;> simp [hV, hU]
    · have heq (a : F) : U x = a * V x ↔ a = U x / V x := by
        constructor
        · intro h
          exact ((div_eq_iff hV).mpr h).symm
        · intro h
          exact (div_eq_iff hV).mp h.symm
      simp [heq, hV]
      exact Finset.card_le_one.mpr (fun a ha b hb =>
        (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have hcommon : (∑ x : X, if U x = 0 ∧ V x = 0 then Fintype.card F else 0) =
      Fintype.card F * (Finset.univ.filter fun x : X => U x = 0 ∧ V x = 0).card := by
    rw [← Finset.sum_filter]
    simp [Nat.mul_comm]
  calc
    ∑ a : F, (Finset.univ.filter fun x : X => U x = a * V x).card =
        ∑ x : X, (Finset.univ.filter fun a : F => U x = a * V x).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    _ ≤ ∑ x : X, (1 + if U x = 0 ∧ V x = 0 then Fintype.card F else 0) :=
      Finset.sum_le_sum fun x _ => hpoint x
    _ = Fintype.card X + Fintype.card F *
        (Finset.univ.filter fun x : X => U x = 0 ∧ V x = 0).card := by
      rw [Finset.sum_add_distrib, hcommon]
      simp

end Erdos624.Disproof
