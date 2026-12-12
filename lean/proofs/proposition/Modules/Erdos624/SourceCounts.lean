-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/SourceCounts.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Erdos624.Counting

namespace Erdos624.Disproof

open Finset

variable {I : Type*} [Fintype I]

noncomputable def smallMasks (h : ℕ) : Finset (Finset I) := by
  classical
  exact (Finset.univ : Finset I).powerset.filter fun B => B.card ≤ h

theorem mem_smallMasks (h : ℕ) (B : Finset I) : B ∈ smallMasks h ↔ B.card ≤ h := by
  classical
  simp [smallMasks]

theorem exact_sources_card_le (h : ℕ) :
    ((Finset.univ : Finset I).powersetCard h).card ≤ (Fintype.card I) ^ h := by
  rw [Finset.card_powersetCard, Finset.card_univ]
  exact Nat.choose_le_pow _ _

theorem smallMasks_card_le (h : ℕ) (hI : 0 < Fintype.card I) :
    (smallMasks (I := I) h).card ≤ (h + 1) * (Fintype.card I) ^ h := by
  classical
  have hpartition : (smallMasks (I := I) h).card =
      ∑ r ∈ Finset.range (h + 1), ((smallMasks (I := I) h).filter fun B => B.card = r).card :=
    Finset.card_eq_sum_card_fiberwise (fun B hB =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((mem_smallMasks h B).mp hB)))
  have hfibre (r : ℕ) (hr : r ∈ Finset.range (h + 1)) :
      ((smallMasks (I := I) h).filter fun B => B.card = r).card ≤ (Fintype.card I) ^ h := by
    have hsub : (smallMasks (I := I) h).filter (fun B => B.card = r) ⊆
        (Finset.univ : Finset I).powersetCard r := by
      intro B hB
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hB).2⟩
    apply (Finset.card_le_card hsub).trans
    apply (exact_sources_card_le r).trans
    exact Nat.pow_le_pow_right hI (Nat.le_of_lt_succ (Finset.mem_range.mp hr))
  calc
    (smallMasks (I := I) h).card =
        ∑ r ∈ Finset.range (h + 1), ((smallMasks (I := I) h).filter fun B => B.card = r).card := hpartition
    _ ≤ ∑ _r ∈ Finset.range (h + 1), (Fintype.card I) ^ h := Finset.sum_le_sum hfibre
    _ = (h + 1) * (Fintype.card I) ^ h := by simp

end Erdos624.Disproof
