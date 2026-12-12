-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/TrialFamilies.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Erdos624.SourceClassification
import Erdos624.RepairBounds
import Erdos624.Extensions
import Erdos624.ListSampling

namespace Erdos624.Disproof

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def repairWeight (k : ℕ) (L : BranchLabels I (OuterField k) (InnerField k))
    (B : Finset I) (c : OuterField k × InnerField k) : ℝ := by
  classical
  exact twoListWeight (0, 0) (firstRepairList L B k) (secondRepairList L B k) c

theorem repairWeight_nonneg (k : ℕ) (L : BranchLabels I (OuterField k) (InnerField k))
    (B : Finset I) (c : OuterField k × InnerField k) : 0 ≤ repairWeight k L B c := by
  classical
  exact twoListWeight_nonneg _ _ _ _

theorem repairWeight_total (k : ℕ) (L : BranchLabels I (OuterField k) (InnerField k)) (B : Finset I) :
    ∑ c, repairWeight k L B c = 1 := by
  classical
  exact twoListWeight_total _ _ _

/-- Every color missed by the ratio rule has a family of sufficiently many repair trials. -/
theorem exists_repair_trials (k : ℕ) (hk : 2000 ≤ k)
    (L : BranchLabels I (OuterField k) (InnerField k))
    (hbounded : ∀ B : Finset I, B.card ≤ 100 * k + 1217 →
      (firstRepairList L B k).card ≤ (10000 * k) * 2 ^ (40 * k) ∧
      (secondRepairList L B k).card ≤ (10000 * k) * 2 ^ k)
    (Y : Finset I) (hYlow : 100 * k + 17 ≤ Y.card) (hYup : Y.card ≤ 100 * k + 1217)
    (hgood : goodOuter L Y k) (a : OuterField k) (b : InnerField k)
    (hmiss : ¬evenWitness L Y (a, b)) :
    ∃ T : Finset (Finset I), ∃ p : ℝ,
      (∀ B ∈ T, B ⊆ Y ∧ B.card % 2 = 1 ∧ p ≤ repairWeight k L B (a, b)) ∧
      (2 : ℝ) ^ k ≤ p * T.card := by
  classical
  rcases source_classification k hk L Y hYlow hYup a b with he | hi | ho
  · exact False.elim (hmiss he)
  · obtain ⟨A, hAY, hAsize, hmarker⟩ := hi
    have hparams := inner_extension_parameters k Y.card A.card hYlow hAsize
    obtain ⟨T, hT, hcount⟩ := exists_many_odd_extensions A Y hAY (22 * k) hparams.1
    let p : ℝ := (2 * (10000 * k) * (2 : ℝ) ^ (40 * k))⁻¹
    refine ⟨T, p, ?_, ?_⟩
    · intro B hB
      obtain ⟨hAB, hBY, hBsize, hBodd⟩ := hT B hB
      have hBfirst : B.card ≤ 75 * k + 1 := hBsize.trans hparams.2
      have hBup : B.card ≤ 100 * k + 1217 := (Finset.card_le_card hBY).trans hYup
      have hc := firstRepairList_mem L B A k a b (goodOuter_mono L hBY hgood)
        hBodd hBfirst hAB hAsize hmarker
      refine ⟨hBY, hBodd, ?_⟩
      have hweight := twoListWeight_ge_left (0, 0) (firstRepairList L B k) (secondRepairList L B k)
        (a, b) hc ((10000 * k) * 2 ^ (40 * k)) (hbounded B hBup).1
      simpa only [repairWeight, p, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using hweight
    · have hc : (2 : ℕ) ^ (44 * k) ≤ 2 * T.card := by
        simpa only [show 2 * (22 * k) = 44 * k by omega] using hcount
      exact first_repair_expectation k T.card hk hc
  · obtain ⟨D, hDY, hDsize, hmarker⟩ := ho
    let C := subspaceSupport D
    have hparams := outer_extension_parameters k Y.card C.card hYlow hDsize
    obtain ⟨T, hT, hcount⟩ := exists_many_odd_extensions C Y hDY (4 * k) hparams.1
    let p : ℝ := (2 * (10000 * k) * (2 : ℝ) ^ k)⁻¹
    refine ⟨T, p, ?_, ?_⟩
    · intro B hB
      obtain ⟨hCB, hBY, _, hBodd⟩ := hT B hB
      have hBup : B.card ≤ 100 * k + 1217 := (Finset.card_le_card hBY).trans hYup
      have hc := secondRepairList_mem L B k a b (goodOuter_mono L hBY hgood)
        hBodd hBup D hCB hDsize hmarker
      refine ⟨hBY, hBodd, ?_⟩
      have hweight := twoListWeight_ge_right (0, 0) (firstRepairList L B k) (secondRepairList L B k)
        (a, b) hc ((10000 * k) * 2 ^ k) (hbounded B hBup).2
      simpa only [repairWeight, p, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using hweight
    · have hc : (2 : ℕ) ^ (8 * k) ≤ 2 * T.card := by
        simpa only [show 2 * (4 * k) = 8 * k by omega] using hcount
      exact second_repair_expectation k T.card hk hc

end Erdos624.Disproof
