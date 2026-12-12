-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/RepairSystems.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Erdos624.TrialFamilies
import Erdos624.RepairSelection
import Erdos624.SourceCounts

namespace Erdos624.Disproof

open Finset Module

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def branchColour (k : ℕ) (L : BranchLabels I (OuterField k) (InnerField k))
    (choice : Finset I → OuterField k × InnerField k) (B : Finset I) : OuterField k × InnerField k :=
  if B.card % 2 = 0 then L.ratioColour (indicatorVector B) else choice B

/-- The odd-mask assignment can serve every good source and every color simultaneously. -/
theorem exists_covering_branch (k : ℕ) (hk : 2000 ≤ k)
    (hcard : Fintype.card I = 2 ^ (100 * k))
    (L : BranchLabels I (OuterField k) (InnerField k))
    (hbounded : ∀ B : Finset I, B.card ≤ 100 * k + 1217 →
      (firstRepairList L B k).card ≤ (10000 * k) * 2 ^ (40 * k) ∧
      (secondRepairList L B k).card ≤ (10000 * k) * 2 ^ k) :
    ∃ f : Finset I → OuterField k × InnerField k,
      ∀ Y : Finset I, 100 * k + 17 ≤ Y.card → Y.card ≤ 100 * k + 1217 →
        goodOuter L Y k → ∀ c, ∃ A ⊆ Y, f A = c := by
  classical
  let H := 100 * k + 1217
  let sources := smallMasks (I := I) H
  let Full := sources × (OuterField k × InnerField k)
  let R := {r : Full // 100 * k + 17 ≤ r.1.val.card ∧
    goodOuter L r.1.val k ∧ ¬evenWitness L r.1.val r.2}
  have hcount : Fintype.card R ≤ sources.card * Fintype.card (OuterField k × InnerField k) := by
    have h := Fintype.card_le_of_injective (fun r : R => r.val) Subtype.val_injective
    simpa only [Full, Fintype.card_prod, Fintype.card_coe] using h
  have hsources : sources.card ≤ (H + 1) * (Fintype.card I) ^ H :=
    smallMasks_card_le H (by rw [hcard]; positivity)
  have hcount' : Fintype.card R ≤ (100 * k + 1218) *
      ((2 : ℕ) ^ (100 * k)) ^ (100 * k + 1217) * 2 ^ (100 * k) := by
    apply hcount.trans
    rw [palette_card k (by omega)]
    simpa only [H, hcard, Nat.add_assoc] using Nat.mul_le_mul_right (2 ^ (100 * k)) hsources
  have hbudget : (Fintype.card R : ℝ) * Real.exp (-(2 : ℝ) ^ k) < 1 :=
    repair_union_budget k (Fintype.card R) hk (repair_request_count_bound k (Fintype.card R) hk hcount')
  have hrequest (r : R) : ∃ T : Finset (Finset I), ∃ p : ℝ,
      (∀ B ∈ T, B ⊆ r.val.1.val ∧ B.card % 2 = 1 ∧ p ≤ repairWeight k L B r.val.2) ∧
      (2 : ℝ) ^ k ≤ p * T.card := by
    have hYup : r.val.1.val.card ≤ 100 * k + 1217 := (mem_smallMasks H r.val.1.val).mp r.val.1.property
    exact exists_repair_trials k hk L hbounded r.val.1.val r.property.1 hYup r.property.2.1
      r.val.2.1 r.val.2.2 r.property.2.2
  let trials (r : R) := Classical.choose (hrequest r)
  let p (r : R) := Classical.choose (Classical.choose_spec (hrequest r))
  have hspec (r : R) := Classical.choose_spec (Classical.choose_spec (hrequest r))
  obtain ⟨choice, hchoice⟩ := exists_hitting_assignment (repairWeight k L)
    (repairWeight_nonneg k L) (repairWeight_total k L) trials (fun r : R => r.val.2) p
    ((2 : ℝ) ^ k) (by positivity) (fun r B hB => ((hspec r).1 B hB).2.2)
    (fun r => (hspec r).2) hbudget
  refine ⟨branchColour k L choice, ?_⟩
  intro Y hYlow hYup hgood c
  by_cases heven : evenWitness L Y c
  · obtain ⟨A, hAY, hAeven, hAc⟩ := heven
    exact ⟨A, hAY, by simpa only [branchColour, hAeven, ↓reduceIte] using hAc⟩
  · let Y' : sources := ⟨Y, (mem_smallMasks H Y).mpr hYup⟩
    let r : R := ⟨(Y', c), hYlow, hgood, heven⟩
    obtain ⟨B, hB, hBc⟩ := hchoice r
    have hproperties := (hspec r).1 B hB
    have hodd : B.card % 2 ≠ 0 := by have := hproperties.2.1; omega
    exact ⟨B, hproperties.1, by simpa only [branchColour, hodd, ↓reduceIte] using hBc⟩

end Erdos624.Disproof
