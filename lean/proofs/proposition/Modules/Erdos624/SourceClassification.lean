-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/SourceClassification.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Erdos624.RepairLists
import Erdos624.Fields
import Erdos624.Parameters

namespace Erdos624.Disproof

open Module Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

def evenWitness {F G : Type*} [Field F] [Field G] [Algebra (ZMod 2) F] [Algebra (ZMod 2) G]
    (L : BranchLabels I F G) (Y : Finset I) (c : F × G) : Prop :=
  ∃ A ⊆ Y, A.card % 2 = 0 ∧ L.ratioColour (indicatorVector A) = c

/-- Local source vectors give global masks and subspaces with the required support bounds. -/
theorem source_classification (k : ℕ) (hk : 2000 ≤ k)
    (L : BranchLabels I (OuterField k) (InnerField k)) (Y : Finset I)
    (hYlow : 100 * k + 17 ≤ Y.card) (hYup : Y.card ≤ 100 * k + 1217)
    (a : OuterField k) (b : InnerField k) :
    evenWitness L Y (a, b) ∨
      (∃ A ⊆ Y, A.card ≤ 53 * k ∧ innerMarker L a A) ∨
      (∃ D : Submodule (ZMod 2) (I → ZMod 2),
        subspaceSupport D ⊆ Y ∧ (subspaceSupport D).card ≤ 91 * k ∧ outerMarker L a b D) := by
  classical
  let L' := L.restrict Y
  have hkpos : 0 < k := by omega
  have hdim : 1 + finrank (ZMod 2) (OuterField k) + finrank (ZMod 2) (InnerField k) + 16 ≤
      Fintype.card Y := by
    rw [outerField_finrank k hkpos, innerField_finrank k hkpos, Fintype.card_coe]
    omega
  rcases L'.classification a b hdim with he | hi | ho
  · obtain ⟨w, hw, hcolour⟩ := he
    let A := vectorSupport (extendByZero Y w)
    have hAY : A ⊆ Y := mem_coordinateSpace_iff.mp ⟨w, rfl⟩
    have hconstraints := (L'.mem_constraintKernel a b w).mp hw
    have hparity : A.card % 2 = 0 := by
      dsimp [A]
      rw [card_support_extendByZero]
      exact (parityMap_eq_zero_iff w).mp hconstraints.1
    refine Or.inl ⟨A, hAY, hparity, ?_⟩
    dsimp [A]
    rw [indicatorVector_vectorSupport, ← L.ratioColour_restrict Y w]
    exact hcolour
  · obtain ⟨w, hw, hwne, hV, hsize⟩ := hi
    let v := extendByZero Y w
    let A := vectorSupport v
    have hvne : v ≠ 0 := by
      intro h
      apply hwne
      apply extendByZero_injective Y
      simpa [v] using h
    have hAY : A ⊆ Y := mem_coordinateSpace_iff.mp ⟨w, rfl⟩
    have hconstraints := (L'.mem_constraintKernel a b w).mp hw
    have hparity : A.card % 2 = 0 := by
      dsimp [A, v]
      rw [card_support_extendByZero]
      exact (parityMap_eq_zero_iff w).mp hconstraints.1
    have hAsize : A.card ≤ 53 * k := by
      apply inner_marker_size k Y.card A.card hk hYup
      simpa only [A, v, card_support_extendByZero, Fintype.card_coe] using hsize
    refine Or.inr (Or.inl ⟨A, hAY, hAsize, ?_⟩)
    refine ⟨(vectorSupport_nonempty_iff v).mpr hvne, hparity, ?_, ?_, ?_⟩
    · dsimp [A]
      rw [indicatorVector_vectorSupport]
      exact hconstraints.2.1
    · dsimp [A]
      rw [indicatorVector_vectorSupport]
      have hU := hconstraints.2.2
      rw [hV, mul_zero] at hU
      exact hU
    · dsimp [A]
      rw [indicatorVector_vectorSupport]
      exact hV
  · obtain ⟨D₀, hDker, hDdim, hDsmall, hDzero, w, hw, hV⟩ := ho
    let D := D₀.map (extendByZero Y)
    have hDY : subspaceSupport D ⊆ Y := by
      apply subspaceSupport_subset_of_le_coordinateSpace
      rintro v ⟨z, _, rfl⟩
      exact ⟨z, rfl⟩
    have hDsize : (subspaceSupport D).card ≤ 91 * k := by
      apply outer_marker_size k Y.card (subspaceSupport D).card hk hYup
      simpa only [D, card_subspaceSupport_map_extendByZero, Fintype.card_coe] using hDsmall
    refine Or.inr (Or.inr ⟨D, hDY, hDsize, ?_⟩)
    refine ⟨?_, ?_, extendByZero Y w, Submodule.mem_map.mpr ⟨w, hw, rfl⟩, hV⟩
    · rw [finrank_map_extendByZero]
      exact hDdim
    · rintro v ⟨z, hz, rfl⟩
      have hconstraints := (L'.mem_constraintKernel a b z).mp (hDker hz)
      exact ⟨(hDzero z hz).1, (hDzero z hz).2, hconstraints.2.2⟩

end Erdos624.Disproof
