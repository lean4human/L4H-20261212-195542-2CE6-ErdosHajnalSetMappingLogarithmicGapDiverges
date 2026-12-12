-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/GroupProbabilities.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Erdos624.RatioCounting
import Erdos624.RareEvents

namespace Erdos624.Disproof

open Finset

variable {I F G : Type*} [Fintype I] [DecidableEq I]
  [Field F] [Field G] [Algebra (ZMod 2) F] [Algebra (ZMod 2) G]

noncomputable def firstMaskRequests
    (outer : (I → ZMod 2) →ₗ[ZMod 2] F × F) (B : Finset I) (k : ℕ) (a : F) :
    Finset (Finset I) := by
  classical
  exact B.powerset.filter fun A => A.Nonempty ∧ A.card % 2 = 0 ∧ A.card ≤ 53 * k ∧
    (outer (indicatorVector A)).1 = a * (outer (indicatorVector A)).2

noncomputable def firstGroupEvent [Fintype ((I → ZMod 2) →ₗ[ZMod 2] G × G)]
    (outer : (I → ZMod 2) →ₗ[ZMod 2] F × F) (B : Finset I) (k : ℕ) (a : F) :
    Finset ((I → ZMod 2) →ₗ[ZMod 2] G × G) := by
  classical
  exact Finset.univ.filter fun inner =>
    ∃ A ∈ firstMaskRequests outer B k a, inner (indicatorVector A) = 0

theorem firstGroupEvent_weight_le [Fintype G] [Fintype ((I → ZMod 2) →ₗ[ZMod 2] G × G)]
    (outer : (I → ZMod 2) →ₗ[ZMod 2] F × F) (B : Finset I) (k : ℕ) (a : F) :
    ∑ inner ∈ firstGroupEvent (G := G) outer B k a,
      uniformWeight ((I → ZMod 2) →ₗ[ZMod 2] G × G) inner ≤
      ((firstMaskRequests outer B k a).card : ℝ) * (Fintype.card (G × G) : ℝ)⁻¹ := by
  classical
  let vectors := (firstMaskRequests outer B k a).image indicatorVector
  have hnonzero : ∀ v ∈ vectors, v ≠ 0 := by
    intro v hv
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hv
    exact indicatorVector_ne_zero (Finset.mem_filter.mp hA).2.1
  have hcover : ∀ inner ∈ firstGroupEvent (G := G) outer B k a,
      ∃ v ∈ vectors, inner v = 0 := by
    intro inner hinner
    obtain ⟨_, A, hA, hzero⟩ := Finset.mem_filter.mp hinner
    exact ⟨indicatorVector A, Finset.mem_image.mpr ⟨A, hA, rfl⟩, hzero⟩
  have h := linear_vanishing_union_bound (F := ZMod 2) vectors hnonzero
    (firstGroupEvent (G := G) outer B k a) hcover
  apply h.trans
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_image_le)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

omit [Fintype I] in
theorem firstRepairGroups_mem_iff [Fintype F] [Fintype G]
    [Fintype ((I → ZMod 2) →ₗ[ZMod 2] G × G)]
    (outer : (I → ZMod 2) →ₗ[ZMod 2] F × F)
    (inner : F → (I → ZMod 2) →ₗ[ZMod 2] G × G) (B : Finset I) (k : ℕ) (a : F) :
    a ∈ firstRepairGroups (labelsFromPairs outer inner) B k ↔ inner a ∈ firstGroupEvent outer B k a := by
  classical
  simp only [firstRepairGroups, firstGroupEvent, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨A, hAB, hsize, hne, heven, houter, hU, hV⟩
    refine ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAB, hne, heven, hsize, houter⟩, ?_⟩
    exact Prod.ext hU hV
  · rintro ⟨A, hA, hzero⟩
    obtain ⟨hAB, hne, heven, hsize, houter⟩ := Finset.mem_filter.mp hA
    refine ⟨A, Finset.mem_powerset.mp hAB, hsize, hne, heven, houter, ?_, ?_⟩
    · exact congrArg Prod.fst hzero
    · exact congrArg Prod.snd hzero

omit [Fintype I] in
theorem firstRepairGroups_count [Fintype F] [Fintype G]
    [Fintype ((I → ZMod 2) →ₗ[ZMod 2] G × G)]
    [DecidableEq ((I → ZMod 2) →ₗ[ZMod 2] G × G)]
    (outer : (I → ZMod 2) →ₗ[ZMod 2] F × F)
    (inner : F → (I → ZMod 2) →ₗ[ZMod 2] G × G) (B : Finset I) (k : ℕ) :
    (firstRepairGroups (labelsFromPairs outer inner) B k).card =
      appearanceCount (fun a => firstGroupEvent (G := G) outer B k a) inner := by
  classical
  unfold appearanceCount
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact firstRepairGroups_mem_iff outer inner B k a

end Erdos624.Disproof
