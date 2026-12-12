-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/FirstListBound.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Erdos624.GroupProbabilities

namespace Erdos624.Disproof

open Finset Module

variable {I F : Type*} [Fintype I] [DecidableEq I]
  [Field F] [Fintype F] [Algebra (ZMod 2) F]

/-- The outer equations bound the total number of possible first-marker requests. -/
theorem sum_firstMaskRequests_card_le
    (outer : (I → ZMod 2) →ₗ[ZMod 2] F × F) (B : Finset I) (k : ℕ)
    (hgood : finrank (ZMod 2)
      (coordinateSpace B ⊓ LinearMap.ker outer : Submodule (ZMod 2) (I → ZMod 2)) ≤ k) :
    ∑ a : F, (firstMaskRequests outer B k a).card ≤
      2 ^ B.card + Fintype.card F * 2 ^ k := by
  classical
  let W := coordinateSpace B
  let Z := (coordinateSpace B ⊓ LinearMap.ker outer : Submodule (ZMod 2) (I → ZMod 2))
  let : Fintype W := Fintype.ofFinite W
  let : Fintype Z := Fintype.ofFinite Z
  let S (a : F) : Finset W := Finset.univ.filter fun v => (outer v).1 = a * (outer v).2
  have hrequests (a : F) : (firstMaskRequests outer B k a).card ≤ (S a).card := by
    let g (A : firstMaskRequests outer B k a) : S a :=
      ⟨⟨indicatorVector A.val, mem_coordinateSpace_iff.mpr (by
        rw [vectorSupport_indicatorVector]
        exact Finset.mem_powerset.mp (Finset.mem_filter.mp A.property).1)⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp A.property).2.2.2.2⟩⟩
    have hg : Function.Injective g := by
      intro A A' hAA
      apply Subtype.ext
      have hv := congrArg (fun v : S a => ((v.val : W).val)) hAA
      have hs := congrArg vectorSupport hv
      simpa only [g, vectorSupport_indicatorVector] using hs
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hg
  let C : Finset W := Finset.univ.filter fun v => (outer v).1 = 0 ∧ (outer v).2 = 0
  have hcommon : C.card ≤ Fintype.card Z := by
    let j (v : C) : Z :=
      ⟨(v.val : W).val, (v.val : W).property,
        Prod.ext (Finset.mem_filter.mp v.property).2.1 (Finset.mem_filter.mp v.property).2.2⟩
    have hj : Function.Injective j := by
      intro v w hvw
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : Z => z.val) hvw
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective j hj
  have hZcard : Fintype.card Z ≤ 2 ^ k := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2)]
    simpa using Nat.pow_le_pow_right (n := 2) (by decide) hgood
  have hWcard : Fintype.card W = 2 ^ B.card := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), coordinateSpace_finrank]
    norm_num
  calc
    ∑ a : F, (firstMaskRequests outer B k a).card ≤ ∑ a : F, (S a).card :=
      Finset.sum_le_sum fun a _ => hrequests a
    _ ≤ Fintype.card W + Fintype.card F * C.card :=
      ratio_group_count_bound (fun v : W => (outer v).1) (fun v : W => (outer v).2)
    _ ≤ 2 ^ B.card + Fintype.card F * 2 ^ k := by
      rw [hWcard]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hcommon.trans hZcard)) _

theorem sum_firstGroupEvent_weight_le
    {G : Type*} [Field G] [Fintype G] [Algebra (ZMod 2) G]
    [Fintype ((I → ZMod 2) →ₗ[ZMod 2] G × G)]
    (outer : (I → ZMod 2) →ₗ[ZMod 2] F × F) (B : Finset I) (k : ℕ)
    (hgood : finrank (ZMod 2)
      (coordinateSpace B ⊓ LinearMap.ker outer : Submodule (ZMod 2) (I → ZMod 2)) ≤ k) :
    ∑ a : F, ∑ inner ∈ firstGroupEvent (G := G) outer B k a,
      uniformWeight ((I → ZMod 2) →ₗ[ZMod 2] G × G) inner ≤
      ((2 ^ B.card + Fintype.card F * 2 ^ k : ℕ) : ℝ) * (Fintype.card (G × G) : ℝ)⁻¹ := by
  calc
    ∑ a : F, ∑ inner ∈ firstGroupEvent (G := G) outer B k a,
        uniformWeight ((I → ZMod 2) →ₗ[ZMod 2] G × G) inner ≤
        ∑ a : F, ((firstMaskRequests outer B k a).card : ℝ) * (Fintype.card (G × G) : ℝ)⁻¹ :=
      Finset.sum_le_sum fun a _ => firstGroupEvent_weight_le outer B k a
    _ = ((∑ a : F, (firstMaskRequests outer B k a).card : ℕ) : ℝ) *
        (Fintype.card (G × G) : ℝ)⁻¹ := by rw [Nat.cast_sum, Finset.sum_mul]
    _ ≤ ((2 ^ B.card + Fintype.card F * 2 ^ k : ℕ) : ℝ) * (Fintype.card (G × G) : ℝ)⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast sum_firstMaskRequests_card_le outer B k hgood

end Erdos624.Disproof
