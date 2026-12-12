-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/SpecializedBounds.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Erdos624.SecondListBound
import Erdos624.KernelBounds
import Erdos624.Fields
import Erdos624.Parameters

namespace Erdos624.Disproof

open Finset Module

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem innerPair_card (k : ℕ) (hk : 0 < k) :
    Fintype.card (InnerField k × InnerField k) = 2 ^ (80 * k) := by
  rw [Fintype.card_prod, innerField_card k hk, ← pow_add]
  congr 1
  omega

theorem outerPair_finrank (k : ℕ) (hk : 0 < k) :
    finrank (ZMod 2) (OuterField k × OuterField k) = 120 * k := by
  rw [Module.finrank_prod, outerField_finrank k hk]
  omega

theorem first_group_sum_small (k : ℕ) (hk : 2000 ≤ k)
    [Fintype ((I → ZMod 2) →ₗ[ZMod 2] InnerField k × InnerField k)]
    (outer : (I → ZMod 2) →ₗ[ZMod 2] OuterField k × OuterField k) (B : Finset I)
    (hB : B.card ≤ 75 * k + 1)
    (hgood : finrank (ZMod 2)
      (coordinateSpace B ⊓ LinearMap.ker outer : Submodule (ZMod 2) (I → ZMod 2)) ≤ k) :
    ∑ a : OuterField k, ∑ inner ∈ firstGroupEvent (G := InnerField k) outer B k a,
      uniformWeight ((I → ZMod 2) →ₗ[ZMod 2] InnerField k × InnerField k) inner ≤
      ((2 : ℝ) ^ (3 * k))⁻¹ := by
  have hkpos : 0 < k := by omega
  have h := sum_firstGroupEvent_weight_le (G := InnerField k) outer B k hgood
  rw [outerField_card k hkpos, innerPair_card k hkpos] at h
  apply h.trans
  simpa only [Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv] using
    first_group_real_bound k B.card (by omega) hB

theorem second_group_sum_small (k : ℕ) (hk : 2000 ≤ k)
    [Fintype ((I → ZMod 2) →ₗ[ZMod 2] InnerField k × InnerField k)]
    (K : Submodule (ZMod 2) (I → ZMod 2)) (hK : finrank (ZMod 2) K ≤ k) :
    ∑ _a : OuterField k, ∑ inner ∈ secondGroupEvent (G := InnerField k) K,
      uniformWeight ((I → ZMod 2) →ₗ[ZMod 2] InnerField k × InnerField k) inner ≤
      ((2 : ℝ) ^ (3 * k))⁻¹ := by
  have hkpos : 0 < k := by omega
  have h := secondGroupEvent_weight_le (G := InnerField k) K k hK
  rw [innerField_card k hkpos, innerField_finrank k hkpos] at h
  have he : 3 * (40 * k) = 120 * k := by omega
  rw [he] at h
  calc
    ∑ _a : OuterField k, ∑ inner ∈ secondGroupEvent (G := InnerField k) K,
        uniformWeight ((I → ZMod 2) →ₗ[ZMod 2] InnerField k × InnerField k) inner ≤
        (Fintype.card (OuterField k) : ℝ) *
          (((2 ^ (3 * k) * 2 ^ (40 * k) : ℕ) : ℝ) * ((2 : ℝ) ^ (120 * k))⁻¹) := by
      simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] using
        (Finset.sum_le_sum (fun (_a : OuterField k) (_ : _a ∈ Finset.univ) => h))
    _ = ((((2 ^ (60 * k) * 2 ^ (3 * k)) * 2 ^ (40 * k) : ℕ) : ℝ) /
        (2 : ℝ) ^ (120 * k)) := by
      rw [outerField_card k hkpos, div_eq_mul_inv]
      push_cast
      ring
    _ ≤ ((2 : ℝ) ^ (3 * k))⁻¹ := second_group_real_bound k

theorem bad_source_small (k : ℕ) (hk : 2000 ≤ k)
    [Fintype ((I → ZMod 2) →ₗ[ZMod 2] OuterField k × OuterField k)]
    (B : Finset I) (hB : B.card ≤ 100 * k + 1217) :
    ∑ outer ∈ mapsWithLargeRestrictedKernel (W := OuterField k × OuterField k)
        (coordinateSpace B) (k + 1),
      uniformWeight ((I → ZMod 2) →ₗ[ZMod 2] OuterField k × OuterField k) outer ≤
      ((2 : ℝ) ^ (10 * k * k))⁻¹ := by
  have h := large_restricted_kernel_weight_bound (W := OuterField k × OuterField k)
    (coordinateSpace B) (k + 1)
  rw [coordinateSpace_finrank, outerPair_finrank k (by omega)] at h
  exact h.trans (bad_branch_real_bound k B.card hk hB)

end Erdos624.Disproof
