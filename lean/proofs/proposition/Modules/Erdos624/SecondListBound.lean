-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/SecondListBound.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Erdos624.FirstListBound

namespace Erdos624.Disproof

open Finset Module

variable {I G : Type*} [Fintype I] [DecidableEq I]
  [Field G] [Fintype G] [Algebra (ZMod 2) G]
  [Fintype ((I → ZMod 2) →ₗ[ZMod 2] G × G)]

noncomputable def secondGroupEvent (K : Submodule (ZMod 2) (I → ZMod 2)) :
    Finset ((I → ZMod 2) →ₗ[ZMod 2] G × G) := by
  classical
  exact Finset.univ.filter fun inner =>
    ∃ D : Submodule (ZMod 2) (I → ZMod 2), D ≤ K ∧ finrank (ZMod 2) D = 3 ∧
      ∃ b : G, pairDifferenceRestriction D b inner = 0

theorem secondGroupEvent_weight_le (K : Submodule (ZMod 2) (I → ZMod 2)) (k : ℕ)
    (hK : finrank (ZMod 2) K ≤ k) :
    ∑ inner ∈ secondGroupEvent (G := G) K, uniformWeight ((I → ZMod 2) →ₗ[ZMod 2] G × G) inner ≤
      ((2 ^ (3 * k) * Fintype.card G : ℕ) : ℝ) * ((2 : ℝ) ^ (3 * finrank (ZMod 2) G))⁻¹ := by
  classical
  let S := {D : Submodule (ZMod 2) (I → ZMod 2) // D ≤ K ∧ finrank (ZMod 2) D = 3}
  let : Fintype K := Fintype.ofFinite K
  let : Fintype S := Fintype.ofInjective (containedSubspaceCode K 3) (containedSubspaceCode_injective K 3)
  let bad (r : S × G) : Finset ((I → ZMod 2) →ₗ[ZMod 2] G × G) :=
    Finset.univ.filter fun inner => pairDifferenceRestriction r.1.val r.2 inner = 0
  have hcover : ∀ inner ∈ secondGroupEvent (G := G) K, ∃ r : S × G, inner ∈ bad r := by
    intro inner hinner
    obtain ⟨_, D, hDK, hDdim, b, hzero⟩ := Finset.mem_filter.mp hinner
    exact ⟨(⟨D, hDK, hDdim⟩, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzero⟩⟩
  have hfiber (r : S × G) : (∑ inner ∈ bad r,
      uniformWeight ((I → ZMod 2) →ₗ[ZMod 2] G × G) inner) =
      ((2 : ℝ) ^ (3 * finrank (ZMod 2) G))⁻¹ := by
    let : Fintype r.1.val := Fintype.ofFinite r.1.val
    let : Fintype (r.1.val →ₗ[ZMod 2] G) :=
      Fintype.ofInjective (fun f : r.1.val →ₗ[ZMod 2] G => (f : r.1.val → G)) DFunLike.coe_injective
    change (∑ inner ∈ Finset.univ.filter (fun inner => pairDifferenceRestriction r.1.val r.2 inner = 0),
      uniformWeight ((I → ZMod 2) →ₗ[ZMod 2] G × G) inner) = _
    rw [pairDifferenceRestriction_zero_weight (I := I) (G := G) r.1.val r.2,
      binary_linear_map_card (V := r.1.val) (W := G), r.1.property.2,
      Nat.cast_pow, Nat.cast_ofNat]
  have hKcard : Fintype.card K ≤ 2 ^ k := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2)]
    simpa using Nat.pow_le_pow_right (n := 2) (by decide) hK
  have hScard : Fintype.card S ≤ 2 ^ (3 * k) := by
    have h := card_contained_subspaces K 3
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    calc
      Fintype.card S ≤ Fintype.card K ^ 3 := h
      _ ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left hKcard 3
      _ = 2 ^ (3 * k) := by rw [← pow_mul, Nat.mul_comm]
  have h := weighted_union_bound (uniformWeight ((I → ZMod 2) →ₗ[ZMod 2] G × G))
    (uniformWeight_nonneg _) (secondGroupEvent (G := G) K) bad hcover
  have hsum : (∑ r : S × G, ∑ inner ∈ bad r,
      uniformWeight ((I → ZMod 2) →ₗ[ZMod 2] G × G) inner) =
      (Fintype.card (S × G) : ℝ) * ((2 : ℝ) ^ (3 * finrank (ZMod 2) G))⁻¹ := by
    simp_rw [hfiber]
    simp
  apply (h.trans_eq hsum).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (show Fintype.card (S × G) ≤ 2 ^ (3 * k) * Fintype.card G by
    simpa only [Fintype.card_prod] using Nat.mul_le_mul_right (Fintype.card G) hScard)

theorem secondRepairList_mem_event {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (outer : (I → ZMod 2) →ₗ[ZMod 2] F × F)
    (inner : F → (I → ZMod 2) →ₗ[ZMod 2] G × G) (B : Finset I) (k : ℕ) (a : F) (b : G)
    (hc : (a, b) ∈ secondRepairList (labelsFromPairs outer inner) B k) :
    inner a ∈ secondGroupEvent
      (coordinateSpace B ⊓ LinearMap.ker outer : Submodule (ZMod 2) (I → ZMod 2)) := by
  classical
  unfold secondRepairList at hc
  split at hc
  · obtain ⟨_, D, hDB, _, hDdim, heq, _⟩ := Finset.mem_filter.mp hc
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, D, ?_, hDdim, b, ?_⟩
    · intro v hv
      have hcoords := le_coordinateSpace_iff.mpr hDB hv
      have houter := heq v hv
      exact ⟨hcoords, Prod.ext houter.1 houter.2.1⟩
    · ext v
      have hinner := (heq v.val v.property).2.2
      simpa [pairDifferenceRestriction, pairDifference, labelsFromPairs, sub_eq_zero] using hinner
  · simp at hc

theorem secondRepairList_groups_count {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    [DecidableEq F] [DecidableEq ((I → ZMod 2) →ₗ[ZMod 2] G × G)]
    (outer : (I → ZMod 2) →ₗ[ZMod 2] F × F)
    (inner : F → (I → ZMod 2) →ₗ[ZMod 2] G × G) (B : Finset I) (k : ℕ) :
    ((secondRepairList (labelsFromPairs outer inner) B k).image Prod.fst).card ≤
      appearanceCount (fun _a : F => secondGroupEvent (G := G)
        (coordinateSpace B ⊓ LinearMap.ker outer : Submodule (ZMod 2) (I → ZMod 2))) inner := by
  classical
  apply Finset.card_le_card
  intro a ha
  obtain ⟨⟨a', b⟩, hc, rfl⟩ := Finset.mem_image.mp ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, secondRepairList_mem_event outer inner B k a' b hc⟩

end Erdos624.Disproof
