-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/Coordinates.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Erdos624.Support
import Erdos624.Linear

namespace Erdos624.Disproof

open Finset Module

variable {I : Type*} [Fintype I] [DecidableEq I]

def indicatorVector (B : Finset I) : I → ZMod 2 :=
  fun i => if i ∈ B then 1 else 0

omit [Fintype I] in
theorem indicatorVector_ne_zero {B : Finset I} (hB : B.Nonempty) : indicatorVector B ≠ 0 := by
  obtain ⟨i, hi⟩ := hB
  intro h
  have heq := congrFun h i
  simp [indicatorVector, hi] at heq

theorem vectorSupport_indicatorVector (B : Finset I) :
    vectorSupport (indicatorVector B) = B := by
  ext i
  simp [vectorSupport, indicatorVector]

theorem indicatorVector_vectorSupport (v : I → ZMod 2) :
    indicatorVector (vectorSupport v) = v := by
  ext i
  rcases binary_eq_zero_or_one (v i) with h | h <;> simp [indicatorVector, vectorSupport, h]

def subsetVectorEquiv : Finset I ≃ (I → ZMod 2) where
  toFun := indicatorVector
  invFun := vectorSupport
  left_inv := vectorSupport_indicatorVector
  right_inv := indicatorVector_vectorSupport

/-- Coordinates on a subset extend by zero to the common ambient space. -/
def extendByZero (B : Finset I) : (B → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2) where
  toFun v i := if h : i ∈ B then v ⟨i, h⟩ else 0
  map_add' v w := by
    ext i
    by_cases hi : i ∈ B <;> simp [hi]
  map_smul' a v := by
    ext i
    by_cases hi : i ∈ B <;> simp [hi]

omit [Fintype I] in
theorem extendByZero_injective (B : Finset I) : Function.Injective (extendByZero B) := by
  intro v w hvw
  ext i
  have h := congrFun hvw i.val
  simpa [extendByZero, i.property] using h

theorem support_extendByZero (B : Finset I) (v : B → ZMod 2) :
    vectorSupport (extendByZero B v) =
      (vectorSupport v).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext i
  simp only [mem_vectorSupport, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · intro hi
    by_cases hB : i ∈ B
    · exact ⟨⟨i, hB⟩, by simpa [extendByZero, hB] using hi, rfl⟩
    · exact False.elim (hi (by simp [extendByZero, hB]))
  · rintro ⟨j, hj, rfl⟩
    simpa [extendByZero, j.property] using hj

theorem card_support_extendByZero (B : Finset I) (v : B → ZMod 2) :
    (vectorSupport (extendByZero B v)).card = (vectorSupport v).card := by
  rw [support_extendByZero, Finset.card_map]

theorem subspaceSupport_map_extendByZero (B : Finset I)
    (D : Submodule (ZMod 2) (B → ZMod 2)) :
    subspaceSupport (D.map (extendByZero B)) =
      (subspaceSupport D).map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext i
  simp only [mem_subspaceSupport, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨v, hv, hvi⟩
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hv
    have hs : i ∈ vectorSupport (extendByZero B w) := mem_vectorSupport.mpr hvi
    rw [support_extendByZero] at hs
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hs
    exact ⟨j, ⟨w, hw, mem_vectorSupport.mp hj⟩, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨w, hw, hwi⟩ := hj
    exact ⟨extendByZero B w, Submodule.mem_map.mpr ⟨w, hw, rfl⟩,
      by simpa [extendByZero, j.property] using hwi⟩

theorem card_subspaceSupport_map_extendByZero (B : Finset I)
    (D : Submodule (ZMod 2) (B → ZMod 2)) :
    (subspaceSupport (D.map (extendByZero B))).card = (subspaceSupport D).card := by
  rw [subspaceSupport_map_extendByZero, Finset.card_map]

omit [Fintype I] in
theorem finrank_map_extendByZero (B : Finset I) (D : Submodule (ZMod 2) (B → ZMod 2)) :
    finrank (ZMod 2) (D.map (extendByZero B)) = finrank (ZMod 2) D :=
  (Submodule.equivMapOfInjective (extendByZero B) (extendByZero_injective B) D).finrank_eq.symm

def coordinateSpace (B : Finset I) : Submodule (ZMod 2) (I → ZMod 2) :=
  LinearMap.range (extendByZero B)

omit [Fintype I] in
theorem coordinateSpace_finrank (B : Finset I) :
    finrank (ZMod 2) (coordinateSpace B) = B.card := by
  rw [coordinateSpace, LinearMap.finrank_range_of_inj (extendByZero_injective B)]
  simp

theorem mem_coordinateSpace_iff {B : Finset I} {v : I → ZMod 2} :
    v ∈ coordinateSpace B ↔ vectorSupport v ⊆ B := by
  constructor
  · rintro ⟨w, rfl⟩ i hi
    have hne : extendByZero B w i ≠ 0 := (Finset.mem_filter.mp hi).2
    by_contra hnot
    apply hne
    simp [extendByZero, hnot]
  · intro hv
    refine ⟨(fun i : B => v i.val), ?_⟩
    ext i
    by_cases hi : i ∈ B
    · simp [extendByZero, hi]
    · have hzero : v i = 0 := by
        by_contra hne
        exact hi (hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
      simp [extendByZero, hi, hzero]

theorem coordinateSpace_mono {B C : Finset I} (hBC : B ⊆ C) :
    coordinateSpace B ≤ coordinateSpace C := by
  intro v hv
  exact mem_coordinateSpace_iff.mpr ((mem_coordinateSpace_iff.mp hv).trans hBC)

theorem subspaceSupport_subset_of_le_coordinateSpace {K : Submodule (ZMod 2) (I → ZMod 2)}
    {B : Finset I} (hKB : K ≤ coordinateSpace B) : subspaceSupport K ⊆ B := by
  classical
  intro i hi
  obtain ⟨v, hv, hvi⟩ := mem_subspaceSupport.mp hi
  exact mem_coordinateSpace_iff.mp (hKB hv) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩)

theorem le_coordinateSpace_iff {K : Submodule (ZMod 2) (I → ZMod 2)} {B : Finset I} :
    K ≤ coordinateSpace B ↔ subspaceSupport K ⊆ B := by
  constructor
  · exact subspaceSupport_subset_of_le_coordinateSpace
  · intro h v hv
    apply mem_coordinateSpace_iff.mpr
    intro i hi
    exact h (mem_subspaceSupport.mpr ⟨v, hv, mem_vectorSupport.mp hi⟩)

noncomputable def parityMap : (I → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  labelMap (fun _ : I => 1)

omit [DecidableEq I] in
theorem parityMap_apply (v : I → ZMod 2) : parityMap v = ∑ i, v i := by
  simp [parityMap, labelMap_apply, smul_eq_mul]

theorem parityMap_indicatorVector (B : Finset I) :
    parityMap (indicatorVector B) = (B.card : ZMod 2) := by
  simp [parityMap_apply, indicatorVector]

theorem parityMap_eq_card_support (v : I → ZMod 2) :
    parityMap v = ((vectorSupport v).card : ZMod 2) := by
  rw [← indicatorVector_vectorSupport v, parityMap_indicatorVector]
  rw [vectorSupport_indicatorVector]

theorem parityMap_eq_zero_iff (v : I → ZMod 2) :
    parityMap v = 0 ↔ (vectorSupport v).card % 2 = 0 := by
  rw [parityMap_eq_card_support, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

theorem supported_three_constraints_dimension
    {A C : Type*} [AddCommGroup A] [Module (ZMod 2) A] [FiniteDimensional (ZMod 2) A]
    [AddCommGroup C] [Module (ZMod 2) C] [FiniteDimensional (ZMod 2) C]
    (B : Finset I) (outer : (I → ZMod 2) →ₗ[ZMod 2] A)
    (inner : (I → ZMod 2) →ₗ[ZMod 2] C) :
    B.card ≤ finrank (ZMod 2)
      (coordinateSpace B ⊓ LinearMap.ker (parityMap.prod (outer.prod inner)) :
        Submodule (ZMod 2) (I → ZMod 2)) +
      1 + finrank (ZMod 2) A + finrank (ZMod 2) C := by
  have h := finrank_le_inf_ker_add (coordinateSpace B) (parityMap.prod (outer.prod inner))
  simpa only [coordinateSpace_finrank, Module.finrank_prod, Module.finrank_self, Nat.add_assoc,
    Nat.add_comm, Nat.add_left_comm] using h

end Erdos624.Disproof
