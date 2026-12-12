-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/Support.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace Erdos624.Disproof

open Finset

theorem binary_ne_zero_iff_eq_one (z : ZMod 2) : z ≠ 0 ↔ z = 1 := by
  classical
  fin_cases z
  · change (0 : ZMod 2) ≠ 0 ↔ (0 : ZMod 2) = 1
    simp
  · change (1 : ZMod 2) ≠ 0 ↔ (1 : ZMod 2) = 1
    simp

theorem binary_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  by_cases hz : z = 0
  · exact Or.inl hz
  · exact Or.inr ((binary_ne_zero_iff_eq_one z).mp hz)

section CoordinateCount

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Each binary linear coordinate is active on at most half the vectors. -/
theorem binary_hom_nonzero_card_le (f : G →+ ZMod 2) (q : ℕ)
    (hcard : Fintype.card G ≤ 2 * q) :
    (Finset.univ.filter fun x : G => f x ≠ 0).card ≤ q := by
  classical
  by_cases hf : ∀ x, f x = 0
  · simp [hf]
  obtain ⟨x, hx⟩ := not_forall.mp hf
  have hx1 : f x = 1 := (binary_ne_zero_iff_eq_one _).mp hx
  have heq := AddMonoidHom.card_fiber_eq_of_mem_range f
    (show (0 : ZMod 2) ∈ Set.range f from ⟨0, map_zero f⟩)
    (show (1 : ZMod 2) ∈ Set.range f from ⟨x, hx1⟩)
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset G)) (p := fun x => f x = 0)
  have hfilter : (Finset.univ.filter fun x : G => f x ≠ 0) =
      (Finset.univ.filter fun x : G => f x = 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact binary_ne_zero_iff_eq_one _
  rw [← hfilter] at heq
  simp only [Finset.card_univ] at hpartition
  change (Finset.univ.filter fun x : G => f x = 0).card +
    (Finset.univ.filter fun x : G => f x ≠ 0).card = Fintype.card G at hpartition
  omega

end CoordinateCount

section ShortVector

variable {I : Type*} [Fintype I]

def vectorSupport (v : I → ZMod 2) : Finset I :=
  Finset.univ.filter fun i => v i ≠ 0

@[simp] theorem mem_vectorSupport {v : I → ZMod 2} {i : I} :
    i ∈ vectorSupport v ↔ v i ≠ 0 := by
  simp [vectorSupport]

theorem vectorSupport_nonempty_iff (v : I → ZMod 2) : (vectorSupport v).Nonempty ↔ v ≠ 0 := by
  classical
  constructor
  · rintro ⟨i, hi⟩ hv
    have hne := mem_vectorSupport.mp hi
    apply hne
    simp [hv]
  · intro hv
    have hex : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, mem_vectorSupport.mpr hi⟩

noncomputable def subspaceSupport (K : Submodule (ZMod 2) (I → ZMod 2)) : Finset I := by
  classical
  exact Finset.univ.filter fun i => ∃ v ∈ K, v i ≠ 0

theorem mem_subspaceSupport {K : Submodule (ZMod 2) (I → ZMod 2)} {i : I} :
    i ∈ subspaceSupport K ↔ ∃ v ∈ K, v i ≠ 0 := by
  classical
  simp [subspaceSupport]

theorem subspaceSupport_mono {K L : Submodule (ZMod 2) (I → ZMod 2)} (h : K ≤ L) :
    subspaceSupport K ⊆ subspaceSupport L := by
  classical
  intro i hi
  obtain ⟨_, v, hv, hvi⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, h hv, hvi⟩

/-- A five-dimensional binary subspace contains a short nonzero vector. -/
theorem short_vector_of_card_32 (K : Submodule (ZMod 2) (I → ZMod 2))
    [Fintype K] (hK : Fintype.card K = 32) :
    ∃ v : K, v ≠ 0 ∧ 31 * (vectorSupport v.val).card ≤ 16 * Fintype.card I := by
  classical
  have hcoord (i : I) :
      (Finset.univ.filter fun v : K => v.val i ≠ 0).card ≤ 16 := by
    exact binary_hom_nonzero_card_le
      (((LinearMap.proj i).comp K.subtype).toAddMonoidHom) 16 (by omega)
  have hsum : ∑ v : K, (vectorSupport v.val).card ≤ 16 * Fintype.card I := by
    calc
      ∑ v : K, (vectorSupport v.val).card =
          ∑ i : I, (Finset.univ.filter fun v : K => v.val i ≠ 0).card := by
        simp only [vectorSupport, Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_comm
      _ ≤ ∑ _ : I, 16 := Finset.sum_le_sum fun i _ => hcoord i
      _ = 16 * Fintype.card I := by simp [Nat.mul_comm]
  let S : Finset K := Finset.univ.erase 0
  have hS : S.card = 31 := by simp [S, hK]
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hsumS : ∑ v ∈ S, (vectorSupport v.val).card ≤ 16 * Fintype.card I := by
    apply le_trans _ hsum
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by simp)
  obtain ⟨v, hv, hsmall⟩ := Finset.exists_le_of_sum_le hSne
    (show ∑ v ∈ S, 31 * (vectorSupport v.val).card ≤
      ∑ _v ∈ S, 16 * Fintype.card I by
        rw [← Finset.mul_sum]
        simp only [Finset.sum_const, hS, smul_eq_mul]
        exact Nat.mul_le_mul_left 31 hsumS)
  exact ⟨v, (Finset.mem_erase.mp hv).1, hsmall⟩

/-- The short vector estimate only needs a lower bound on the dimension. -/
theorem short_vector_of_finrank_ge_five (K : Submodule (ZMod 2) (I → ZMod 2))
    (hK : 5 ≤ Module.finrank (ZMod 2) K) :
    ∃ v : K, v ≠ 0 ∧ 31 * (vectorSupport v.val).card ≤ 16 * Fintype.card I := by
  classical
  have hdim : Module.finrank (ZMod 2) (Fin 5 → ZMod 2) ≤
      Module.finrank (ZMod 2) K := by simpa using hK
  obtain ⟨e, he⟩ := finrank_le_iff_exists_linearMap.mp hdim
  let f := K.subtype.comp e
  have hf : Function.Injective f := K.subtype_injective.comp he
  let L := LinearMap.range f
  let : Fintype L := Fintype.ofFinite L
  have hLdim : Module.finrank (ZMod 2) L = 5 := by
    simpa [L] using LinearMap.finrank_range_of_inj hf
  have hLcard : Fintype.card L = 32 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), hLdim]
    norm_num
  obtain ⟨v, hv, hsmall⟩ := short_vector_of_card_32 L hLcard
  have hvK : v.val ∈ K := by
    obtain ⟨w, hw⟩ := v.property
    rw [← hw]
    exact (e w).property
  refine ⟨⟨v.val, hvK⟩, ?_, hsmall⟩
  intro hz
  apply hv
  apply Subtype.ext
  exact congrArg (fun z : K => z.val) hz

end ShortVector

end Erdos624.Disproof
