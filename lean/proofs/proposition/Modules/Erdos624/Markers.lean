-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/Markers.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Erdos624.Triple
import Erdos624.Linear

namespace Erdos624.Disproof

open Module

variable {I W : Type*} [Fintype I] [AddCommGroup W] [Module (ZMod 2) W]

/-- A large subspace with a small inner kernel contains the required short three-space. -/
theorem exists_short_three_subspace (K : Submodule (ZMod 2) (I → ZMod 2))
    (f : (I → ZMod 2) →ₗ[ZMod 2] W)
    (hK : 16 ≤ finrank (ZMod 2) K)
    (hker : finrank (ZMod 2) (LinearMap.ker (f.comp K.subtype)) ≤ 4)
    (hI : 0 < Fintype.card I) :
    ∃ D : Submodule (ZMod 2) (I → ZMod 2),
      D ≤ K ∧ finrank (ZMod 2) D = 3 ∧
      10 * (subspaceSupport D).card ≤ 9 * Fintype.card I ∧
      ∃ v ∈ D, f v ≠ 0 := by
  classical
  have hdim : finrank (ZMod 2) (Fin 16 → ZMod 2) ≤ finrank (ZMod 2) K := by
    simpa using hK
  obtain ⟨e₀, he₀⟩ := finrank_le_iff_exists_linearMap.mp hdim
  let e := K.subtype.comp e₀
  have he : Function.Injective e := K.subtype_injective.comp he₀
  let L := LinearMap.ker (f.comp K.subtype)
  let : Fintype L := Fintype.ofFinite L
  have hLcard : Fintype.card L ≤ 16 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2)]
    have hp : (2 : ℕ) ^ finrank (ZMod 2) L ≤ 2 ^ 4 :=
      Nat.pow_le_pow_right (by decide) hker
    simpa using hp
  let j : {x : Fin 16 → ZMod 2 // f (e x) = 0} → L :=
    fun x => ⟨e₀ x.val, x.property⟩
  have hj : Function.Injective j := by
    intro x y hxy
    apply Subtype.ext
    apply he₀
    exact congrArg Subtype.val hxy
  have heker : (Finset.univ.filter fun x : Fin 16 → ZMod 2 => f (e x) = 0).card ≤ 16 := by
    rw [← Fintype.card_subtype (fun x : Fin 16 → ZMod 2 => f (e x) = 0)]
    exact (Fintype.card_le_of_injective j hj).trans hLcard
  have hcard : Fintype.card (Fin 16 → ZMod 2) = 65536 := by norm_num
  obtain ⟨D, hDe, hDdim, hDsmall, hDnonzero⟩ :=
    exists_short_three_subspace_of_embedding e he f hcard heker hI
  refine ⟨D, hDe.trans ?_, hDdim, hDsmall, hDnonzero⟩
  rintro v ⟨x, rfl⟩
  exact (e₀ x).property

/-- A large kernel of the inner denominator supplies a short nonzero marker. -/
theorem exists_short_inner_marker (K : Submodule (ZMod 2) (I → ZMod 2))
    (f : (I → ZMod 2) →ₗ[ZMod 2] W)
    (hker : 5 ≤ finrank (ZMod 2) (LinearMap.ker (f.comp K.subtype))) :
    ∃ v : I → ZMod 2, v ∈ K ∧ v ≠ 0 ∧ f v = 0 ∧
      31 * (vectorSupport v).card ≤ 16 * Fintype.card I := by
  let L := LinearMap.ker (f.comp K.subtype)
  let g := K.subtype.comp L.subtype
  have hg : Function.Injective g := K.subtype_injective.comp L.subtype_injective
  have hdim : 5 ≤ finrank (ZMod 2) (LinearMap.range g) := by
    rw [LinearMap.finrank_range_of_inj hg]
    exact hker
  obtain ⟨v, hv, hsmall⟩ := short_vector_of_finrank_ge_five (LinearMap.range g) hdim
  obtain ⟨w, hw⟩ := v.property
  refine ⟨v.val, ?_, ?_, ?_, hsmall⟩
  · rw [← hw]
    exact w.val.property
  · intro hz
    exact hv (Subtype.ext hz)
  · rw [← hw]
    exact w.property

/-- Every sufficiently large constraint space gives an even witness or one of the two markers. -/
theorem marker_dichotomy {A : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    (K : Submodule (ZMod 2) (I → ZMod 2))
    (outer : (I → ZMod 2) →ₗ[ZMod 2] A)
    (inner : (I → ZMod 2) →ₗ[ZMod 2] W)
    (hK : 16 ≤ finrank (ZMod 2) K) (hI : 0 < Fintype.card I) :
    (∃ v ∈ K, outer v ≠ 0 ∧ inner v ≠ 0) ∨
    (∃ v : I → ZMod 2, v ∈ K ∧ v ≠ 0 ∧ inner v = 0 ∧
      31 * (vectorSupport v).card ≤ 16 * Fintype.card I) ∨
    (∃ D : Submodule (ZMod 2) (I → ZMod 2),
      D ≤ K ∧ finrank (ZMod 2) D = 3 ∧
      10 * (subspaceSupport D).card ≤ 9 * Fintype.card I ∧
      (∀ v ∈ D, outer v = 0) ∧ ∃ v ∈ D, inner v ≠ 0) := by
  classical
  by_cases heven : ∃ v ∈ K, outer v ≠ 0 ∧ inner v ≠ 0
  · exact Or.inl heven
  right
  by_cases hlarge : 5 ≤ finrank (ZMod 2) (LinearMap.ker (inner.comp K.subtype))
  · exact Or.inl (exists_short_inner_marker K inner hlarge)
  right
  have hcover (v : I → ZMod 2) (hv : v ∈ K) : outer v = 0 ∨ inner v = 0 := by
    by_cases ho : outer v = 0
    · exact Or.inl ho
    · right
      by_contra hi
      exact heven ⟨v, hv, ho, hi⟩
  have houter : ∀ v ∈ K, outer v = 0 := by
    rcases vanishes_on_subspace_or K outer inner hcover with ho | hi
    · exact ho
    · have hz : inner.comp K.subtype = 0 := by
        ext v
        exact hi v v.property
      have hdim : finrank (ZMod 2) (LinearMap.ker (inner.comp K.subtype)) =
          finrank (ZMod 2) K := by
        rw [hz, LinearMap.ker_zero]
        exact finrank_top (ZMod 2) K
      omega
  obtain ⟨D, hDK, hDdim, hDsmall, hDnonzero⟩ :=
    exists_short_three_subspace K inner hK (by omega) hI
  exact ⟨D, hDK, hDdim, hDsmall, (fun v hv => houter v (hDK hv)), hDnonzero⟩

end Erdos624.Disproof
