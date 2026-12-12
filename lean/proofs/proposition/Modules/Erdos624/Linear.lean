-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/Linear.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

namespace Erdos624.Disproof

open Module

section Kernels

variable {F V A B : Type*} [Field F]
  [AddCommGroup V] [Module F V]
  [AddCommGroup A] [Module F A]
  [AddCommGroup B] [Module F B]

/-- Two proper linear kernels cannot cover the whole domain. -/
theorem zero_or_zero_of_kernel_cover (u : V →ₗ[F] A) (v : V →ₗ[F] B)
    (h : ∀ w : V, u w = 0 ∨ v w = 0) : u = 0 ∨ v = 0 := by
  by_cases hu : u = 0
  · exact Or.inl hu
  right
  apply LinearMap.ext
  intro y
  change v y = 0
  by_contra hy
  obtain ⟨x, hx⟩ : ∃ x : V, u x ≠ 0 := by
    by_contra! hn
    apply hu
    ext x
    exact hn x
  have hvx : v x = 0 := (h x).resolve_left hx
  have huy : u y = 0 := (h y).resolve_right hy
  have hsum := h (x + y)
  rw [map_add, huy, add_zero, map_add, hvx, zero_add] at hsum
  exact hsum.elim hx hy

/-- The preceding dichotomy also holds after restricting to a subspace. -/
theorem vanishes_on_subspace_or (K : Submodule F V)
    (u : V →ₗ[F] A) (v : V →ₗ[F] B)
    (h : ∀ w ∈ K, u w = 0 ∨ v w = 0) :
    (∀ w ∈ K, u w = 0) ∨ (∀ w ∈ K, v w = 0) := by
  have h' := zero_or_zero_of_kernel_cover (u.comp K.subtype) (v.comp K.subtype)
    (fun w => h w w.property)
  rcases h' with hu | hv
  · left
    intro w hw
    exact congrArg (fun f : K →ₗ[F] A => f ⟨w, hw⟩) hu
  · right
    intro w hw
    exact congrArg (fun f : K →ₗ[F] B => f ⟨w, hw⟩) hv

variable [FiniteDimensional F V] [FiniteDimensional F A] [FiniteDimensional F B]

/-- Counting the parity equation and the two field-valued ratio equations. -/
theorem three_constraints_dimension (parity : V →ₗ[F] F)
    (outer : V →ₗ[F] A) (inner : V →ₗ[F] B) :
    finrank F V ≤ finrank F (LinearMap.ker (parity.prod (outer.prod inner))) +
      1 + finrank F A + finrank F B := by
  have hrank := (parity.prod (outer.prod inner)).finrank_range_add_finrank_ker
  have hle := (LinearMap.range (parity.prod (outer.prod inner))).finrank_le
  simp only [Module.finrank_prod, Module.finrank_self] at hle
  omega

theorem sixteen_le_constraint_kernel (parity : V →ₗ[F] F)
    (outer : V →ₗ[F] A) (inner : V →ₗ[F] B)
    (hdim : 1 + finrank F A + finrank F B + 16 ≤ finrank F V) :
    16 ≤ finrank F (LinearMap.ker (parity.prod (outer.prod inner))) := by
  have := three_constraints_dimension parity outer inner
  omega

omit [FiniteDimensional F V] [FiniteDimensional F A] in
theorem finrank_inf_ker (K : Submodule F V) (f : V →ₗ[F] A) :
    finrank F (K ⊓ LinearMap.ker f : Submodule F V) =
      finrank F (LinearMap.ker (f.comp K.subtype)) := by
  let L := LinearMap.ker (f.comp K.subtype)
  let g := K.subtype.comp L.subtype
  have hg : Function.Injective g := K.subtype_injective.comp L.subtype_injective
  have hrange : LinearMap.range g = K ⊓ LinearMap.ker f := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w.val.property, w.property⟩
    · rintro ⟨hvK, hvf⟩
      exact ⟨⟨⟨v, hvK⟩, hvf⟩, rfl⟩
  rw [← hrange, LinearMap.finrank_range_of_inj hg]

/-- Imposing a linear equation costs at most the dimension of its target. -/
theorem finrank_le_inf_ker_add (K : Submodule F V) (f : V →ₗ[F] A) :
    finrank F K ≤ finrank F (K ⊓ LinearMap.ker f : Submodule F V) + finrank F A := by
  have hnull := (f.comp K.subtype).finrank_range_add_finrank_ker
  have hrange := (LinearMap.range (f.comp K.subtype)).finrank_le
  rw [finrank_inf_ker K f]
  omega

end Kernels

section Labels

variable {I W : Type*} [Fintype I] [AddCommGroup W] [Module (ZMod 2) W]

/-- Point labels extend uniquely to binary linear sums. -/
noncomputable def labelMap (labels : I → W) : (I → ZMod 2) →ₗ[ZMod 2] W :=
  Fintype.linearCombination (ZMod 2) labels

theorem labelMap_apply (labels : I → W) (w : I → ZMod 2) :
    labelMap labels w = ∑ i, w i • labels i :=
  Fintype.linearCombination_apply _ _ _

end Labels

end Erdos624.Disproof
