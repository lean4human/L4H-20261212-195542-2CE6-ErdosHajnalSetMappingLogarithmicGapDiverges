-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/RandomLinear.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Erdos624.Uniform
import Erdos624.Support
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

namespace Erdos624.Disproof

open Module

section Restriction

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

/-- Restriction of a linear map to a subspace is a surjective additive homomorphism. -/
def restrictLinearHom (K : Submodule F V) : (V →ₗ[F] W) →+ (K →ₗ[F] W) where
  toFun f := f.comp K.subtype
  map_zero' := by rfl
  map_add' f g := by rfl

theorem restrictLinearHom_surjective (K : Submodule F V) :
    Function.Surjective (restrictLinearHom (W := W) K) := by
  intro f
  exact f.exists_extend

theorem linear_restriction_fiber_card (K : Submodule F V)
    [Fintype (V →ₗ[F] W)] [Fintype (K →ₗ[F] W)] [DecidableEq (K →ₗ[F] W)]
    (g : K →ₗ[F] W) :
    (Finset.univ.filter fun f : V →ₗ[F] W => f.comp K.subtype = g).card *
      Fintype.card (K →ₗ[F] W) = Fintype.card (V →ₗ[F] W) := by
  classical
  exact surjective_hom_fiber_card (restrictLinearHom K) (restrictLinearHom_surjective K) g

theorem linear_restriction_fiber_weight (K : Submodule F V)
    [Fintype (V →ₗ[F] W)] [Fintype (K →ₗ[F] W)] [DecidableEq (K →ₗ[F] W)]
    (g : K →ₗ[F] W) :
    ∑ f ∈ Finset.univ.filter (fun f : V →ₗ[F] W => f.comp K.subtype = g),
      uniformWeight (V →ₗ[F] W) f = (Fintype.card (K →ₗ[F] W) : ℝ)⁻¹ := by
  classical
  exact surjective_hom_fiber_weight (restrictLinearHom K) (restrictLinearHom_surjective K) g

theorem linear_restriction_event_weight (K : Submodule F V)
    [Fintype (V →ₗ[F] W)] [Fintype (K →ₗ[F] W)] [DecidableEq (K →ₗ[F] W)]
    (s : Finset (K →ₗ[F] W)) :
    ∑ f ∈ Finset.univ.filter (fun f : V →ₗ[F] W => f.comp K.subtype ∈ s),
      uniformWeight (V →ₗ[F] W) f = ∑ g ∈ s, uniformWeight (K →ₗ[F] W) g := by
  exact surjective_hom_preimage_weight (restrictLinearHom K) (restrictLinearHom_surjective K) s

def evalLinearHom (v : V) : (V →ₗ[F] W) →+ W where
  toFun f := f v
  map_zero' := rfl
  map_add' _ _ := rfl

theorem evalLinearHom_surjective (v : V) (hv : v ≠ 0) :
    Function.Surjective (evalLinearHom (F := F) (W := W) v) := by
  intro w
  obtain ⟨f, _, hfv⟩ := (0 : (⊥ : Submodule F V) →ₗ[F] W).exists_extend_of_notMem
    (by simpa using hv) w
  exact ⟨f, hfv⟩

theorem linear_evaluation_fiber_weight [Fintype W] [DecidableEq W] [Fintype (V →ₗ[F] W)]
    (v : V) (hv : v ≠ 0) (w : W) :
    ∑ f ∈ Finset.univ.filter (fun f : V →ₗ[F] W => f v = w), uniformWeight (V →ₗ[F] W) f =
      (Fintype.card W : ℝ)⁻¹ :=
  surjective_hom_fiber_weight (evalLinearHom (F := F) v) (evalLinearHom_surjective (F := F) v hv) w

/-- A finite set of nonzero vectors gives a union bound for vanishing of a random linear map. -/
theorem linear_vanishing_union_bound [Fintype W] [Fintype (V →ₗ[F] W)]
    (vectors : Finset V) (hnonzero : ∀ v ∈ vectors, v ≠ 0)
    (event : Finset (V →ₗ[F] W))
    (hcover : ∀ f ∈ event, ∃ v ∈ vectors, f v = 0) :
    ∑ f ∈ event, uniformWeight (V →ₗ[F] W) f ≤
      (vectors.card : ℝ) * (Fintype.card W : ℝ)⁻¹ := by
  classical
  let bad (v : vectors) : Finset (V →ₗ[F] W) := Finset.univ.filter fun f => f v = 0
  have h := weighted_union_bound (uniformWeight (V →ₗ[F] W))
    (uniformWeight_nonneg _) event bad (by
      intro f hf
      obtain ⟨v, hv, hfv⟩ := hcover f hf
      exact ⟨⟨v, hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfv⟩⟩)
  have hsum : (∑ v : vectors, ∑ f ∈ bad v, uniformWeight (V →ₗ[F] W) f) =
      (vectors.card : ℝ) * (Fintype.card W : ℝ)⁻¹ := by
    have hfiber (v : vectors) := linear_evaluation_fiber_weight (F := F) v.val (hnonzero v.val v.property)
      (0 : W)
    simp_rw [bad, hfiber]
    simp
  exact h.trans_eq hsum

end Restriction

section BinaryCardinality

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]
  [Fintype V] [Fintype (V →ₗ[ZMod 2] W)]

theorem binary_linear_map_card :
    Fintype.card (V →ₗ[ZMod 2] W) =
      2 ^ (finrank (ZMod 2) V * finrank (ZMod 2) W) := by
  rw [Module.card_eq_pow_finrank (K := ZMod 2), Module.finrank_linearMap]
  norm_num

end BinaryCardinality

section Subspaces

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype V]

noncomputable def subspaceBasisCode (r : ℕ)
    (K : {K : Submodule F V // finrank F K = r}) : Fin r → V :=
  fun i => (Module.finBasisOfFinrankEq F K.val K.property i).val

theorem span_subspaceBasisCode (r : ℕ) (K : {K : Submodule F V // finrank F K = r}) :
    Submodule.span F (Set.range (subspaceBasisCode r K)) = K.val := by
  let b := Module.finBasisOfFinrankEq F K.val K.property
  have h := congrArg (Submodule.map K.val.subtype) b.span_eq
  change Submodule.span F (Set.range (fun i : Fin r => (b i).val)) = K.val
  simpa only [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp,
    Function.comp_def, Submodule.subtype_apply] using h

/-- Coding each subspace by one ordered basis bounds the number of subspaces. -/
theorem subspaceBasisCode_injective (r : ℕ) :
    Function.Injective (subspaceBasisCode (F := F) (V := V) r) := by
  intro K L hKL
  apply Subtype.ext
  rw [← span_subspaceBasisCode r K, ← span_subspaceBasisCode r L, hKL]

theorem card_subspaces_of_finrank (r : ℕ) :
    Nat.card {K : Submodule F V // finrank F K = r} ≤ (Fintype.card V) ^ r := by
  have h := Nat.card_le_card_of_injective (subspaceBasisCode (F := F) (V := V) r)
    (subspaceBasisCode_injective r)
  simpa only [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin] using h

noncomputable def containedSubspaceCode (K : Submodule F V) (r : ℕ)
    (D : {D : Submodule F V // D ≤ K ∧ finrank F D = r}) : Fin r → K :=
  fun i => ⟨(Module.finBasisOfFinrankEq F D.val D.property.2 i).val,
    D.property.1 (Module.finBasisOfFinrankEq F D.val D.property.2 i).property⟩

theorem containedSubspaceCode_injective (K : Submodule F V) (r : ℕ) :
    Function.Injective (containedSubspaceCode K r) := by
  intro D E hDE
  have hraw : subspaceBasisCode r ⟨D.val, D.property.2⟩ =
      subspaceBasisCode r ⟨E.val, E.property.2⟩ := by
    funext i
    exact congrArg (fun v : K => v.val) (congrFun hDE i)
  apply Subtype.ext
  rw [← span_subspaceBasisCode r ⟨D.val, D.property.2⟩,
    ← span_subspaceBasisCode r ⟨E.val, E.property.2⟩, hraw]

theorem card_contained_subspaces (K : Submodule F V) (r : ℕ) :
    Nat.card {D : Submodule F V // D ≤ K ∧ finrank F D = r} ≤ (Nat.card K) ^ r := by
  have h := Nat.card_le_card_of_injective (containedSubspaceCode K r)
    (containedSubspaceCode_injective K r)
  simpa only [Nat.card_fun, Nat.card_fin] using h

theorem kernel_contains_subspace_of_finrank_le {W : Type*}
    [AddCommGroup W] [Module F W] (f : V →ₗ[F] W) (r : ℕ)
    (hr : r ≤ finrank F (LinearMap.ker f)) :
    ∃ K : Submodule F V, K ≤ LinearMap.ker f ∧ finrank F K = r := by
  have hdim : finrank F (Fin r → F) ≤ finrank F (LinearMap.ker f) := by simpa using hr
  obtain ⟨e, he⟩ := finrank_le_iff_exists_linearMap.mp hdim
  let g := (LinearMap.ker f).subtype.comp e
  have hg : Function.Injective g := (LinearMap.ker f).subtype_injective.comp he
  refine ⟨LinearMap.range g, ?_, ?_⟩
  · rintro v ⟨x, rfl⟩
    exact (e x).property
  · simpa using LinearMap.finrank_range_of_inj hg

end Subspaces

end Erdos624.Disproof
