-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/KernelBounds.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Erdos624.RandomLinear

namespace Erdos624.Disproof

open Module Finset

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]
  [Fintype V] [Fintype W] [Fintype (V →ₗ[ZMod 2] W)]

noncomputable def mapsVanishingOn (K : Submodule (ZMod 2) V) :
    Finset (V →ₗ[ZMod 2] W) := by
  classical
  exact Finset.univ.filter fun f => f.comp K.subtype = 0

noncomputable def mapsWithLargeKernel (r : ℕ) : Finset (V →ₗ[ZMod 2] W) := by
  classical
  exact Finset.univ.filter fun f => r ≤ finrank (ZMod 2) (LinearMap.ker f)

noncomputable def mapsWithLargeRestrictedKernel (K : Submodule (ZMod 2) V) (r : ℕ) :
    Finset (V →ₗ[ZMod 2] W) := by
  classical
  exact Finset.univ.filter fun f => r ≤ finrank (ZMod 2) (LinearMap.ker (f.comp K.subtype))

/-- The counting union bound for a random binary linear map with a large kernel. -/
theorem large_kernel_card_bound (r : ℕ) :
    (mapsWithLargeKernel (V := V) (W := W) r).card *
      2 ^ (r * finrank (ZMod 2) W) ≤
      Fintype.card (V →ₗ[ZMod 2] W) * 2 ^ (r * finrank (ZMod 2) V) := by
  classical
  let S := {K : Submodule (ZMod 2) V // finrank (ZMod 2) K = r}
  let : Fintype S := Fintype.ofInjective (subspaceBasisCode r) (subspaceBasisCode_injective r)
  have hcover : mapsWithLargeKernel (V := V) (W := W) r ⊆
      Finset.univ.biUnion (fun K : S => mapsVanishingOn (W := W) K.val) := by
    intro f hf
    have hdim := (Finset.mem_filter.mp hf).2
    obtain ⟨K, hKker, hKdim⟩ := kernel_contains_subspace_of_finrank_le f r hdim
    refine Finset.mem_biUnion.mpr ⟨⟨K, hKdim⟩, Finset.mem_univ _, ?_⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    ext v
    exact hKker v.property
  have hcard : (mapsWithLargeKernel (V := V) (W := W) r).card ≤
      ∑ K : S, (mapsVanishingOn (W := W) K.val).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  have hfiber (K : S) : (mapsVanishingOn (W := W) K.val).card *
      2 ^ (r * finrank (ZMod 2) W) = Fintype.card (V →ₗ[ZMod 2] W) := by
    let : Fintype K.val := Fintype.ofFinite K.val
    let : Fintype (K.val →ₗ[ZMod 2] W) :=
      Fintype.ofInjective (fun f : K.val →ₗ[ZMod 2] W => (f : K.val → W)) DFunLike.coe_injective
    have h := linear_restriction_fiber_card K.val (0 : K.val →ₗ[ZMod 2] W)
    rw [binary_linear_map_card, K.property] at h
    exact h
  have hS : Fintype.card S ≤ 2 ^ (r * finrank (ZMod 2) V) := by
    have h := card_subspaces_of_finrank (F := ZMod 2) (V := V) r
    rw [Nat.card_eq_fintype_card] at h
    have hV : Fintype.card V = 2 ^ finrank (ZMod 2) V := by
      simpa using Module.card_eq_pow_finrank (K := ZMod 2) (V := V)
    rw [hV, ← pow_mul, Nat.mul_comm] at h
    exact h
  calc
    (mapsWithLargeKernel (V := V) (W := W) r).card * 2 ^ (r * finrank (ZMod 2) W) ≤
        (∑ K : S, (mapsVanishingOn (W := W) K.val).card) * 2 ^ (r * finrank (ZMod 2) W) :=
      Nat.mul_le_mul_right _ hcard
    _ = ∑ K : S, Fintype.card (V →ₗ[ZMod 2] W) := by rw [Finset.sum_mul]; simp_rw [hfiber]
    _ = Fintype.card (V →ₗ[ZMod 2] W) * Fintype.card S := by simp [Nat.mul_comm]
    _ ≤ Fintype.card (V →ₗ[ZMod 2] W) * 2 ^ (r * finrank (ZMod 2) V) :=
      Nat.mul_le_mul_left _ hS

theorem large_kernel_weight_bound (r : ℕ) :
    ∑ f ∈ mapsWithLargeKernel (V := V) (W := W) r, uniformWeight (V →ₗ[ZMod 2] W) f ≤
      (2 : ℝ) ^ (r * finrank (ZMod 2) V) / (2 : ℝ) ^ (r * finrank (ZMod 2) W) := by
  have hcard : ((mapsWithLargeKernel (V := V) (W := W) r).card : ℝ) *
      (2 : ℝ) ^ (r * finrank (ZMod 2) W) ≤
      (Fintype.card (V →ₗ[ZMod 2] W) : ℝ) * (2 : ℝ) ^ (r * finrank (ZMod 2) V) := by
    exact_mod_cast large_kernel_card_bound (V := V) (W := W) r
  have hpos : (0 : ℝ) < Fintype.card (V →ₗ[ZMod 2] W) := by
    exact_mod_cast Fintype.card_pos
  simp only [uniformWeight, Finset.sum_const, nsmul_eq_mul]
  rw [← div_eq_mul_inv]
  apply (div_le_div_iff₀ hpos (by positivity)).mpr
  simpa only [mul_comm] using hcard

/-- The same kernel bound holds after restricting global labels to any coordinate subspace. -/
theorem large_restricted_kernel_weight_bound (K : Submodule (ZMod 2) V) (r : ℕ) :
    ∑ f ∈ mapsWithLargeRestrictedKernel (W := W) K r, uniformWeight (V →ₗ[ZMod 2] W) f ≤
      (2 : ℝ) ^ (r * finrank (ZMod 2) K) / (2 : ℝ) ^ (r * finrank (ZMod 2) W) := by
  classical
  let : Fintype K := Fintype.ofFinite K
  let : Fintype (K →ₗ[ZMod 2] W) :=
    Fintype.ofInjective (fun f : K →ₗ[ZMod 2] W => (f : K → W)) DFunLike.coe_injective
  have hset : mapsWithLargeRestrictedKernel (W := W) K r =
      Finset.univ.filter (fun f : V →ₗ[ZMod 2] W =>
        f.comp K.subtype ∈ mapsWithLargeKernel (V := K) (W := W) r) := by
    ext f
    simp [mapsWithLargeRestrictedKernel, mapsWithLargeKernel]
  rw [hset, linear_restriction_event_weight]
  exact large_kernel_weight_bound r

end Erdos624.Disproof
