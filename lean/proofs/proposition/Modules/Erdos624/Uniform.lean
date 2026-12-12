-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/Uniform.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Erdos624.Probability
import Mathlib.GroupTheory.Index

namespace Erdos624.Disproof

open Finset

noncomputable def uniformWeight (Ω : Type*) [Fintype Ω] (_ : Ω) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹

theorem uniformWeight_nonneg (Ω : Type*) [Fintype Ω] (x : Ω) :
    0 ≤ uniformWeight Ω x := by
  unfold uniformWeight
  positivity

theorem uniformWeight_total (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    ∑ x : Ω, uniformWeight Ω x = 1 := by
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp [uniformWeight, hcard]

/-- Every fiber of a surjective homomorphism has the same cardinality. -/
theorem surjective_hom_fiber_card {G H : Type*} [AddGroup G] [AddGroup H]
    [Fintype G] [Fintype H] [DecidableEq H] (f : G →+ H) (hf : Function.Surjective f) (y : H) :
    (Finset.univ.filter fun x => f x = y).card * Fintype.card H = Fintype.card G := by
  classical
  have heq (z : H) : (Finset.univ.filter fun x => f x = z).card =
      (Finset.univ.filter fun x => f x = y).card :=
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf z) (hf y)
  have hpart : (Finset.univ : Finset G).card =
      ∑ z : H, (Finset.univ.filter fun x => f x = z).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
  simpa only [Finset.card_univ, heq, Finset.sum_const, smul_eq_mul, Nat.mul_comm] using hpart.symm

/-- Uniform input induces the uniform distribution on the target of a surjective homomorphism. -/
theorem surjective_hom_fiber_weight {G H : Type*} [AddGroup G] [AddGroup H]
    [Fintype G] [Fintype H] [DecidableEq H] (f : G →+ H) (hf : Function.Surjective f) (y : H) :
    ∑ x ∈ Finset.univ.filter (fun x => f x = y), uniformWeight G x =
      (Fintype.card H : ℝ)⁻¹ := by
  classical
  have hG : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hH : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hcard : ((Finset.univ.filter fun x => f x = y).card : ℝ) * Fintype.card H =
      Fintype.card G := by exact_mod_cast surjective_hom_fiber_card f hf y
  simp only [uniformWeight, Finset.sum_const, nsmul_eq_mul]
  field_simp
  exact hcard

theorem surjective_hom_preimage_weight {G H : Type*} [AddGroup G] [AddGroup H]
    [Fintype G] [Fintype H] [DecidableEq H] (f : G →+ H)
    (hf : Function.Surjective f) (s : Finset H) :
    ∑ x ∈ Finset.univ.filter (fun x => f x ∈ s), uniformWeight G x =
      ∑ y ∈ s, uniformWeight H y := by
  calc
    ∑ x ∈ Finset.univ.filter (fun x => f x ∈ s), uniformWeight G x =
        ∑ y ∈ s, ∑ x ∈ Finset.univ.filter (fun x => f x = y), uniformWeight G x :=
      (Finset.sum_fiberwise_eq_sum_filter Finset.univ s f (uniformWeight G)).symm
    _ = ∑ y ∈ s, uniformWeight H y := by
      apply Finset.sum_congr rfl
      intro y _
      exact surjective_hom_fiber_weight f hf y

end Erdos624.Disproof
