-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/OuterSystems.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Erdos624.SpecializedBounds
import Erdos624.BranchCandidates

namespace Erdos624.Disproof

open Finset Module

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- Outer labels can be chosen so that every source has a good minimum branch. -/
theorem exists_good_outer_system (k : ℕ) (hk : 2000 ≤ k)
    (hcard : Fintype.card I = 2 ^ (100 * k))
    [Fintype ((I → ZMod 2) →ₗ[ZMod 2] OuterField k × OuterField k)] :
    ∃ outer : I → ((I → ZMod 2) →ₗ[ZMod 2] OuterField k × OuterField k),
      ∀ Y : Finset I, Y.card = 100 * k + 1217 →
        ∃ x ∈ Y, 100 * k + 17 ≤ (sourceTail Y x).card ∧
          finrank (ZMod 2) (coordinateSpace (sourceTail Y x) ⊓ LinearMap.ker (outer x) :
            Submodule (ZMod 2) (I → ZMod 2)) ≤ k := by
  classical
  let H := 100 * k + 1217
  let Ω := (I → ZMod 2) →ₗ[ZMod 2] OuterField k × OuterField k
  let sources := (Finset.univ : Finset I).powersetCard H
  let YType := sources
  have hYcard (Y : YType) : Y.val.card = H := (Finset.mem_powersetCard.mp Y.property).2
  have hchoose (Y : YType) : ∃ P : Finset I, P ⊆ Y.val ∧ P.card = 1200 ∧
      ∀ x ∈ P, Y.val.card - 1200 ≤ (sourceTail Y.val x).card :=
    exists_branch_candidates Y.val 1200 (by rw [hYcard Y]; dsimp [H]; omega)
  let candidates (Y : YType) := Classical.choose (hchoose Y)
  have hcandidates (Y : YType) := Classical.choose_spec (hchoose Y)
  have hPcard (Y : YType) : (candidates Y).card = 1200 := (hcandidates Y).2.1
  let bad (Y : YType) (x : I) : Finset Ω :=
    if x ∈ candidates Y then
      mapsWithLargeRestrictedKernel (W := OuterField k × OuterField k)
        (coordinateSpace (sourceTail Y.val x)) (k + 1)
    else Finset.univ
  let p : ℝ := ((2 : ℝ) ^ (10 * k * k))⁻¹
  have hproduct (Y : YType) :
      (∏ x : I, ∑ f ∈ bad Y x, uniformWeight Ω f) ≤ p ^ 1200 := by
    have hnonneg (x : I) : 0 ≤ ∑ f ∈ bad Y x, uniformWeight Ω f :=
      Finset.sum_nonneg fun f _ => uniformWeight_nonneg Ω f
    have hle (x : I) : (∑ f ∈ bad Y x, uniformWeight Ω f) ≤ 1 := by
      calc
        (∑ f ∈ bad Y x, uniformWeight Ω f) ≤ ∑ f : Ω, uniformWeight Ω f :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun f _ _ => uniformWeight_nonneg Ω f)
        _ = 1 := uniformWeight_total Ω
    have hlocal (x : I) (hx : x ∈ candidates Y) :
        (∑ f ∈ bad Y x, uniformWeight Ω f) ≤ p := by
      dsimp only [bad]
      rw [ite_eq_left hx]
      apply bad_source_small k hk
      exact (Finset.card_le_card (sourceTail_subset Y.val x)).trans_eq (hYcard Y)
    calc
      (∏ x : I, ∑ f ∈ bad Y x, uniformWeight Ω f) ≤ ∏ _x ∈ candidates Y, p :=
        Finset.prod_mono_of_subset_of_le_one₀ (Finset.subset_univ _)
          (fun x _ => hnonneg x) hlocal (fun x _ _ => hle x)
      _ = p ^ 1200 := by simp only [Finset.prod_const, hPcard Y]
  have hsourceCount : Fintype.card YType ≤ (Fintype.card I) ^ H := by
    simpa only [YType, sources, Fintype.card_coe] using exact_sources_card_le (I := I) H
  have hppos : 0 ≤ p ^ 1200 := by positivity
  have hpPower : p ^ 1200 = ((2 : ℝ) ^ (1200 * (10 * k * k)))⁻¹ := by
    dsimp only [p]
    rw [inv_pow, ← pow_mul, Nat.mul_comm]
  have hnumber : (((Fintype.card I) ^ H : ℕ) : ℝ) =
      (2 : ℝ) ^ (100 * k * (100 * k + 1217)) := by
    rw [hcard, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  have hsmall : (Fintype.card YType : ℝ) * p ^ 1200 < 1 := by
    have hsourceReal : (Fintype.card YType : ℝ) ≤ (((Fintype.card I) ^ H : ℕ) : ℝ) := by
      exact_mod_cast hsourceCount
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hsourceReal hppos)
    rw [hnumber, hpPower, ← div_eq_mul_inv]
    apply (div_lt_one (by positivity)).mpr
    exact pow_lt_pow_right₀ (by norm_num) (outer_union_exponent k hk)
  have hsum : (∑ Y : YType, ∏ x : I, ∑ f ∈ bad Y x, uniformWeight Ω f) < 1 := by
    apply lt_of_le_of_lt (Finset.sum_le_sum (fun Y _ => hproduct Y))
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsmall
  obtain ⟨outer, houter⟩ := exists_simultaneous_coordinate_success
    (fun (_x : I) (f : Ω) => uniformWeight Ω f)
    (fun _ f => uniformWeight_nonneg Ω f) (fun _ => uniformWeight_total Ω) bad hsum
  refine ⟨outer, ?_⟩
  intro Y hY
  let Y' : YType := ⟨Y, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hY⟩⟩
  obtain ⟨x, hx⟩ := houter Y'
  have hxc : x ∈ candidates Y' := by
    by_contra hnot
    simp [bad, hnot] at hx
  have hnot : ¬ k + 1 ≤ finrank (ZMod 2)
      (LinearMap.ker ((outer x).comp (coordinateSpace (sourceTail Y x)).subtype)) := by
    simpa [bad, hxc, mapsWithLargeRestrictedKernel] using hx
  refine ⟨x, (hcandidates Y').1 hxc, ?_, ?_⟩
  · have htail := (hcandidates Y').2.2 x hxc
    change Y.card - 1200 ≤ (sourceTail Y x).card at htail
    rw [hY] at htail
    omega
  · rw [finrank_inf_ker]
    omega

end Erdos624.Disproof
