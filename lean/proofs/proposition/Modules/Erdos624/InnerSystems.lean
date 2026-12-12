-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/InnerSystems.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Erdos624.SpecializedBounds
import Erdos624.SourceCounts
import Erdos624.RareEvents

namespace Erdos624.Disproof

open Finset Module

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- For fixed outer labels, one inner system makes every relevant repair list small. -/
theorem exists_bounded_inner_system (k : ℕ) (hk : 2000 ≤ k)
    (hcard : Fintype.card I = 2 ^ (100 * k))
    [Fintype ((I → ZMod 2) →ₗ[ZMod 2] InnerField k × InnerField k)]
    (outer : (I → ZMod 2) →ₗ[ZMod 2] OuterField k × OuterField k) :
    ∃ inner : OuterField k → ((I → ZMod 2) →ₗ[ZMod 2] InnerField k × InnerField k),
      ∀ B : Finset I, B.card ≤ 100 * k + 1217 →
        (firstRepairList (labelsFromPairs outer inner) B k).card ≤ (10000 * k) * 2 ^ (40 * k) ∧
        (secondRepairList (labelsFromPairs outer inner) B k).card ≤ (10000 * k) * 2 ^ k := by
  classical
  let H := 100 * k + 1217
  let Ω := (I → ZMod 2) →ₗ[ZMod 2] InnerField k × InnerField k
  let masks := smallMasks (I := I) H
  let R := Fin 2 × masks
  let K (B : Finset I) :=
    (coordinateSpace B ⊓ LinearMap.ker outer : Submodule (ZMod 2) (I → ZMod 2))
  let events (r : R) (a : OuterField k) : Finset Ω :=
    if r.1 = 0 then
      if finrank (ZMod 2) (K r.2.val) ≤ k ∧ r.2.val.card ≤ 75 * k + 1 then
        firstGroupEvent (G := InnerField k) outer r.2.val k a else ∅
    else if finrank (ZMod 2) (K r.2.val) ≤ k then
      secondGroupEvent (G := InnerField k) (K r.2.val) else ∅
  have hprob (r : R) :
      (∑ a : OuterField k, ∑ f ∈ events r a, uniformWeight Ω f) ≤ ((2 : ℝ) ^ (3 * k))⁻¹ := by
    rcases r with ⟨i, B⟩
    fin_cases i
    · by_cases h : finrank (ZMod 2) (K B.val) ≤ k ∧ B.val.card ≤ 75 * k + 1
      · simpa [events, h] using first_group_sum_small k hk outer B.val h.2 h.1
      · simp [events, h]
    · by_cases h : finrank (ZMod 2) (K B.val) ≤ k
      · simpa [events, h] using second_group_sum_small k hk (K B.val) h
      · simp [events, h]
  have hmaskCount : masks.card ≤ (100 * k + 1218) * ((2 : ℕ) ^ (100 * k)) ^ (100 * k + 1217) := by
    simpa [masks, H, hcard] using smallMasks_card_le (I := I) H (by rw [hcard]; positivity)
  have hRcard : Fintype.card R = 2 * masks.card := by
    simp [R, Fintype.card_prod, Fintype.card_coe]
  have hbudget : (Fintype.card R : ℝ) *
      (Real.exp 1 / ((2 : ℝ) ^ (3 * k)) ^ (10000 * k)) < 1 := by
    rw [hRcard]
    exact inner_union_budget k masks.card hk hmaskCount
  obtain ⟨inner, hcounts⟩ := exists_uniformly_few_events
    (fun (_a : OuterField k) (f : Ω) => uniformWeight Ω f)
    (fun _ f => uniformWeight_nonneg Ω f) (fun _ => uniformWeight_total Ω)
    events (10000 * k) ((2 : ℝ) ^ (3 * k)) (one_le_pow₀ (by norm_num)) hprob hbudget
  refine ⟨inner, ?_⟩
  intro B hB
  let B' : masks := ⟨B, (mem_smallMasks H B).mpr hB⟩
  by_cases hgood : finrank (ZMod 2) (K B) ≤ k
  · have hgoodL : goodOuter (labelsFromPairs outer inner) B k :=
      (goodOuter_labelsFromPairs outer inner B k).mpr hgood
    have hsecondEvents : events (1, B') =
        (fun _a : OuterField k => secondGroupEvent (G := InnerField k) (K B)) := by
      funext a
      simp [events, B', hgood]
    have hsecond := hcounts (1, B')
    rw [hsecondEvents] at hsecond
    have hsecondGroups : ((secondRepairList (labelsFromPairs outer inner) B k).image Prod.fst).card ≤
        10000 * k := (secondRepairList_groups_count outer inner B k).trans hsecond.le
    refine ⟨?_, secondRepairList_card_le (labelsFromPairs outer inner) B k (10000 * k)
      hgoodL hsecondGroups⟩
    by_cases hfirstSize : B.card ≤ 75 * k + 1
    · have hfirstEvents : events (0, B') =
          (fun a : OuterField k => firstGroupEvent (G := InnerField k) outer B k a) := by
        funext a
        simp [events, B', hgood, hfirstSize]
      have hfirst := hcounts (0, B')
      rw [hfirstEvents, ← firstRepairGroups_count] at hfirst
      have hbound := firstRepairList_card_le (labelsFromPairs outer inner) B k (10000 * k) hfirst.le
      simpa only [innerField_card k (by omega)] using hbound
    · simp [firstRepairList, hfirstSize]
  · have hnotgood : ¬goodOuter (labelsFromPairs outer inner) B k := by
      simpa only [goodOuter_labelsFromPairs] using hgood
    simp [firstRepairList, secondRepairList, hnotgood]

end Erdos624.Disproof
