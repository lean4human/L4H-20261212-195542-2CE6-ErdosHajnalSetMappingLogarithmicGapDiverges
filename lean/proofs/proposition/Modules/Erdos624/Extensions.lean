-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/Extensions.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

namespace Erdos624.Disproof

open Finset

variable {X : Type*} [DecidableEq X]

def smallSubsets (s : Finset X) (k : ℕ) : Finset (Finset X) :=
  s.powerset.filter fun A => A.card ≤ k

/-- Complementation shows that at least half of the subsets have size at most half. -/
theorem card_smallSubsets (s : Finset X) (k : ℕ) (hs : s.card = 2 * k) :
    2 ^ s.card ≤ 2 * (smallSubsets s k).card := by
  let large := s.powerset.filter fun A => ¬ A.card ≤ k
  have hle : large.card ≤ (smallSubsets s k).card := by
    apply Finset.card_le_card_of_injOn (fun A => s \ A)
    · intro A hA
      obtain ⟨hAs, hAk⟩ := Finset.mem_filter.mp hA
      have hsub : A ⊆ s := Finset.mem_powerset.mp hAs
      have hcard := Finset.card_mono hsub
      change (s \ A) ∈ smallSubsets s k
      simp only [smallSubsets, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hsub, hs]; omega⟩
    · intro A hA B hB hAB
      have hAs := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      have hBs := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
      have h := congrArg (fun T => s \ T) hAB
      simpa only [Finset.sdiff_sdiff_eq_self hAs, Finset.sdiff_sdiff_eq_self hBs] using h
  have hpart := Finset.card_filter_add_card_filter_not (s := s.powerset)
    (p := fun A => A.card ≤ k)
  rw [Finset.card_powerset] at hpart
  change (smallSubsets s k).card + large.card = 2 ^ s.card at hpart
  omega

def adjustParity (a : X) (p : ℕ) (A : Finset X) : Finset X :=
  if A.card % 2 = p then A else insert a A

theorem adjustParity_subset {s A : Finset X} {a : X} (hA : A ⊆ s) (p : ℕ) :
    adjustParity a p A ⊆ insert a s := by
  unfold adjustParity
  split
  · exact hA.trans (Finset.subset_insert _ _)
  · exact Finset.insert_subset_insert a hA

theorem adjustParity_card_le (A : Finset X) (a : X) (p : ℕ) :
    (adjustParity a p A).card ≤ A.card + 1 := by
  unfold adjustParity
  split
  · omega
  · exact Finset.card_insert_le _ _

theorem adjustParity_mod {s A : Finset X} {a : X} (hA : A ⊆ s)
    (ha : a ∉ s) (p : ℕ) (hp : p < 2) :
    (adjustParity a p A).card % 2 = p := by
  have haA : a ∉ A := fun h => ha (hA h)
  unfold adjustParity
  split
  · assumption
  · rw [Finset.card_insert_of_notMem haA]
    omega

theorem erase_adjustParity {s A : Finset X} {a : X} (hA : A ⊆ s)
    (ha : a ∉ s) (p : ℕ) : (adjustParity a p A).erase a = A := by
  have haA : a ∉ A := fun h => ha (hA h)
  unfold adjustParity
  split
  · exact Finset.erase_eq_of_notMem haA
  · simp [haA]

/-- Parity correction preserves distinct subsets and adds at most one point. -/
theorem exists_many_parity_subsets (s : Finset X) (a : X) (ha : a ∉ s)
    (k p : ℕ) (hs : s.card = 2 * k) (hp : p < 2) :
    ∃ F : Finset (Finset X),
      (∀ A ∈ F, A ⊆ insert a s ∧ A.card ≤ k + 1 ∧ A.card % 2 = p) ∧
      2 ^ s.card ≤ 2 * F.card := by
  let F := (smallSubsets s k).image (adjustParity a p)
  have hinj : Set.InjOn (adjustParity a p) (smallSubsets s k) := by
    intro A hA B hB hAB
    have hAs := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
    have hBs := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
    have h := congrArg (fun T => T.erase a) hAB
    simpa only [erase_adjustParity hAs ha, erase_adjustParity hBs ha] using h
  refine ⟨F, ?_, ?_⟩
  · intro A hA
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hBs, hBk⟩ := Finset.mem_filter.mp hB
    have hsub := Finset.mem_powerset.mp hBs
    exact ⟨adjustParity_subset hsub p, (adjustParity_card_le B a p).trans (by omega),
      adjustParity_mod hsub ha p hp⟩
  · simpa only [F, Finset.card_image_of_injOn hinj] using card_smallSubsets s k hs

/-- A marker with enough unused points has exponentially many short odd extensions. -/
theorem exists_many_odd_extensions (C Y : Finset X) (hCY : C ⊆ Y) (k : ℕ)
    (hsize : C.card + 2 * k + 1 ≤ Y.card) :
    ∃ F : Finset (Finset X),
      (∀ B ∈ F, C ⊆ B ∧ B ⊆ Y ∧ B.card ≤ C.card + k + 1 ∧ B.card % 2 = 1) ∧
      2 ^ (2 * k) ≤ 2 * F.card := by
  have hrem : 2 * k + 1 ≤ (Y \ C).card := by
    rw [Finset.card_sdiff_of_subset hCY]
    omega
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hrem
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hTne
  let S := T.erase a
  have haS : a ∉ S := Finset.notMem_erase _ _
  have hSc : S.card = 2 * k := by
    dsimp [S]
    rw [Finset.card_erase_of_mem ha, hTc]
    omega
  have hinsert : insert a S = T := Finset.insert_erase ha
  obtain ⟨F₀, hF₀, hcount⟩ := exists_many_parity_subsets S a haS k
    ((C.card + 1) % 2) hSc (Nat.mod_lt _ (by decide))
  have hsub (A : Finset X) (hA : A ∈ F₀) : A ⊆ Y \ C := by
    have hAT := (hF₀ A hA).1
    rw [hinsert] at hAT
    exact hAT.trans hT
  have hdis (A : Finset X) (hA : A ∈ F₀) : Disjoint C A := by
    apply Finset.disjoint_left.mpr
    intro x hxC hxA
    exact (Finset.mem_sdiff.mp (hsub A hA hxA)).2 hxC
  have hinj : Set.InjOn (fun A => C ∪ A) F₀ := by
    intro A hA B hB hAB
    change C ∪ A = C ∪ B at hAB
    apply Finset.ext
    intro x
    constructor
    · intro hxA
      have hx : x ∈ C ∪ B := by rw [← hAB]; exact Finset.mem_union_right _ hxA
      rcases Finset.mem_union.mp hx with hxC | hxB
      · exact False.elim ((Finset.mem_sdiff.mp (hsub A hA hxA)).2 hxC)
      · exact hxB
    · intro hxB
      have hx : x ∈ C ∪ A := by rw [hAB]; exact Finset.mem_union_right _ hxB
      rcases Finset.mem_union.mp hx with hxC | hxA
      · exact False.elim ((Finset.mem_sdiff.mp (hsub B hB hxB)).2 hxC)
      · exact hxA
  refine ⟨F₀.image (fun A => C ∪ A), ?_, ?_⟩
  · intro B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨_, hAc, hAp⟩ := hF₀ A hA
    have hcard : (C ∪ A).card = C.card + A.card := Finset.card_union_of_disjoint (hdis A hA)
    refine ⟨Finset.subset_union_left, Finset.union_subset hCY ?_, ?_, ?_⟩
    · exact (hsub A hA).trans Finset.sdiff_subset
    · rw [hcard]
      omega
    · rw [hcard]
      omega
  · rw [Finset.card_image_of_injOn hinj]
    simpa only [hSc] using hcount

end Erdos624.Disproof
