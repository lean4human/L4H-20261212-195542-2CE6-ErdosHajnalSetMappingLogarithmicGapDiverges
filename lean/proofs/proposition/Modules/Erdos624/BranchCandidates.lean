-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/BranchCandidates.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Erdos624.SourceCounts
import Mathlib.Data.Finset.Sort

namespace Erdos624.Disproof

open Finset

variable {I : Type*} [LinearOrder I]

def sourceTail (Y : Finset I) (x : I) : Finset I := Y.filter fun z => x < z

theorem sourceTail_subset (Y : Finset I) (x : I) : sourceTail Y x ⊆ Y :=
  Finset.filter_subset _ _

theorem sourceTail_gt (Y : Finset I) (x z : I) (hz : z ∈ sourceTail Y x) : x < z :=
  (Finset.mem_filter.mp hz).2

/-- The first J points each leave a suffix with at least card(Y) - J points. -/
theorem exists_branch_candidates (Y : Finset I) (J : ℕ) (hJ : J ≤ Y.card) :
    ∃ P : Finset I, P ⊆ Y ∧ P.card = J ∧
      ∀ x ∈ P, Y.card - J ≤ (sourceTail Y x).card := by
  let e := Y.orderEmbOfFin rfl
  let first : Fin J ↪ I :=
    ⟨fun i => e ⟨i.val, lt_of_lt_of_le i.isLt hJ⟩,
      fun i j hij => Fin.ext (congrArg (fun v : Fin Y.card => v.val) (e.injective hij))⟩
  let rest : Fin (Y.card - J) ↪ I :=
    ⟨fun i => e ⟨J + i.val, by omega⟩,
      fun i j hij => Fin.ext
        (Nat.add_left_cancel (congrArg (fun v : Fin Y.card => v.val) (e.injective hij)))⟩
  let P := Finset.univ.map first
  let R := Finset.univ.map rest
  have hPcard : P.card = J := by simp [P]
  have hRcard : R.card = Y.card - J := by simp [R]
  have hPY : P ⊆ Y := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact Y.orderEmbOfFin_mem rfl _
  have hRtail (x : I) (hx : x ∈ P) : R ⊆ sourceTail Y x := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    intro z hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hz
    apply Finset.mem_filter.mpr
    refine ⟨Y.orderEmbOfFin_mem rfl _, ?_⟩
    apply e.strictMono
    change i.val < J + j.val
    omega
  refine ⟨P, hPY, hPcard, fun x hx => ?_⟩
  rw [← hRcard]
  exact Finset.card_le_card (hRtail x hx)

end Erdos624.Disproof
