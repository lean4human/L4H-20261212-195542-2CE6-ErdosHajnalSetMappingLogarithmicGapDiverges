-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/Assembly.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Erdos624.Basic
import Mathlib.Data.Finset.Max

namespace Erdos624.Disproof

open Finset

variable {I C : Type*} [LinearOrder I]

/-- The minimum of a nonempty mask selects its unique branch. -/
def assembleColour (fallback : C) (branch : I → Finset I → C) (A : Finset I) : C :=
  if h : A.Nonempty then branch (A.min' h) (A.erase (A.min' h)) else fallback

theorem assembleColour_insert (fallback : C) (branch : I → Finset I → C)
    (x : I) (B : Finset I) (hB : ∀ z ∈ B, x < z) :
    assembleColour fallback branch (insert x B) = branch x B := by
  have hx : x ∉ B := by
    intro h
    exact (lt_irrefl x) (hB x h)
  have hmin : (insert x B).min' (Finset.insert_nonempty x B) = x := by
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_insert_self x B)
    · have hmem := Finset.min'_mem (insert x B) (Finset.insert_nonempty x B)
      rcases Finset.mem_insert.mp hmem with heq | hmem
      · exact heq.ge
      · exact (hB _ hmem).le
  simp [assembleColour, hmin, hx]

/-- Branch coverage on every source assembles into one coloring of all masks. -/
theorem assembleColour_covers (fallback : C) (branch : I → Finset I → C) (h : ℕ)
    (hbranch : ∀ Y : Finset I, Y.card = h → ∃ x ∈ Y, ∀ c : C,
      ∃ B : Finset I, B ⊆ Y ∧ (∀ z ∈ B, x < z) ∧ branch x B = c) :
    Covers (assembleColour fallback branch) h := by
  apply covers_of_exact_size
  intro Y hY c
  obtain ⟨x, hx, hxc⟩ := hbranch Y hY
  obtain ⟨B, hBY, hB, hBc⟩ := hxc c
  refine ⟨insert x B, Finset.insert_subset hx hBY, ?_⟩
  rw [assembleColour_insert fallback branch x B hB, hBc]

end Erdos624.Disproof
