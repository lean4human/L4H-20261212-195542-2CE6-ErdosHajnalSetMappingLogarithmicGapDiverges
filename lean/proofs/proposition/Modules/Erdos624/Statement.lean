-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/Statement.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
Definitions copied from the pinned Formal Conjectures source without change.
The final proposition has the exact type of `Erdos624.erdos_624`.
The unmodified source is retained at `reference/624.lean.txt`.
-/

namespace Erdos624

open Filter Finset

def ExistsEventuallySurjective (n m : ℕ) : Prop :=
  ∃ (f : Finset (Fin n) → Fin n),
    ∀ (Y : Finset (Fin n)), Y.card ≥ m →
      Y.powerset.image f = Finset.univ

noncomputable def H (n : ℕ) : ℕ :=
  if 0 < n then
    sInf {m : ℕ | ExistsEventuallySurjective n m}
  else 0

def Statement : Prop :=
  atTop.Tendsto (fun n : ℕ => H n - Real.logb 2 (n : ℝ)) atTop

end Erdos624
