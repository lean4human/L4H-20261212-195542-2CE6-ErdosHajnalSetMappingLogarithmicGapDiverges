import Mathlib

def wishpool_target_prop : Prop := (
let properCovers : ℕ → ℕ → Prop := fun n h =>
  ∃ f : Finset (Fin n) → Fin n,
    (∀ A : Finset (Fin n), A ≠ Finset.univ → f A ∉ A) ∧
      ∀ Y : Finset (Fin n), h ≤ Y.card → ∀ c : Fin n,
        ∃ A : Finset (Fin n), A ⊆ Y ∧ A ≠ Finset.univ ∧ f A = c
let properThreshold : ℕ → ℕ := fun n =>
  if 0 < n then sInf {h : ℕ | properCovers n h} else 0
Filter.Tendsto
  (fun n : ℕ => (properThreshold n : ℝ) - Real.logb 2 (n : ℝ))
  Filter.atTop Filter.atTop

)
