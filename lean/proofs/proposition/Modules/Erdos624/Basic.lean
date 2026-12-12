-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/Basic.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Erdos624.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
The covering predicate used by the construction and its connection to the
unchanged Erdős 624 declaration in Formal Conjectures.
-/

namespace Erdos624.Disproof

open Finset Filter

variable {X C D : Type*}

/-- Every sufficiently large source contains a witness for every color. -/
def Covers (f : Finset X → C) (h : ℕ) : Prop :=
  ∀ Y : Finset X, h ≤ Y.card → ∀ c : C, ∃ A : Finset X, A ⊆ Y ∧ f A = c

theorem covers_mono {f : Finset X → C} {h k : ℕ}
    (hf : Covers f h) (hhk : h ≤ k) : Covers f k := by
  intro Y hY c
  exact hf Y (hhk.trans hY) c

theorem covers_of_exact_size {f : Finset X → C} {h : ℕ}
    (hf : ∀ Y : Finset X, Y.card = h → ∀ c : C,
      ∃ A : Finset X, A ⊆ Y ∧ f A = c) : Covers f h := by
  intro Y hY c
  obtain ⟨Z, hZY, hZ⟩ := Finset.exists_subset_card_eq hY
  obtain ⟨A, hAZ, hA⟩ := hf Z hZ c
  exact ⟨A, hAZ.trans hZY, hA⟩

theorem covers_comp {f : Finset X → C} {h : ℕ} (hf : Covers f h)
    {g : C → D} (hg : Function.Surjective g) : Covers (g ∘ f) h := by
  intro Y hY d
  obtain ⟨c, rfl⟩ := hg d
  obtain ⟨A, hAY, hA⟩ := hf Y hY c
  exact ⟨A, hAY, congrArg g hA⟩

theorem covers_restrict {X' : Type*} {f : Finset X → C} {h : ℕ}
    (hf : Covers f h) (e : X' ↪ X) : Covers (fun A => f (A.map e)) h := by
  classical
  intro Y hY c
  obtain ⟨A, hAY, hA⟩ := hf (Y.map e) (by simpa using hY) c
  let A' := Y.filter fun x => e x ∈ A
  have hmap : A'.map e = A := by
    ext x
    simp only [Finset.mem_map, A', Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨_, ha⟩, rfl⟩
      exact ha
    · intro hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp (hAY hx)
      exact ⟨a, ⟨ha, hx⟩, rfl⟩
  exact ⟨A', Finset.filter_subset _ _, by simpa [hmap] using hA⟩

theorem existsEventuallySurjective_iff_covers (N h : ℕ) :
    Erdos624.ExistsEventuallySurjective N h ↔
      ∃ f : Finset (Fin N) → Fin N, Covers f h := by
  classical
  unfold Erdos624.ExistsEventuallySurjective Covers
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, ?_⟩
    intro Y hY c
    have hc : c ∈ Y.powerset.image f := by rw [hf Y hY]; exact Finset.mem_univ c
    obtain ⟨A, hA, hAc⟩ := Finset.mem_image.mp hc
    exact ⟨A, Finset.mem_powerset.mp hA, hAc⟩
  · rintro ⟨f, hf⟩
    refine ⟨f, ?_⟩
    intro Y hY
    apply Finset.eq_univ_of_forall
    intro c
    obtain ⟨A, hAY, hAc⟩ := hf Y hY c
    exact Finset.mem_image.mpr ⟨A, Finset.mem_powerset.mpr hAY, hAc⟩

theorem H_le_of_cover {N h : ℕ} (hN : 0 < N)
    (hf : ∃ f : Finset (Fin N) → Fin N, Covers f h) : Erdos624.H N ≤ h := by
  unfold Erdos624.H
  simp only [hN, ↓reduceIte]
  exact csInf_le (OrderBot.bddBelow _) ((existsEventuallySurjective_iff_covers N h).mpr hf)

/-- A uniform upper gap on all sufficiently large multiples of 100 suffices. -/
theorem not_tendsto_of_eventual_power_cover (C : ℕ)
    (hc : ∃ D : ℕ, ∀ d : ℕ, D ≤ d → 100 ∣ d →
      ∃ f : Finset (Fin (2 ^ d)) → Fin (2 ^ d), Covers f (d + C)) :
    ¬ Filter.Tendsto
      (fun N : ℕ => (Erdos624.H N : ℝ) - Real.logb 2 (N : ℝ))
      Filter.atTop Filter.atTop := by
  intro hlim
  obtain ⟨D, hD⟩ := hc
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      (C : ℝ) + 1 ≤ (Erdos624.H N : ℝ) - Real.logb 2 (N : ℝ) :=
    hlim.eventually (Filter.eventually_ge_atTop ((C : ℝ) + 1))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  let d := 100 * (D + M + 1)
  have hDd : D ≤ d := by dsimp [d]; omega
  have hMd : M ≤ d := by dsimp [d]; omega
  have hddiv : 100 ∣ d := ⟨D + M + 1, rfl⟩
  have hN : 0 < (2 : ℕ) ^ d := by positivity
  have hH := H_le_of_cover hN (hD d hDd hddiv)
  have hlarge : M ≤ (2 : ℕ) ^ d := hMd.trans (Nat.le_of_lt (Nat.lt_two_pow_self))
  have hlog : Real.logb 2 (((2 : ℕ) ^ d : ℕ) : ℝ) = (d : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow]
    norm_num [Real.logb_self_eq_one]
  have hupper : (Erdos624.H (2 ^ d) : ℝ) ≤ (d : ℝ) + C := by exact_mod_cast hH
  have hlower := hM (2 ^ d) hlarge
  rw [hlog] at hlower
  linarith

end Erdos624.Disproof
