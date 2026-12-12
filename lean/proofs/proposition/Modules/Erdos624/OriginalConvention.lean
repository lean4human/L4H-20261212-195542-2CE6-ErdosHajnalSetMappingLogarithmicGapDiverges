-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/OriginalConvention.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Erdos624.Construction

/-!
The original Erdős-Hajnal convention requires f(A) to lie outside every
proper input A. Coverage below uses proper witnesses even when Y is the
whole ground set. Repairing an unrestricted coloring costs one in the threshold.
-/

namespace Erdos624.OriginalConvention

open Finset Filter
open Erdos624.Disproof

def OutsideValid {n : ℕ} (f : Finset (Fin n) → Fin n) : Prop :=
  ∀ A, A ≠ Finset.univ → f A ∉ A

def ProperCovers {n : ℕ} (f : Finset (Fin n) → Fin n) (h : ℕ) : Prop :=
  ∀ Y : Finset (Fin n), h ≤ Y.card → ∀ c : Fin n,
    ∃ A : Finset (Fin n), A ⊆ Y ∧ A ≠ Finset.univ ∧ f A = c

noncomputable def repair {n : ℕ} (f : Finset (Fin n) → Fin n)
    (A : Finset (Fin n)) : Fin n :=
  if f A ∈ A then
    if h : ∃ c : Fin n, c ∉ A then Classical.choose h else f A
  else f A

theorem repair_eq {n : ℕ} (f : Finset (Fin n) → Fin n)
    (A : Finset (Fin n)) (h : f A ∉ A) : repair f A = f A := by
  classical
  simp [repair, h]

theorem repair_valid {n : ℕ} (f : Finset (Fin n) → Fin n) :
    OutsideValid (repair f) := by
  classical
  intro A hA
  have hex : ∃ c : Fin n, c ∉ A := by
    by_contra hn
    apply hA
    exact Finset.eq_univ_of_forall (by simpa using hn)
  by_cases hf : f A ∈ A
  · simpa [repair, hf, hex] using Classical.choose_spec hex
  · simp [repair, hf]

theorem repair_covers {n h : ℕ} {f : Finset (Fin n) → Fin n}
    (hf : Covers f h) : ProperCovers (repair f) (h + 1) := by
  classical
  intro Y hY c
  have hsize : h ≤ (Y.erase c).card := by
    by_cases hc : c ∈ Y
    · rw [Finset.card_erase_of_mem hc]
      omega
    · simpa [Finset.erase_eq_of_notMem hc] using Nat.le_of_succ_le hY
  obtain ⟨A, hA, hfA⟩ := hf (Y.erase c) hsize c
  have hcA : c ∉ A := by
    intro hc
    exact (Finset.mem_erase.mp (hA hc)).1 rfl
  have hproper : A ≠ Finset.univ := by
    intro heq
    exact hcA (heq ▸ Finset.mem_univ c)
  refine ⟨A, hA.trans (Finset.erase_subset _ _), hproper, ?_⟩
  rw [repair_eq f A (by simpa [hfA] using hcA), hfA]

def Admissible (n h : ℕ) : Prop :=
  ∃ f : Finset (Fin n) → Fin n, OutsideValid f ∧ ProperCovers f h

noncomputable def H (n : ℕ) : ℕ :=
  if 0 < n then sInf {h : ℕ | Admissible n h} else 0

def Statement : Prop :=
  Filter.Tendsto (fun n : ℕ => (H n : ℝ) - Real.logb 2 (n : ℝ))
    Filter.atTop Filter.atTop

theorem admissible_of_covers {n h : ℕ}
    (hf : ∃ f : Finset (Fin n) → Fin n, Covers f h) : Admissible n (h + 1) := by
  obtain ⟨f, hf⟩ := hf
  exact ⟨repair f, repair_valid f, repair_covers hf⟩

theorem threshold_le {n h : ℕ} (hn : 0 < n) (hh : Admissible n h) : H n ≤ h := by
  simp only [H, hn, ↓reduceIte]
  exact csInf_le (OrderBot.bddBelow _) hh

theorem constant_gap (k : ℕ) (hk : 2000 ≤ k) :
    Admissible (2 ^ (100 * k)) (100 * k + 1218) := by
  have h := admissible_of_covers (constant_gap_colouring k hk)
  simpa [Nat.add_assoc] using h

theorem power_bound (k : ℕ) (hk : 2000 ≤ k) :
    H (2 ^ (100 * k)) ≤ 100 * k + 1218 := by
  exact threshold_le (by positivity) (constant_gap k hk)

theorem erdos_624_false : ¬ Statement := by
  intro hlim
  have hev : ∀ᶠ N : ℕ in Filter.atTop,
      (1218 : ℝ) + 1 ≤ (H N : ℝ) - Real.logb 2 (N : ℝ) :=
    hlim.eventually (Filter.eventually_ge_atTop ((1218 : ℝ) + 1))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
  let k := M + 2000
  let d := 100 * k
  have hk : 2000 ≤ k := by dsimp [k]; omega
  have hMd : M ≤ d := by dsimp [d, k]; omega
  have hlarge : M ≤ (2 : ℕ) ^ d :=
    hMd.trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have hupper : (H (2 ^ d) : ℝ) ≤ (d : ℝ) + 1218 := by
    exact_mod_cast power_bound k hk
  have hlog : Real.logb 2 (((2 : ℕ) ^ d : ℕ) : ℝ) = (d : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow]
    norm_num [Real.logb_self_eq_one]
  have hlower := hM (2 ^ d) hlarge
  rw [hlog] at hlower
  linarith

end Erdos624.OriginalConvention
