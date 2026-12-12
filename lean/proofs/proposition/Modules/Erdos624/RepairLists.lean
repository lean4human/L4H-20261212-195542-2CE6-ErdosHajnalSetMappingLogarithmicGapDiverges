-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/RepairLists.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Erdos624.Labels

namespace Erdos624.Disproof

open Finset Module

variable {I F G : Type*} [Fintype I] [DecidableEq I]
  [Field F] [Field G] [Algebra (ZMod 2) F] [Algebra (ZMod 2) G]

def outerKernel (L : BranchLabels I F G) (B : Finset I) : Submodule (ZMod 2) (I → ZMod 2) :=
  coordinateSpace B ⊓ (LinearMap.ker L.outerU ⊓ LinearMap.ker L.outerV)

def goodOuter (L : BranchLabels I F G) (B : Finset I) (k : ℕ) : Prop :=
  finrank (ZMod 2) (outerKernel L B) ≤ k

theorem goodOuter_mono (L : BranchLabels I F G) {B C : Finset I} {k : ℕ}
    (hBC : B ⊆ C) (hC : goodOuter L C k) : goodOuter L B k := by
  apply le_trans (Submodule.finrank_mono ?_) hC
  exact inf_le_inf_right _ (coordinateSpace_mono hBC)

def innerMarker (L : BranchLabels I F G) (a : F) (A : Finset I) : Prop :=
  A.Nonempty ∧ A.card % 2 = 0 ∧
    L.outerU (indicatorVector A) = a * L.outerV (indicatorVector A) ∧
    L.innerU a (indicatorVector A) = 0 ∧ L.innerV a (indicatorVector A) = 0

def outerMarker (L : BranchLabels I F G) (a : F) (b : G)
    (D : Submodule (ZMod 2) (I → ZMod 2)) : Prop :=
  finrank (ZMod 2) D = 3 ∧
    (∀ v ∈ D, L.outerU v = 0 ∧ L.outerV v = 0 ∧ L.innerU a v = b * L.innerV a v) ∧
    ∃ v ∈ D, L.innerV a v ≠ 0

section Lists

variable [Fintype F] [Fintype G]

noncomputable def firstRepairGroups (L : BranchLabels I F G) (B : Finset I) (k : ℕ) : Finset F := by
  classical
  exact Finset.univ.filter fun a => ∃ A ⊆ B, A.card ≤ 53 * k ∧ innerMarker L a A

noncomputable def firstRepairList (L : BranchLabels I F G) (B : Finset I) (k : ℕ) : Finset (F × G) := by
  classical
  exact if goodOuter L B k ∧ B.card % 2 = 1 ∧ B.card ≤ 75 * k + 1 then
    (firstRepairGroups L B k) ×ˢ Finset.univ else ∅

noncomputable def secondRepairList (L : BranchLabels I F G) (B : Finset I) (k : ℕ) : Finset (F × G) := by
  classical
  exact if goodOuter L B k ∧ B.card % 2 = 1 ∧ B.card ≤ 100 * k + 1217 then
    Finset.univ.filter fun c : F × G =>
      ∃ D : Submodule (ZMod 2) (I → ZMod 2),
        subspaceSupport D ⊆ B ∧ (subspaceSupport D).card ≤ 91 * k ∧ outerMarker L c.1 c.2 D
  else ∅

omit [Fintype I] in
theorem firstRepairList_card_le (L : BranchLabels I F G) (B : Finset I) (k R : ℕ)
    (hgroups : (firstRepairGroups L B k).card ≤ R) :
    (firstRepairList L B k).card ≤ R * Fintype.card G := by
  classical
  unfold firstRepairList
  split
  · simpa only [Finset.card_product, Finset.card_univ] using Nat.mul_le_mul_right _ hgroups
  · simp

omit [Fintype I] in
theorem firstRepairList_mem (L : BranchLabels I F G) (B A : Finset I) (k : ℕ) (a : F) (b : G)
    (hgood : goodOuter L B k) (hodd : B.card % 2 = 1) (hsize : B.card ≤ 75 * k + 1)
    (hAB : A ⊆ B) (hA : A.card ≤ 53 * k) (hmarker : innerMarker L a A) :
    (a, b) ∈ firstRepairList L B k := by
  classical
  simp only [firstRepairList, hgood, hodd, hsize, and_self, ↓reduceIte, Finset.mem_product,
    Finset.mem_univ, and_true]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, A, hAB, hA, hmarker⟩

theorem secondRepairList_mem (L : BranchLabels I F G) (B : Finset I) (k : ℕ) (a : F) (b : G)
    (hgood : goodOuter L B k) (hodd : B.card % 2 = 1) (hsize : B.card ≤ 100 * k + 1217)
    (D : Submodule (ZMod 2) (I → ZMod 2)) (hDB : subspaceSupport D ⊆ B)
    (hDsize : (subspaceSupport D).card ≤ 91 * k) (hmarker : outerMarker L a b D) :
    (a, b) ∈ secondRepairList L B k := by
  classical
  simp only [secondRepairList, hgood, hodd, hsize, and_self, ↓reduceIte,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨D, hDB, hDsize, hmarker⟩

theorem secondRepairList_witness (L : BranchLabels I F G) (B : Finset I) (k : ℕ)
    (a : F) (b : G) (hc : (a, b) ∈ secondRepairList L B k) :
    ∃ v ∈ outerKernel L B, L.innerV a v ≠ 0 ∧ L.innerU a v = b * L.innerV a v := by
  classical
  unfold secondRepairList at hc
  split at hc
  · obtain ⟨_, D, hDB, _, hDdim, heq, v, hv, hne⟩ := Finset.mem_filter.mp hc
    obtain ⟨hU, hV, hi⟩ := heq v hv
    refine ⟨v, ?_, hne, hi⟩
    exact ⟨le_coordinateSpace_iff.mpr hDB hv, hU, hV⟩
  · simp at hc

theorem secondRepairList_group_card_le [DecidableEq F] [DecidableEq G]
    (L : BranchLabels I F G) (B : Finset I) (k : ℕ)
    (hgood : goodOuter L B k) (a : F) :
    (Finset.univ.filter fun b : G => (a, b) ∈ secondRepairList L B k).card ≤ 2 ^ k := by
  classical
  let W := outerKernel L B
  let : Fintype W := Fintype.ofFinite W
  let candidates : Finset G := Finset.univ.image fun v : W => L.innerU a v / L.innerV a v
  have hsub : (Finset.univ.filter fun b : G => (a, b) ∈ secondRepairList L B k) ⊆ candidates := by
    intro b hb
    obtain ⟨v, hv, hne, heq⟩ := secondRepairList_witness L B k a b (Finset.mem_filter.mp hb).2
    exact Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_univ _, (div_eq_iff hne).mpr heq⟩
  calc
    (Finset.univ.filter fun b : G => (a, b) ∈ secondRepairList L B k).card ≤ candidates.card :=
      Finset.card_le_card hsub
    _ ≤ Fintype.card W := by
      simpa only [Finset.card_univ] using
        (Finset.card_image_le (s := (Finset.univ : Finset W))
          (f := fun v : W => L.innerU a v / L.innerV a v))
    _ ≤ 2 ^ k := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2)]
      simpa using Nat.pow_le_pow_right (n := 2) (by decide) hgood

theorem secondRepairList_fibre_card_le [DecidableEq F]
    (L : BranchLabels I F G) (B : Finset I) (k : ℕ)
    (hgood : goodOuter L B k) (a : F) :
    ((secondRepairList L B k).filter fun c : F × G => c.1 = a).card ≤ 2 ^ k := by
  classical
  apply le_trans _ (secondRepairList_group_card_le L B k hgood a)
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro c hc
    obtain ⟨hc, ha⟩ := Finset.mem_filter.mp hc
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [← ha, Prod.mk.eta] using hc
  · intro c hc d hd hcd
    exact Prod.ext ((Finset.mem_filter.mp hc).2.trans (Finset.mem_filter.mp hd).2.symm) hcd

theorem secondRepairList_card_le [DecidableEq F]
    (L : BranchLabels I F G) (B : Finset I) (k R : ℕ)
    (hgood : goodOuter L B k)
    (hgroups : ((secondRepairList L B k).image Prod.fst).card ≤ R) :
    (secondRepairList L B k).card ≤ R * 2 ^ k := by
  classical
  calc
    (secondRepairList L B k).card =
        ∑ a ∈ (secondRepairList L B k).image Prod.fst,
          ((secondRepairList L B k).filter fun c => c.1 = a).card :=
      Finset.card_eq_sum_card_image Prod.fst (secondRepairList L B k)
    _ ≤ ∑ _a ∈ (secondRepairList L B k).image Prod.fst, 2 ^ k :=
      Finset.sum_le_sum fun a _ => secondRepairList_fibre_card_le L B k hgood a
    _ = ((secondRepairList L B k).image Prod.fst).card * 2 ^ k := by simp
    _ ≤ R * 2 ^ k := Nat.mul_le_mul_right _ hgroups

end Lists

end Erdos624.Disproof
