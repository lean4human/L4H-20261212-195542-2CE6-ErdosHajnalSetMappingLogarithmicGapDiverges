-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/Construction.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Erdos624.OuterSystems
import Erdos624.InnerSystems
import Erdos624.RepairSystems
import Erdos624.Assembly

namespace Erdos624.Disproof

open Finset

/-- The bounded gap coloring constructed from the outer, inner, and repair choices. -/
theorem constant_gap_colouring (k : ℕ) (hk : 2000 ≤ k) :
    ∃ f : Finset (Fin (2 ^ (100 * k))) → Fin (2 ^ (100 * k)), Covers f (100 * k + 1217) := by
  classical
  let I := Fin (2 ^ (100 * k))
  let V := I → ZMod 2
  let O := V →ₗ[ZMod 2] OuterField k × OuterField k
  let J := V →ₗ[ZMod 2] InnerField k × InnerField k
  let : Fintype O := Fintype.ofInjective (fun f : O => (f : V → OuterField k × OuterField k))
    DFunLike.coe_injective
  let : Fintype J := Fintype.ofInjective (fun f : J => (f : V → InnerField k × InnerField k))
    DFunLike.coe_injective
  have hcard : Fintype.card I = 2 ^ (100 * k) := Fintype.card_fin _
  obtain ⟨outer, houter⟩ := exists_good_outer_system (I := I) k hk hcard
  have hinner (x : I) := exists_bounded_inner_system (I := I) k hk hcard (outer x)
  let inner (x : I) := Classical.choose (hinner x)
  have hbounded (x : I) := Classical.choose_spec (hinner x)
  let labels (x : I) := labelsFromPairs (outer x) (inner x)
  have hbranchExists (x : I) := exists_covering_branch k hk hcard (labels x) (hbounded x)
  let branch (x : I) := Classical.choose (hbranchExists x)
  have hbranch (x : I) := Classical.choose_spec (hbranchExists x)
  have hcover : Covers (assembleColour (0, 0) branch) (100 * k + 1217) := by
    apply assembleColour_covers
    intro Y hY
    obtain ⟨x, hxY, hlow, hgood⟩ := houter Y hY
    refine ⟨x, hxY, ?_⟩
    intro c
    have hupp : (sourceTail Y x).card ≤ 100 * k + 1217 :=
      (Finset.card_le_card (sourceTail_subset Y x)).trans_eq hY
    have hgoodLabels : goodOuter (labels x) (sourceTail Y x) k :=
      (goodOuter_labelsFromPairs (outer x) (inner x) (sourceTail Y x) k).mpr hgood
    obtain ⟨B, hB, hBc⟩ := hbranch x (sourceTail Y x) hlow hupp hgoodLabels c
    exact ⟨B, hB.trans (sourceTail_subset Y x), (fun z hz => sourceTail_gt Y x z (hB hz)), hBc⟩
  have hkpos : 0 < k := by omega
  refine ⟨(paletteEquiv k hkpos) ∘ assembleColour (0, 0) branch, ?_⟩
  exact covers_comp hcover (paletteEquiv k hkpos).surjective

theorem eventual_power_cover : ∃ D : ℕ, ∀ d : ℕ, D ≤ d → 100 ∣ d →
    ∃ f : Finset (Fin (2 ^ d)) → Fin (2 ^ d), Covers f (d + 1217) := by
  refine ⟨200000, ?_⟩
  intro d hd hdiv
  obtain ⟨k, rfl⟩ := hdiv
  exact constant_gap_colouring k (by omega)

/-- A refutation of the exact proposition extracted from the pinned Erdős 624 statement. -/
theorem erdos_624_false : ¬ Erdos624.Statement := by
  unfold Erdos624.Statement
  exact not_tendsto_of_eventual_power_cover 1217 eventual_power_cover

end Erdos624.Disproof
