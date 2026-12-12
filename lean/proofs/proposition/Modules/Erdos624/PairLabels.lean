-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/PairLabels.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Erdos624.RepairLists
import Erdos624.RandomLinear

namespace Erdos624.Disproof

variable {I F G : Type*}
  [Field F] [Field G] [Algebra (ZMod 2) F] [Algebra (ZMod 2) G]

def labelsFromPairs
    (outer : (I → ZMod 2) →ₗ[ZMod 2] F × F)
    (inner : F → (I → ZMod 2) →ₗ[ZMod 2] G × G) : BranchLabels I F G where
  outerU := (LinearMap.fst (ZMod 2) F F).comp outer
  outerV := (LinearMap.snd (ZMod 2) F F).comp outer
  innerU a := (LinearMap.fst (ZMod 2) G G).comp (inner a)
  innerV a := (LinearMap.snd (ZMod 2) G G).comp (inner a)

theorem outerKernel_labelsFromPairs [DecidableEq I]
    (outer : (I → ZMod 2) →ₗ[ZMod 2] F × F)
    (inner : F → (I → ZMod 2) →ₗ[ZMod 2] G × G) (B : Finset I) :
    outerKernel (labelsFromPairs outer inner) B = coordinateSpace B ⊓ LinearMap.ker outer := by
  ext v
  simp [outerKernel, labelsFromPairs, LinearMap.mem_ker, Prod.ext_iff]

theorem goodOuter_labelsFromPairs [DecidableEq I]
    (outer : (I → ZMod 2) →ₗ[ZMod 2] F × F)
    (inner : F → (I → ZMod 2) →ₗ[ZMod 2] G × G) (B : Finset I) (k : ℕ) :
    goodOuter (labelsFromPairs outer inner) B k ↔
      Module.finrank (ZMod 2)
        (coordinateSpace B ⊓ LinearMap.ker outer : Submodule (ZMod 2) (I → ZMod 2)) ≤ k := by
  rw [goodOuter, outerKernel_labelsFromPairs]

def pairDifference (b : G) : (G × G) →ₗ[ZMod 2] G :=
  LinearMap.fst (ZMod 2) G G - b • LinearMap.snd (ZMod 2) G G

def pairDifferenceRestriction (D : Submodule (ZMod 2) (I → ZMod 2)) (b : G) :
    ((I → ZMod 2) →ₗ[ZMod 2] G × G) →+ (D →ₗ[ZMod 2] G) where
  toFun f := ((pairDifference b).comp f).comp D.subtype
  map_zero' := by ext v; simp
  map_add' f g := by ext v; simp

theorem pairDifferenceRestriction_surjective (D : Submodule (ZMod 2) (I → ZMod 2)) (b : G) :
    Function.Surjective (pairDifferenceRestriction D b) := by
  intro f
  obtain ⟨g, hg⟩ := f.exists_extend
  refine ⟨g.prod 0, ?_⟩
  ext v
  have h := LinearMap.congr_fun hg v
  simpa [pairDifferenceRestriction, pairDifference] using h

theorem pairDifferenceRestriction_zero_weight
    (D : Submodule (ZMod 2) (I → ZMod 2)) (b : G)
    [Fintype ((I → ZMod 2) →ₗ[ZMod 2] G × G)] [Fintype (D →ₗ[ZMod 2] G)]
    [DecidableEq (D →ₗ[ZMod 2] G)] :
    ∑ f ∈ Finset.univ.filter (fun f : (I → ZMod 2) →ₗ[ZMod 2] G × G =>
      pairDifferenceRestriction D b f = 0), uniformWeight ((I → ZMod 2) →ₗ[ZMod 2] G × G) f =
      (Fintype.card (D →ₗ[ZMod 2] G) : ℝ)⁻¹ :=
  surjective_hom_fiber_weight (pairDifferenceRestriction D b)
    (pairDifferenceRestriction_surjective D b) 0

end Erdos624.Disproof
