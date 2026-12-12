-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/Labels.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Erdos624.Coordinates
import Erdos624.Markers

namespace Erdos624.Disproof

open Module

variable (I F G : Type*) [Field F] [Field G]
  [Algebra (ZMod 2) F] [Algebra (ZMod 2) G]

structure BranchLabels where
  outerU : (I → ZMod 2) →ₗ[ZMod 2] F
  outerV : (I → ZMod 2) →ₗ[ZMod 2] F
  innerU : F → (I → ZMod 2) →ₗ[ZMod 2] G
  innerV : F → (I → ZMod 2) →ₗ[ZMod 2] G

namespace BranchLabels

variable {I F G} [Fintype I] [DecidableEq I]

def restrict (L : BranchLabels I F G) (B : Finset I) : BranchLabels B F G where
  outerU := L.outerU.comp (extendByZero B)
  outerV := L.outerV.comp (extendByZero B)
  innerU a := (L.innerU a).comp (extendByZero B)
  innerV a := (L.innerV a).comp (extendByZero B)

noncomputable def ratioColour (L : BranchLabels I F G) (v : I → ZMod 2) : F × G := by
  classical
  exact if L.outerV v = 0 then (0, 0) else
    let a := L.outerU v / L.outerV v
    if L.innerV a v = 0 then (0, 0) else (a, L.innerU a v / L.innerV a v)

omit [Fintype I] in
theorem ratioColour_restrict (L : BranchLabels I F G) (B : Finset I) (v : B → ZMod 2) :
    (L.restrict B).ratioColour v = L.ratioColour (extendByZero B v) := rfl

omit [Fintype I] [DecidableEq I] in
theorem ratioColour_eq (L : BranchLabels I F G) (v : I → ZMod 2) (a : F) (b : G)
    (hV : L.outerV v ≠ 0) (hiV : L.innerV a v ≠ 0)
    (hU : L.outerU v = a * L.outerV v) (hiU : L.innerU a v = b * L.innerV a v) :
    L.ratioColour v = (a, b) := by
  have ha : L.outerU v / L.outerV v = a := (div_eq_iff hV).mpr hU
  have hb : L.innerU a v / L.innerV a v = b := (div_eq_iff hiV).mpr hiU
  simp [ratioColour, hV, ha, hiV, hb]

noncomputable def constraintKernel (L : BranchLabels I F G) (a : F) (b : G) :
    Submodule (ZMod 2) (I → ZMod 2) :=
  LinearMap.ker (parityMap.prod ((L.outerU - a • L.outerV).prod (L.innerU a - b • L.innerV a)))

omit [DecidableEq I] in
theorem mem_constraintKernel (L : BranchLabels I F G) (a : F) (b : G) (v : I → ZMod 2) :
    v ∈ L.constraintKernel a b ↔
      parityMap v = 0 ∧ L.outerU v = a * L.outerV v ∧ L.innerU a v = b * L.innerV a v := by
  simp [constraintKernel, LinearMap.mem_ker, sub_eq_zero, smul_eq_mul]

omit [DecidableEq I] in
theorem constraintKernel_finrank [FiniteDimensional (ZMod 2) F] [FiniteDimensional (ZMod 2) G]
    (L : BranchLabels I F G) (a : F) (b : G)
    (hdim : 1 + finrank (ZMod 2) F + finrank (ZMod 2) G + 16 ≤ Fintype.card I) :
    16 ≤ finrank (ZMod 2) (L.constraintKernel a b) := by
  apply sixteen_le_constraint_kernel
  simpa using hdim

omit [DecidableEq I] in
/-- On a source domain, every color has a ratio witness or one of the two repair markers. -/
theorem classification [FiniteDimensional (ZMod 2) F] [FiniteDimensional (ZMod 2) G]
    (L : BranchLabels I F G) (a : F) (b : G)
    (hdim : 1 + finrank (ZMod 2) F + finrank (ZMod 2) G + 16 ≤ Fintype.card I) :
    (∃ v ∈ L.constraintKernel a b, L.ratioColour v = (a, b)) ∨
    (∃ v : I → ZMod 2, v ∈ L.constraintKernel a b ∧ v ≠ 0 ∧ L.innerV a v = 0 ∧
      31 * (vectorSupport v).card ≤ 16 * Fintype.card I) ∨
    (∃ D : Submodule (ZMod 2) (I → ZMod 2),
      D ≤ L.constraintKernel a b ∧ finrank (ZMod 2) D = 3 ∧
      10 * (subspaceSupport D).card ≤ 9 * Fintype.card I ∧
      (∀ v ∈ D, L.outerU v = 0 ∧ L.outerV v = 0) ∧
      ∃ v ∈ D, L.innerV a v ≠ 0) := by
  have hI : 0 < Fintype.card I := by omega
  rcases marker_dichotomy (L.constraintKernel a b) L.outerV (L.innerV a)
    (L.constraintKernel_finrank a b hdim) hI with he | hi | ho
  · obtain ⟨v, hv, hV, hiV⟩ := he
    have hconstraints := (L.mem_constraintKernel a b v).mp hv
    exact Or.inl ⟨v, hv, L.ratioColour_eq v a b hV hiV hconstraints.2.1 hconstraints.2.2⟩
  · exact Or.inr (Or.inl hi)
  · obtain ⟨D, hDK, hDdim, hDsmall, hzero, hnonzero⟩ := ho
    refine Or.inr (Or.inr ⟨D, hDK, hDdim, hDsmall, ?_, hnonzero⟩)
    intro v hv
    have hconstraints := (L.mem_constraintKernel a b v).mp (hDK hv)
    refine ⟨?_, hzero v hv⟩
    rw [hconstraints.2.1, hzero v hv, mul_zero]

end BranchLabels

end Erdos624.Disproof
