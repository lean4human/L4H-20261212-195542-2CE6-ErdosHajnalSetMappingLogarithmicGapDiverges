-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/Triple.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Erdos624.Support
import Erdos624.Counting
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace Erdos624.Disproof

open Finset

section TripleCounts

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Three independent binary coordinates are active on at most seven eighths of triples. -/
theorem binary_three_active_card_le (f : G →+ ZMod 2) (q : ℕ)
    (hG : Fintype.card G = 2 * q) :
    (Finset.univ.filter fun t : G × G × G =>
      f t.1 ≠ 0 ∨ f t.2.1 ≠ 0 ∨ f t.2.2 ≠ 0).card ≤ 7 * q ^ 3 := by
  classical
  let Z := Finset.univ.filter fun x : G => f x = 0
  have hactive := binary_hom_nonzero_card_le f q hG.le
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset G)) (p := fun x => f x = 0)
  simp only [Finset.card_univ] at hpartition
  have hZ : q ≤ Z.card := by
    change q ≤ (Finset.univ.filter fun x : G => f x = 0).card
    change (Finset.univ.filter fun x : G => f x = 0).card +
      (Finset.univ.filter fun x : G => f x ≠ 0).card = Fintype.card G at hpartition
    omega
  have hzero : (Finset.univ.filter fun t : G × G × G =>
      ¬(f t.1 ≠ 0 ∨ f t.2.1 ≠ 0 ∨ f t.2.2 ≠ 0)) = Z ×ˢ (Z ×ˢ Z) := by
    ext t
    simp [Z]
  have htpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (G × G × G)))
    (p := fun t => f t.1 ≠ 0 ∨ f t.2.1 ≠ 0 ∨ f t.2.2 ≠ 0)
  rw [hzero, Finset.card_product, Finset.card_product] at htpart
  simp only [Finset.card_univ, Fintype.card_prod, hG] at htpart
  have hcube : q ^ 3 ≤ Z.card ^ 3 := Nat.pow_le_pow_left hZ 3
  nlinarith [hcube]

end TripleCounts

section ForbiddenTriples

variable {G : Type*} [Fintype G]

theorem card_triple_first (P : G → Prop) [DecidablePred P] :
    (Finset.univ.filter fun t : G × G × G => P t.1).card =
      (Finset.univ.filter P).card * Fintype.card G ^ 2 := by
  have hset : (Finset.univ.filter fun t : G × G × G => P t.1) =
      (Finset.univ.filter P) ×ˢ (Finset.univ ×ˢ Finset.univ) := by
    ext t
    simp
  rw [hset, Finset.card_product, Finset.card_product]
  simp [pow_two]

theorem card_triple_middle [DecidableEq G] (g : G → G) :
    (Finset.univ.filter fun t : G × G × G => t.2.1 = g t.1).card =
      Fintype.card G ^ 2 := by
  rw [Finset.card_eq_sum_ones]
  simp only [Finset.sum_filter, Fintype.sum_prod_type]
  simp [pow_two, apply_ite]

theorem card_triple_last [DecidableEq G] (g : G → G → G) :
    (Finset.univ.filter fun t : G × G × G => t.2.2 = g t.1 t.2.1).card =
      Fintype.card G ^ 2 := by
  rw [Finset.card_eq_sum_ones]
  simp only [Finset.sum_filter, Fintype.sum_prod_type]
  simp [pow_two]

variable {W : Type*} [DecidableEq G] [Add G] [Zero G] [Zero W] [DecidableEq W]

/-- The first event excludes the inner kernel, and the other six ensure independence. -/
def forbiddenTripleEvents (f : G → W) : Fin 7 → Finset (G × G × G) :=
  ![Finset.univ.filter (fun t => f t.1 = 0),
    Finset.univ.filter (fun t => t.2.1 = 0),
    Finset.univ.filter (fun t => t.2.1 = t.1),
    Finset.univ.filter (fun t => t.2.2 = 0),
    Finset.univ.filter (fun t => t.2.2 = t.1),
    Finset.univ.filter (fun t => t.2.2 = t.2.1),
    Finset.univ.filter (fun t => t.2.2 = t.1 + t.2.1)]

theorem card_forbiddenTripleEvents (f : G → W) (b : ℕ)
    (hker : (Finset.univ.filter fun x => f x = 0).card ≤ b) :
    (Finset.univ.biUnion (forbiddenTripleEvents f)).card ≤
      (b + 6) * Fintype.card G ^ 2 := by
  have hcounts (i : Fin 7) : (forbiddenTripleEvents f i).card =
      ![(Finset.univ.filter fun x => f x = 0).card * Fintype.card G ^ 2,
        Fintype.card G ^ 2, Fintype.card G ^ 2, Fintype.card G ^ 2,
        Fintype.card G ^ 2, Fintype.card G ^ 2, Fintype.card G ^ 2] i := by
    fin_cases i
    · exact card_triple_first (fun x => f x = 0)
    · exact card_triple_middle (fun _ => 0)
    · exact card_triple_middle id
    · exact card_triple_last (fun _ _ => 0)
    · exact card_triple_last (fun x _ => x)
    · exact card_triple_last (fun _ y => y)
    · exact card_triple_last (fun x y => x + y)
  calc
    (Finset.univ.biUnion (forbiddenTripleEvents f)).card ≤
        ∑ i, (forbiddenTripleEvents f i).card := Finset.card_biUnion_le
    _ = (Finset.univ.filter fun x => f x = 0).card * Fintype.card G ^ 2 +
        6 * Fintype.card G ^ 2 := by
      simp_rw [hcounts]
      simp [Fin.sum_univ_succ]
      ring
    _ ≤ (b + 6) * Fintype.card G ^ 2 := by
      nlinarith [Nat.mul_le_mul_right (Fintype.card G ^ 2) hker]

end ForbiddenTriples

section SupportAverage

variable {I G : Type*} [Fintype I] [AddCommGroup G] [Fintype G]
  [Module (ZMod 2) G]

def tripleSupport (e : G →ₗ[ZMod 2] (I → ZMod 2)) (t : G × G × G) : Finset I :=
  Finset.univ.filter fun i => e t.1 i ≠ 0 ∨ e t.2.1 i ≠ 0 ∨ e t.2.2 i ≠ 0

theorem sum_tripleSupport_le (e : G →ₗ[ZMod 2] (I → ZMod 2)) (q : ℕ)
    (hG : Fintype.card G = 2 * q) :
    ∑ t : G × G × G, (tripleSupport e t).card ≤
      (7 * q ^ 3) * Fintype.card I := by
  classical
  have hcoord (i : I) :
      (Finset.univ.filter fun t : G × G × G =>
        e t.1 i ≠ 0 ∨ e t.2.1 i ≠ 0 ∨ e t.2.2 i ≠ 0).card ≤ 7 * q ^ 3 :=
    binary_three_active_card_le (((LinearMap.proj i).comp e).toAddMonoidHom) q hG
  calc
    ∑ t : G × G × G, (tripleSupport e t).card =
        ∑ i : I, (Finset.univ.filter fun t : G × G × G =>
          e t.1 i ≠ 0 ∨ e t.2.1 i ≠ 0 ∨ e t.2.2 i ≠ 0).card := by
      simp only [tripleSupport, Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    _ ≤ ∑ _i : I, 7 * q ^ 3 := Finset.sum_le_sum fun i _ => hcoord i
    _ = (7 * q ^ 3) * Fintype.card I := by simp [Nat.mul_comm]

/-- A sixteen-dimensional space supplies three independent vectors with small combined support. -/
theorem exists_short_admissible_triple [DecidableEq G]
    {W : Type*} [Zero W] [DecidableEq W]
    (e : G →ₗ[ZMod 2] (I → ZMod 2)) (f : G → W)
    (hG : Fintype.card G = 65536)
    (hker : (Finset.univ.filter fun x => f x = 0).card ≤ 16)
    (hI : 0 < Fintype.card I) :
    ∃ t : G × G × G, (∀ i, t ∉ forbiddenTripleEvents f i) ∧
      10 * (tripleSupport e t).card ≤ 9 * Fintype.card I := by
  classical
  let bad := Finset.univ.biUnion (forbiddenTripleEvents f)
  have hbad : bad.card ≤ 94489280512 := by
    simpa [bad, hG] using card_forbiddenTripleEvents f 16 hker
  have hcard : Fintype.card (G × G × G) = 281474976710656 := by
    simp [Fintype.card_prod, hG]
  have hgood : 281380487430144 ≤ Fintype.card (G × G × G) - bad.card := by omega
  have hsum : ∑ t : G × G × G, (tripleSupport e t).card ≤
      246290604621824 * Fintype.card I := by
    simpa using sum_tripleSupport_le e 32768 (by omega)
  have hbound : 10 * (∑ t : G × G × G, (tripleSupport e t).card) <
      (9 * Fintype.card I) * (Fintype.card (G × G × G) - bad.card) := by
    have := Nat.mul_le_mul_left (9 * Fintype.card I) hgood
    nlinarith
  obtain ⟨t, ht, hsmall⟩ := exists_outside_with_small_value bad
    (fun t => (tripleSupport e t).card) 10 (9 * Fintype.card I) hbound
  refine ⟨t, ?_, hsmall.le⟩
  intro i hi
  exact ht (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)

end SupportAverage

section Independence

variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]

theorem binary_triple_independent (x y z : G)
    (hx : x ≠ 0) (hy : y ≠ 0) (hyx : y ≠ x)
    (hz : z ≠ 0) (hzx : z ≠ x) (hzy : z ≠ y) (hzxy : z ≠ x + y) :
    LinearIndependent (ZMod 2) ![x, y, z] := by
  have hpair : LinearIndependent (ZMod 2) ![x, y] := by
    apply (LinearIndependent.pair_iff' hx).mpr
    intro a
    rcases binary_eq_zero_or_one a with rfl | rfl
    · simpa using hy.symm
    · simpa using hyx.symm
  have hrange : Set.range (![x, y] : Fin 2 → G) = {x, y} := by
    ext v
    simp [or_comm]
  have hspan : z ∉ Submodule.span (ZMod 2) (Set.range (![x, y] : Fin 2 → G)) := by
    rw [hrange, Submodule.mem_span_pair]
    rintro ⟨a, b, hab⟩
    rcases binary_eq_zero_or_one a with rfl | rfl <;>
      rcases binary_eq_zero_or_one b with rfl | rfl
    · exact hz (by simpa using hab.symm)
    · exact hzy (by simpa using hab.symm)
    · exact hzx (by simpa using hab.symm)
    · exact hzxy (by simpa using hab.symm)
  have hsnoc := hpair.finSnoc hspan
  have heq : Fin.snoc (![x, y] : Fin 2 → G) z = ![x, y, z] := by
    ext i
    fin_cases i <;> rfl
  rw [heq] at hsnoc
  exact hsnoc

end Independence

section ThreeSubspace

variable {I G W : Type*} [Fintype I] [AddCommGroup G] [Module (ZMod 2) G]
  [AddCommGroup W] [Module (ZMod 2) W]

theorem support_span_triple_subset (e : G →ₗ[ZMod 2] (I → ZMod 2)) (t : G × G × G) :
    subspaceSupport (Submodule.span (ZMod 2)
      (Set.range (fun j : Fin 3 => e (![t.1, t.2.1, t.2.2] j)))) ⊆ tripleSupport e t := by
  classical
  intro i hi
  obtain ⟨_, v, hv, hvi⟩ := Finset.mem_filter.mp hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  by_contra hn
  simp only [not_or, not_not] at hn
  have hcoords (j : Fin 3) : e (![t.1, t.2.1, t.2.2] j) i = 0 := by
    fin_cases j
    · exact hn.1
    · exact hn.2.1
    · exact hn.2.2
  have hspan : Submodule.span (ZMod 2)
      (Set.range (fun j : Fin 3 => e (![t.1, t.2.1, t.2.2] j))) ≤
      LinearMap.ker (LinearMap.proj i) := by
    apply Submodule.span_le.mpr
    rintro w ⟨j, rfl⟩
    exact hcoords j
  exact hvi (hspan hv)

/-- A small three-dimensional subspace on which the inner denominator is nonzero. -/
theorem exists_short_three_subspace_of_embedding [Fintype G] [DecidableEq W]
    (e : G →ₗ[ZMod 2] (I → ZMod 2)) (he : Function.Injective e)
    (f : (I → ZMod 2) →ₗ[ZMod 2] W)
    (hG : Fintype.card G = 65536)
    (hker : (Finset.univ.filter fun x : G => f (e x) = 0).card ≤ 16)
    (hI : 0 < Fintype.card I) :
    ∃ D : Submodule (ZMod 2) (I → ZMod 2),
      D ≤ LinearMap.range e ∧ Module.finrank (ZMod 2) D = 3 ∧
      10 * (subspaceSupport D).card ≤ 9 * Fintype.card I ∧
      ∃ v ∈ D, f v ≠ 0 := by
  classical
  obtain ⟨t, ht, hsmall⟩ := exists_short_admissible_triple e (fun x => f (e x)) hG hker hI
  have h0 : f (e t.1) ≠ 0 := by simpa [forbiddenTripleEvents] using ht 0
  have hy : t.2.1 ≠ 0 := by simpa [forbiddenTripleEvents] using ht 1
  have hyx : t.2.1 ≠ t.1 := by simpa [forbiddenTripleEvents] using ht 2
  have hz : t.2.2 ≠ 0 := by simpa [forbiddenTripleEvents] using ht 3
  have hzx : t.2.2 ≠ t.1 := by simpa [forbiddenTripleEvents] using ht 4
  have hzy : t.2.2 ≠ t.2.1 := by simpa [forbiddenTripleEvents] using ht 5
  have hzxy : t.2.2 ≠ t.1 + t.2.1 := by simpa [forbiddenTripleEvents] using ht 6
  have hx : t.1 ≠ 0 := by
    intro h
    apply h0
    simp [h]
  have hlin := binary_triple_independent t.1 t.2.1 t.2.2 hx hy hyx hz hzx hzy hzxy
  have himage : LinearIndependent (ZMod 2)
      (fun j : Fin 3 => e (![t.1, t.2.1, t.2.2] j)) :=
    (e.linearIndependent_iff_of_injOn he.injOn).mpr hlin
  let D := Submodule.span (ZMod 2)
    (Set.range (fun j : Fin 3 => e (![t.1, t.2.1, t.2.2] j)))
  refine ⟨D, ?_, ?_, ?_, e t.1, ?_, h0⟩
  · apply Submodule.span_le.mpr
    rintro v ⟨j, rfl⟩
    exact ⟨![t.1, t.2.1, t.2.2] j, rfl⟩
  · exact (finrank_span_eq_card himage).trans (by decide)
  · exact (Nat.mul_le_mul_left 10 (Finset.card_le_card (support_span_triple_subset e t))).trans hsmall
  · exact Submodule.subset_span ⟨0, rfl⟩

end ThreeSubspace

end Erdos624.Disproof
