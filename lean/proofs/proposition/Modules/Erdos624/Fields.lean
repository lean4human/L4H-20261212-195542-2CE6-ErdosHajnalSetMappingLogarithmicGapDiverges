-- Based on Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, Erdos624/Fields.lean.
-- Licensed under the Apache License, Version 2.0.
-- https://www.apache.org/licenses/LICENSE-2.0
-- Source revision: 1d8e417b81fe7e6e01034cd4362300ac4f92aab7. Adapted for the registered target environment.
import Mathlib.FieldTheory.Finite.GaloisField

namespace Erdos624.Disproof

abbrev OuterField (k : ℕ) := GaloisField 2 (60 * k)
abbrev InnerField (k : ℕ) := GaloisField 2 (40 * k)

noncomputable instance outerFieldFintype (k : ℕ) : Fintype (OuterField k) :=
  Fintype.ofFinite _

noncomputable instance innerFieldFintype (k : ℕ) : Fintype (InnerField k) :=
  Fintype.ofFinite _

theorem outerField_finrank (k : ℕ) (hk : 0 < k) :
    Module.finrank (ZMod 2) (OuterField k) = 60 * k :=
  GaloisField.finrank 2 (by omega)

theorem innerField_finrank (k : ℕ) (hk : 0 < k) :
    Module.finrank (ZMod 2) (InnerField k) = 40 * k :=
  GaloisField.finrank 2 (by omega)

theorem outerField_card (k : ℕ) (hk : 0 < k) :
    Fintype.card (OuterField k) = 2 ^ (60 * k) := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 (60 * k) (by omega)

theorem innerField_card (k : ℕ) (hk : 0 < k) :
    Fintype.card (InnerField k) = 2 ^ (40 * k) := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 (40 * k) (by omega)

theorem palette_card (k : ℕ) (hk : 0 < k) :
    Fintype.card (OuterField k × InnerField k) = 2 ^ (100 * k) := by
  rw [Fintype.card_prod, outerField_card k hk, innerField_card k hk, ← pow_add]
  congr 1
  omega

noncomputable def paletteEquiv (k : ℕ) (hk : 0 < k) :
    (OuterField k × InnerField k) ≃ Fin (2 ^ (100 * k)) :=
  Fintype.equivFinOfCardEq (palette_card k hk)

end Erdos624.Disproof
