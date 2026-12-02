import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Finite-field subfield tower `ZMod p ⊆ 𝕂 ⊆ 𝔽`

This file builds, for every prime `p` and exponents `a ∣ b` with `a, b ≠ 0`, a finite-field
subfield tower

  `𝕃 = ZMod p  ⊆  𝕂 ≅ GF(pᵃ)  ⊆  𝔽 ≅ GF(p^b)`

with the field/`Fintype`/`DecidableEq` instances, the subfield embedding `[Algebra 𝕂 𝔽]`,
the prime-subfield embeddings `[Algebra (ZMod p) 𝕂]` and `[Algebra (ZMod p) 𝔽]` made
tower-compatible (`IsScalarTower`), the cardinality facts `|𝕂| = pᵃ`, `|𝔽| = p^b`, and the
§15 `𝕃`-basis `Module.Basis (Fin b) (ZMod p) 𝔽` of Moshkovitz–Raz (MR), *Two Query PCP with
Sub-Constant Error* (the coordinate system underlying `vecOf : 𝔽 ↪ 𝕃^b`).

These are the field data required by `Lemma95FinalRMHadLRConstructionInputRealization`, the input
of the Reed–Muller ⋄ Hadamard construction of Lemma 9.5: `L K F`, `[Algebra L F]`,
`[Algebra K F]`, the three cardinalities and the §15 basis `Module.Basis (Fin extensionDegree) L F`.
The parameter choice of §9.6 for Theorem 14 needs a proper subfield `𝕂 ⊊ 𝔽` (so `b > a`) with
`|𝕂| = pᵃ` arbitrarily large; it chooses `a, b`, and this file provides the tower for any `a ∣ b`
(`exists_properFiniteFieldTower` for `a < b`).

## Mathematics

Everything is a direct consequence of mathlib's finite-field theory:

* `GaloisField p n` is the splitting field of `Xᵖⁿ − X` over `ZMod p`; it carries
  `Algebra (ZMod p) (GaloisField p n)` and is `Finite`.
* `GaloisField.finrank : Module.finrank (ZMod p) (GaloisField p n) = n` (for `n ≠ 0`),
  hence `GaloisField.card : Nat.card (GaloisField p n) = pⁿ`.
* The subfield embedding `GF(pᵃ) ↪ GF(p^b)` for `a ∣ b` is
  `FiniteField.nonempty_algHom_of_finrank_dvd`: since `finrank (ZMod p) 𝕂 = a ∣ b =
  finrank (ZMod p) 𝔽`, there is an injective `𝕂 →ₐ[ZMod p] 𝔽`, which (being a ring hom out of
  a field) endows `𝔽` with an `Algebra 𝕂` structure via `RingHom.toAlgebra`.
-/

noncomputable section

open Polynomial

namespace PCP.MRTwoQuery
section

/--
A finite-field subfield tower `ZMod p ⊆ 𝕂 ⊆ 𝔽` with `|𝕂| = pᵃ`, `|𝔽| = p^b`, the §15 prime
basis, and tower-compatible embeddings.

The prime subfield `𝕃 = ZMod p` is left implicit (it is `ZMod p` itself, with
`Fintype.card (ZMod p) = p`); the structure exposes `𝕂` (the intermediate subfield) and `𝔽`
(the ambient field) together with the data used by the §9.5/§9.6 Reed–Muller ⋄ Hadamard
construction.
-/
structure FiniteFieldTower (p a b : ℕ) [Fact p.Prime] where
  /-- The intermediate subfield `𝕂 ≅ GF(pᵃ)`. -/
  K : Type
  /-- The ambient field `𝔽 ≅ GF(p^b)`. -/
  F : Type
  [fieldK : Field K]
  [fieldF : Field F]
  [fintypeK : Fintype K]
  [fintypeF : Fintype F]
  [decEqK : DecidableEq K]
  [decEqF : DecidableEq F]
  [fintypeFunits : Fintype Fˣ]
  /-- Prime-subfield embedding `ZMod p ↪ 𝕂`. -/
  [algebraZModpK : Algebra (ZMod p) K]
  /-- Prime-subfield embedding `ZMod p ↪ 𝔽`. -/
  [algebraZModpF : Algebra (ZMod p) F]
  /-- The subfield embedding `𝕂 ↪ 𝔽` (the proper containment `𝕂 ⊊ 𝔽` when `a < b`). -/
  [algebraKF : Algebra K F]
  /-- The three embeddings form a tower `ZMod p → 𝕂 → 𝔽`. -/
  [scalarTower : IsScalarTower (ZMod p) K F]
  /-- `|𝕂| = pᵃ`. -/
  cardK : Fintype.card K = p ^ a
  /-- `|𝔽| = p^b`. -/
  cardF : Fintype.card F = p ^ b
  /-- The §15 `𝕃`-basis of `𝔽` (`𝕃 = ZMod p`, `dim = b`), whose coordinate map is
  the linear identification `𝔽 ↪ (ZMod p)^b` used by the Reed–Muller ⋄ Hadamard encodings. -/
  basis : Module.Basis (Fin b) (ZMod p) F

attribute [instance] FiniteFieldTower.fieldK FiniteFieldTower.fieldF
  FiniteFieldTower.fintypeK FiniteFieldTower.fintypeF
  FiniteFieldTower.decEqK FiniteFieldTower.decEqF FiniteFieldTower.fintypeFunits
  FiniteFieldTower.algebraZModpK FiniteFieldTower.algebraZModpF
  FiniteFieldTower.algebraKF FiniteFieldTower.scalarTower

namespace FiniteFieldTower

/-- The `Fintype.card` of the prime subfield level is `p`. -/
theorem cardZModp (p : ℕ) [Fact p.Prime] : Fintype.card (ZMod p) = p :=
  ZMod.card p

/-- `|𝕂| < |𝔽|` whenever `a < b`, so `𝕂 ⊊ 𝔽`. -/
theorem cardK_lt_cardF {p a b : ℕ} [hp : Fact p.Prime] (T : FiniteFieldTower p a b)
    (hab : a < b) : Fintype.card T.K < Fintype.card T.F := by
  rw [T.cardK, T.cardF]
  exact Nat.pow_lt_pow_right hp.out.one_lt hab

end FiniteFieldTower

/--
For every prime `p` and exponents `a ∣ b` with `a ≠ 0` and `b ≠ 0`, a finite-field subfield
tower `ZMod p ⊆ GF(pᵃ) ⊆ GF(p^b)`.

The intermediate field is `GF(pᵃ)`, the ambient field is `GF(p^b)`, and the subfield embedding
`GF(pᵃ) ↪ GF(p^b)` is mathlib's `FiniteField.nonempty_algHom_of_finrank_dvd` (an injective
`ZMod p`-algebra map exists because `finrank (ZMod p) GF(pᵃ) = a ∣ b = finrank (ZMod p)
GF(p^b)`). Taking `a < b` gives a proper tower `GF(pᵃ) ⊊ GF(p^b)`.
-/
noncomputable def buildFiniteFieldTower (p a b : ℕ) [Fact p.Prime]
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ∣ b) :
    FiniteFieldTower p a b :=
  letI fintK : Fintype (GaloisField p a) := Fintype.ofFinite _
  letI fintF : Fintype (GaloisField p b) := Fintype.ofFinite _
  let decK : DecidableEq (GaloisField p a) := Classical.decEq _
  let decF : DecidableEq (GaloisField p b) := Classical.decEq _
  letI fintFunits : Fintype (GaloisField p b)ˣ := Fintype.ofFinite _
  -- The subfield embedding `GF(pᵃ) →ₐ[ZMod p] GF(p^b)` from `a ∣ b`.
  let f : GaloisField p a →ₐ[ZMod p] GaloisField p b :=
    (FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p)
      (K := GaloisField p a) (L := GaloisField p b)
      (by
        rw [GaloisField.finrank (p := p) (n := a) ha,
          GaloisField.finrank (p := p) (n := b) hb]
        exact hab)).some
  -- Endow `GF(p^b)` with the `Algebra (GF(pᵃ))` structure from the embedding.
  letI algKF : Algebra (GaloisField p a) (GaloisField p b) := (f.toRingHom).toAlgebra
  -- The three embeddings form a scalar tower (the `ZMod p`-algebra map commutes through `f`).
  haveI scalarTower : IsScalarTower (ZMod p) (GaloisField p a) (GaloisField p b) := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    show algebraMap (ZMod p) (GaloisField p b) x
       = (algebraMap (GaloisField p a) (GaloisField p b)) (algebraMap (ZMod p) (GaloisField p a) x)
    have hfx :
        (algebraMap (GaloisField p a) (GaloisField p b))
            (algebraMap (ZMod p) (GaloisField p a) x)
          = f (algebraMap (ZMod p) (GaloisField p a) x) := rfl
    rw [hfx, AlgHom.commutes]
  { K := GaloisField p a
    F := GaloisField p b
    cardK := by
      rw [Fintype.card_eq_nat_card]; exact GaloisField.card (p := p) (n := a) ha
    cardF := by
      rw [Fintype.card_eq_nat_card]; exact GaloisField.card (p := p) (n := b) hb
    basis :=
      Module.finBasisOfFinrankEq (ZMod p) (GaloisField p b)
        (GaloisField.finrank (p := p) (n := b) hb) }

theorem nonempty_finiteFieldTower (p a b : ℕ) [Fact p.Prime]
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ∣ b) :
    Nonempty (FiniteFieldTower p a b) :=
  ⟨buildFiniteFieldTower p a b ha hb hab⟩

/--
For `1 ≤ a`, `a ∣ b`, `a < b`, there is a *proper* finite-field subfield tower
`ZMod p ⊆ 𝕂 ⊊ 𝔽` with `|𝕂| = pᵃ < p^b = |𝔽|`. This is the form used by the §9.6 parameter
choice, which takes `a` large to make `|𝕂|` large.
-/
theorem exists_properFiniteFieldTower (p a b : ℕ) [Fact p.Prime]
    (ha : 1 ≤ a) (hab : a ∣ b) (hlt : a < b) :
    ∃ T : FiniteFieldTower p a b, Fintype.card T.K < Fintype.card T.F := by
  obtain ⟨T⟩ :=
    nonempty_finiteFieldTower p a b (Nat.one_le_iff_ne_zero.mp ha)
      (by omega) hab
  exact ⟨T, T.cardK_lt_cardF hlt⟩

/-- Example: a proper tower `ZMod 2 ⊆ GF(4) ⊊ GF(16)` (`p = 2`, `a = 2`, `b = 4`). -/
example : ∃ T : FiniteFieldTower 2 2 4, Fintype.card T.K < Fintype.card T.F :=
  exists_properFiniteFieldTower 2 2 4 (by norm_num) (by norm_num) (by norm_num)

end
end PCP.MRTwoQuery
