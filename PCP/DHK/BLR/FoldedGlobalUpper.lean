import PCP.DHK.BLR.ParsevalNormalization
import PCP.DHK.BLR.HomogeneousCubicCollapse
import PCP.DHK.BLR.FoldedInverse

/-!
# Folded BLR global upper bound

For a homogeneous folded word `f : F^m → F`, this file proves the Fourier identities of
Appendix C of Moshkovitz–Raz (MR) for the Blum–Luby–Rubinfeld (BLR) test in terms of the real
coefficients `c_L = (|F| · Pr[f = L] - 1) / (|F| - 1)` (`foldedRealCoeff`), one for each linear
functional `L`:

* `∑_L c_L² = 1` (`sum_sq_foldedRealCoeff_eq_one`);
* `Pr[f = L] = (1 + (|F| - 1) c_L) / |F|` (`linearAgreementProb_eq_foldedRealCoeff_formula`);
* `BLR(f) = (1 + (|F| - 1) ∑_L c_L³) / |F|` (`globalBLRAcceptProb_eq_foldedRealCoeff_cubic`).

These form the coefficient system `FoldedBLRGlobalUpperCoefficientSystem` of
`PCP.DHK.BLR.FoldedInverse`, which gives the global upper bound: the BLR acceptance probability
of `f` is at most its agreement with some linear functional.
-/

namespace PCP.DHK

open scoped BigOperators ComplexConjugate

noncomputable section

namespace HadLintest

namespace BLRCharacters

variable {F : Type*} {m : ℕ} [Field F] [Fintype F]

local notation "ψF" => AddChar.FiniteField.primitiveChar_to_Complex F
local notation "cavg" => PCP.complexAvg

local instance : Fintype (HadAmbient F m →ₗ[F] F) :=
  Fintype.ofEquiv (HadAmbient F m) (hadAmbientDualEquiv F m).toEquiv

/-- The real folded BLR coefficient `(|F| · Pr[f = L] - 1) / (|F| - 1)` of `f` at the linear
candidate `L`. -/
def foldedRealCoeff
    (f : HadAmbient F m → F) (L : HadAmbient F m →ₗ[F] F) : ℝ :=
  ((Fintype.card F : ℝ) * linearAgreementProb f L - 1) /
    ((Fintype.card F : ℝ) - 1)

/-- The agreement formula `Pr[f = L] = (1 + (|F| - 1) c_L) / |F|`. -/
theorem linearAgreementProb_eq_foldedRealCoeff_formula
    (f : HadAmbient F m → F) (L : HadAmbient F m →ₗ[F] F) :
    linearAgreementProb f L =
      (1 + ((Fintype.card F : ℝ) - 1) * foldedRealCoeff f L) /
        (Fintype.card F : ℝ) := by
  unfold foldedRealCoeff
  have hq : (Fintype.card F : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := F)
  have hq1 : (Fintype.card F : ℝ) - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < Fintype.card F := by
      exact_mod_cast Fintype.one_lt_card (α := F)
    linarith
  field_simp [hq, hq1]
  ring

/-- The zero term in the global BLR character expansion is one. -/
theorem globalBLRCharacterTerm_zero
    (f : HadAmbient F m → F) :
    cavg (fun xy : HadAmbient F m × HadAmbient F m =>
        ψF (0 * (f xy.1 + f xy.2 - f (xy.1 + xy.2)))) = 1 := by
  unfold PCP.complexAvg
  simp [Fintype.card_ne_zero]

variable [DecidableEq F]

/--
The global BLR cubic identity for homogeneous folded words, in `ℂ`:
`BLR(f) = (1 + (|F| - 1) ∑_L c_L³) / |F|`.
-/
theorem globalBLRAcceptProb_complex_eq_foldedRealCoeff_cubic
    {f : HadAmbient F m → F} (hf : HomogeneousWord f) :
    (globalBLRAcceptProb f : ℂ) =
      (1 + ((Fintype.card F : ℂ) - 1) *
        ∑ L : HadAmbient F m →ₗ[F] F, ((foldedRealCoeff f L : ℂ) ^ (3 : ℕ))) /
          (Fintype.card F : ℂ) := by
  rw [globalBLRAcceptProb_complex_eq_character_average (F := F) (m := m) f]
  have hsum :
      (∑ a : F,
          cavg (fun xy : HadAmbient F m × HadAmbient F m =>
            ψF (a * (f xy.1 + f xy.2 - f (xy.1 + xy.2))))) =
        1 + ((Fintype.card F : ℂ) - 1) *
          ∑ L : HadAmbient F m →ₗ[F] F, ((foldedRealCoeff f L : ℂ) ^ (3 : ℕ)) := by
    rw [← Finset.add_sum_erase (s := (Finset.univ : Finset F)) (a := 0)
      (f := fun a : F => cavg (fun xy : HadAmbient F m × HadAmbient F m =>
          ψF (a * (f xy.1 + f xy.2 - f (xy.1 + xy.2))))) (Finset.mem_univ 0)]
    rw [globalBLRCharacterTerm_zero (F := F) (m := m) f]
    have hnonzero :
        (∑ a ∈ (Finset.univ : Finset F).erase 0,
          cavg (fun xy : HadAmbient F m × HadAmbient F m =>
            ψF (a * (f xy.1 + f xy.2 - f (xy.1 + xy.2))))) =
        ((Fintype.card F : ℂ) - 1) *
          ∑ L : HadAmbient F m →ₗ[F] F, ((foldedRealCoeff f L : ℂ) ^ (3 : ℕ)) := by
      calc
        (∑ a ∈ (Finset.univ : Finset F).erase 0,
          cavg (fun xy : HadAmbient F m × HadAmbient F m =>
            ψF (a * (f xy.1 + f xy.2 - f (xy.1 + xy.2)))))
          = ∑ a ∈ (Finset.univ : Finset F).erase 0,
              ∑ L : HadAmbient F m →ₗ[F] F, ((foldedRealCoeff f L : ℂ) ^ (3 : ℕ)) := by
            apply Finset.sum_congr rfl
            intro a ha
            simpa [foldedRealCoeff] using
              globalBLRCharacterTerm_nonzero_eq_realAgreementCoeff_cubic
                (F := F) (m := m) hf (Finset.mem_erase.mp ha).1
        _ = ((Fintype.card F : ℂ) - 1) *
              ∑ L : HadAmbient F m →ₗ[F] F, ((foldedRealCoeff f L : ℂ) ^ (3 : ℕ)) := by
            have hcard : ((Fintype.card F - 1 : ℕ) : ℂ) = (Fintype.card F : ℂ) - 1 := by
              norm_num [Nat.cast_sub (Fintype.one_lt_card (α := F)).le]
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : F))]
            simp [nsmul_eq_mul, hcard]
    rw [hnonzero]
  rw [hsum]

/-- The global BLR cubic identity `BLR(f) = (1 + (|F| - 1) ∑_L c_L³) / |F|` for homogeneous
folded words. -/
theorem globalBLRAcceptProb_eq_foldedRealCoeff_cubic
    {f : HadAmbient F m → F} (hf : HomogeneousWord f) :
    globalBLRAcceptProb f =
      (1 + ((Fintype.card F : ℝ) - 1) *
        ∑ L : HadAmbient F m →ₗ[F] F, foldedRealCoeff f L ^ (3 : ℕ)) /
          (Fintype.card F : ℝ) := by
  apply Complex.ofReal_injective
  rw [globalBLRAcceptProb_complex_eq_foldedRealCoeff_cubic (F := F) (m := m) hf]
  norm_num [Complex.ofReal_sum]

/-- Parseval normalization `∑_L c_L² = 1` of the folded real coefficients. -/
theorem sum_sq_foldedRealCoeff_eq_one
    {f : HadAmbient F m → F} (hf : HomogeneousWord f) :
    (∑ L : HadAmbient F m →ₗ[F] F,
        foldedRealCoeff f L ^ (2 : ℕ)) = 1 := by
  simpa [foldedRealCoeff] using
    sum_sq_realAgreementCoeff_eq_one (F := F) (m := m) hf

/--
The coefficient system `FoldedBLRGlobalUpperCoefficientSystem` of a homogeneous folded word,
with coefficients `foldedRealCoeff f`.
-/
def foldedBLRGlobalUpperCoefficientSystem
    {f : HadAmbient F m → F} (hf : HomogeneousWord f) :
    FoldedBLRGlobalUpperCoefficientSystem (F := F) (m := m) f where
  coeff := foldedRealCoeff f
  square_sum := sum_sq_foldedRealCoeff_eq_one (F := F) (m := m) hf
  blr_identity := globalBLRAcceptProb_eq_foldedRealCoeff_cubic (F := F) (m := m) hf
  linear_identity := linearAgreementProb_eq_foldedRealCoeff_formula (F := F) (m := m) f

/-- The folded BLR global upper bound: for a homogeneous word, global BLR acceptance is
at most the agreement with some linear functional. -/
theorem exists_linear_globalBLRAcceptProb_le_linearAgreementProb_of_homogeneous
    {f : HadAmbient F m → F} (hf : HomogeneousWord f) :
    ∃ L : HadAmbient F m →ₗ[F] F,
      globalBLRAcceptProb f ≤ linearAgreementProb f L :=
  (foldedBLRGlobalUpperCoefficientSystem (F := F) (m := m) hf).global_upper

end BLRCharacters

end HadLintest

end

end PCP.DHK
