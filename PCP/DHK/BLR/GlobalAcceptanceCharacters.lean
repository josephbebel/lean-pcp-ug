import PCP.DHK.BLR.AgreementCharacters
import PCP.DHK.BLR.CubicCharacterIdentity

/-!
# Global BLR acceptance as a finite-field character average

This file proves the Fourier expansion of the Blum–Luby–Rubinfeld (BLR) acceptance probability
used in Appendix C of Moshkovitz–Raz (MR): the indicator of `f x + f y = f (x + y)` is expanded
in additive characters of `F`, and each nonzero character term is written as a cubic sum of the
Fourier coefficients of the phase `x ↦ ψ(a f x)`
(`globalBLRCharacterTerm_eq_fourierCoeff_cubic`), using the abstract identity of
`PCP.DHK.BLR.CubicCharacterIdentity`.
-/

namespace PCP.DHK

open scoped BigOperators ComplexConjugate
open AddChar

noncomputable section

namespace HadLintest

namespace BLRCharacters
open Probability

variable {F : Type*} [Fintype F]

local notation "cavg" => PCP.complexAvg

/--
A field-character average can be moved outside a uniform complex average (finite Fubini). This is
used in both the agreement and the BLR acceptance character expansions.
-/
theorem complexAvg_field_sum_div {Ω : Type*} [Fintype Ω]
    (H : Ω → F → ℂ) :
    cavg (fun ω : Ω => (∑ a : F, H ω a) / (Fintype.card F : ℂ)) =
      (∑ a : F, cavg (fun ω : Ω => H ω a)) / (Fintype.card F : ℂ) := by
  let qinv : ℂ := (Fintype.card F : ℂ)⁻¹
  let Ninv : ℂ := (Fintype.card Ω : ℂ)⁻¹
  unfold PCP.complexAvg
  change (∑ ω : Ω, (∑ a : F, H ω a) * qinv) * Ninv =
    (∑ a : F, (∑ ω : Ω, H ω a) * Ninv) * qinv
  calc
    (∑ ω : Ω, (∑ a : F, H ω a) * qinv) * Ninv
        = (∑ ω : Ω, ∑ a : F, H ω a * qinv) * Ninv := by
          congr 1
          apply Finset.sum_congr rfl
          intro ω _
          rw [Finset.sum_mul]
    _ = (∑ a : F, ∑ ω : Ω, H ω a * qinv) * Ninv := by
          rw [Finset.sum_comm]
    _ = (∑ a : F, (∑ ω : Ω, H ω a) * qinv) * Ninv := by
          congr 1
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_mul]
    _ = ∑ a : F, ((∑ ω : Ω, H ω a) * qinv) * Ninv := by
          rw [Finset.sum_mul]
    _ = ∑ a : F, ((∑ ω : Ω, H ω a) * Ninv) * qinv := by
          apply Finset.sum_congr rfl
          intro a _
          ring
    _ = (∑ a : F, (∑ ω : Ω, H ω a) * Ninv) * qinv := by
          rw [Finset.sum_mul]

variable {m : ℕ} [Field F]

local notation "ψF" => AddChar.FiniteField.primitiveChar_to_Complex F

/--
Additive-character expansion of the global BLR acceptance probability:
`1[f x + f y = f (x+y)]` is expanded as the field-character average of the
additive defect.
-/
theorem globalBLRAcceptProb_complex_eq_character_average
    [DecidableEq F]
    (f : HadAmbient F m → F) :
    (globalBLRAcceptProb f : ℂ) =
      (∑ a : F,
          cavg (fun xy : HadAmbient F m × HadAmbient F m =>
            ψF (a * (f xy.1 + f xy.2 - f (xy.1 + xy.2))))) /
        (Fintype.card F : ℂ) := by
  have hindicator :
      (globalBLRAcceptProb f : ℂ) =
        cavg
          (fun xy : HadAmbient F m × HadAmbient F m =>
            ((if f xy.1 + f xy.2 - f (xy.1 + xy.2) = 0 then 1 else 0 : ℝ) : ℂ)) := by
    calc
      (globalBLRAcceptProb f : ℂ)
          =
        (Probability.avg
          (fun xy : HadAmbient F m × HadAmbient F m =>
            if f xy.1 + f xy.2 = f (xy.1 + xy.2) then (1 : ℝ) else 0) : ℂ) := by
          unfold globalBLRAcceptProb eventProb
          apply congrArg (fun r : ℝ => (r : ℂ))
          apply Probability.avg_eq_of_const
          intro xy
          by_cases hxy : f xy.1 + f xy.2 = f (xy.1 + xy.2) <;> simp [hxy]
      _ =
        cavg
          (fun xy : HadAmbient F m × HadAmbient F m =>
            ((if f xy.1 + f xy.2 = f (xy.1 + xy.2) then 1 else 0 : ℝ) : ℂ)) := by
          rw [PCP.complexAvg_ofReal]
      _ =
        cavg
          (fun xy : HadAmbient F m × HadAmbient F m =>
            ((if f xy.1 + f xy.2 - f (xy.1 + xy.2) = 0 then 1 else 0 : ℝ) : ℂ)) := by
          apply congrArg cavg
          funext xy
          by_cases hxy : f xy.1 + f xy.2 = f (xy.1 + xy.2) <;>
            simp [hxy, sub_eq_zero]
  rw [hindicator]
  calc
    cavg
        (fun xy : HadAmbient F m × HadAmbient F m =>
          ((if f xy.1 + f xy.2 - f (xy.1 + xy.2) = 0 then 1 else 0 : ℝ) : ℂ))
        =
      cavg
        (fun xy : HadAmbient F m × HadAmbient F m =>
          (∑ a : F, ψF (a * (f xy.1 + f xy.2 - f (xy.1 + xy.2)))) /
            (Fintype.card F : ℂ)) := by
        apply congrArg cavg
        funext xy
        rw [pointIndicator_eq_char_sum
          (F := F) (r := f xy.1 + f xy.2 - f (xy.1 + xy.2))]
    _ =
      (∑ a : F,
          cavg (fun xy : HadAmbient F m × HadAmbient F m =>
            ψF (a * (f xy.1 + f xy.2 - f (xy.1 + xy.2))))) /
        (Fintype.card F : ℂ) :=
        complexAvg_field_sum_div
          (F := F)
          (Ω := HadAmbient F m × HadAmbient F m)
          (fun xy a => ψF (a * (f xy.1 + f xy.2 - f (xy.1 + xy.2))))

/-- The phase `x ↦ ψ(a f x)` of `f` for the character multiplier `a`. -/
def blrPhase (f : HadAmbient F m → F) (a : F) :
    HadAmbient F m → ℂ :=
  fun x => ψF (a * f x)

/-- The BLR defect character `ψ(a (f x + f y - f (x + y)))` is the product of the phase at `x`,
the phase at `y`, and the conjugate phase at `x + y`. -/
theorem blrDefectCharacter_eq_phase_cubic
    (f : HadAmbient F m → F) (a : F)
    (xy : HadAmbient F m × HadAmbient F m) :
    ψF (a * (f xy.1 + f xy.2 - f (xy.1 + xy.2))) =
      blrPhase (F := F) (m := m) f a xy.1 *
        blrPhase (F := F) (m := m) f a xy.2 *
          conj (blrPhase (F := F) (m := m) f a (xy.1 + xy.2)) := by
  have harg :
      a * (f xy.1 + f xy.2 - f (xy.1 + xy.2)) =
        a * f xy.1 + a * f xy.2 - a * f (xy.1 + xy.2) := by
    ring
  unfold blrPhase
  rw [harg]
  rw [AddChar.map_sub_eq_div, AddChar.map_add_eq_mul]
  rw [show conj (ψF (a * f (xy.1 + xy.2))) =
      (ψF (a * f (xy.1 + xy.2)))⁻¹ by
        rw [(AddChar.inv_apply_eq_conj (ψ := ψF) (a * f (xy.1 + xy.2))).symm]]
  field_simp

/--
The nonzero character term in the BLR expansion is the cubic diagonal sum of
the additive-character Fourier coefficients of the phase `x ↦ ψ(a f x)`.
-/
theorem globalBLRCharacterTerm_eq_fourierCoeff_cubic
    (f : HadAmbient F m → F) (a : F) :
    cavg (fun xy : HadAmbient F m × HadAmbient F m =>
        ψF (a * (f xy.1 + f xy.2 - f (xy.1 + xy.2)))) =
      ∑ χ : AddChar (HadAmbient F m) ℂ,
        PCP.addCharFourierCoeff
            (blrPhase (F := F) (m := m) f a) χ *
          PCP.addCharFourierCoeff
            (blrPhase (F := F) (m := m) f a) χ *
            conj (PCP.addCharFourierCoeff
              (blrPhase (F := F) (m := m) f a) χ) := by
  rw [← DHK.ReedMuller.LDT.complexAvg_mul_mul_conj_add_eq_sum_fourierCoeff_cubic
    (G := HadAmbient F m) (g := blrPhase (F := F) (m := m) f a)]
  apply congrArg cavg
  funext xy
  exact blrDefectCharacter_eq_phase_cubic (F := F) (m := m) f a xy

end BLRCharacters

end HadLintest

end

end PCP.DHK
