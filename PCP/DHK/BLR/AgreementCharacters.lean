import PCP.DHK.BLR.FiniteFieldCharacters
import PCP.LDT.Fourier.IndicatorEnergy

/-!
# Additive-character agreement formula for folded BLR words

Part of the analysis of the folded Blum–Luby–Rubinfeld (BLR) linearity test over a finite field
`F` in Appendix C of Moshkovitz–Raz (MR), used by Dinur–Harsha–Kindler (DHK). This file expands
the indicator of `r = 0` in additive characters of `F` and applies the expansion to the
probability that a word `f : F^m → F` agrees with a linear function `L`. For homogeneous
(folded) words the nonzero characters all contribute the same folded coefficient
(`foldedComplexCoeff_nonzero_character_eq`), so the agreement probability is
`(1 + (|F| - 1) · c_L) / |F|` for a real coefficient `c_L`
(`foldedComplexCoeff_eq_realAgreementCoeff`).
-/

namespace PCP.DHK

open scoped BigOperators ComplexConjugate

noncomputable section

namespace HadLintest

namespace BLRCharacters
open Probability

variable {F : Type*} {m : ℕ} [Field F] [Fintype F]

local notation "ψF" => AddChar.FiniteField.primitiveChar_to_Complex F
local notation "cavg" => PCP.complexAvg

/--
Additive-character expansion of the point mass at zero, `1[r = 0] = |F|^{-1} ∑_a ψ(a r)`
(the identity used in MR Appendix C).
-/
theorem pointIndicator_eq_char_sum [DecidableEq F] (r : F) :
    ((if r = 0 then 1 else 0 : ℝ) : ℂ) =
      (∑ a : F, ψF (a * r)) / (Fintype.card F : ℂ) := by
  classical
  let φ : AddChar F ℂ := (AddChar.FiniteField.primitiveChar_to_Complex F).mulShift r
  have havg :
      cavg (fun a : F => φ a) = if φ = 0 then 1 else 0 :=
    PCP.complexAvg.addChar_eq_ite φ
  have hsum :
      cavg (fun a : F => φ a) =
        (∑ a : F, ψF (a * r)) / (Fintype.card F : ℂ) := by
    unfold PCP.complexAvg
    congr 1
    apply Finset.sum_congr rfl
    intro a _ha
    simp [φ, AddChar.mulShift_apply, mul_comm]
  rw [← hsum, havg]
  by_cases hr : r = 0
  · have hφ : φ = 0 := by
      ext a
      simp [φ, hr]
    simp [hr, hφ]
  · have hφ : φ ≠ 0 := by
      intro htrivial
      exact (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F hr) htrivial
    simp [hr, hφ]

/-- The zero character term in the agreement expansion is `1`. -/
theorem foldedAgreementCharacterTerm_zero
    (f : HadAmbient F m → F) (L : HadAmbient F m →ₗ[F] F) :
    cavg (fun x : HadAmbient F m => ψF (0 * (f x - L x))) = 1 := by
  unfold PCP.complexAvg
  simp [Fintype.card_ne_zero]

/--
Additive-character expansion of the probability that `f` agrees with the linear function `L`,
as the average over `a ∈ F` of the averaged characters `ψ(a (f x - L x))`, before using
homogeneity.
-/
theorem linearAgreementProb_complex_eq_character_average [DecidableEq F]
    (f : HadAmbient F m → F) (L : HadAmbient F m →ₗ[F] F) :
    (linearAgreementProb f L : ℂ) =
      (∑ a : F,
          cavg (fun x : HadAmbient F m => ψF (a * (f x - L x)))) /
        (Fintype.card F : ℂ) := by
  classical
  let q : ℂ := Fintype.card F
  have hq : q ≠ 0 := by
    dsimp [q]
    exact_mod_cast (Fintype.card_ne_zero (α := F))
  have hindicator :
      (linearAgreementProb f L : ℂ) =
        cavg
          (fun x : HadAmbient F m =>
            ((if f x - L x = 0 then 1 else 0 : ℝ) : ℂ)) := by
    calc
      (linearAgreementProb f L : ℂ)
          =
        (Probability.avg
          (fun x : HadAmbient F m => if f x = L x then (1 : ℝ) else 0) : ℂ) := by
          unfold linearAgreementProb eventProb
          apply congrArg (fun r : ℝ => (r : ℂ))
          apply Probability.avg_eq_of_const
          intro x
          by_cases hx : f x = L x <;> simp [hx]
      _ =
        cavg
          (fun x : HadAmbient F m =>
            ((if f x = L x then 1 else 0 : ℝ) : ℂ)) := by
          rw [PCP.complexAvg_ofReal]
      _ =
        cavg
          (fun x : HadAmbient F m =>
            ((if f x - L x = 0 then 1 else 0 : ℝ) : ℂ)) := by
          apply congrArg cavg
          funext x
          by_cases hx : f x = L x <;> simp [hx, sub_eq_zero]
  rw [hindicator]
  calc
    cavg
        (fun x : HadAmbient F m =>
          ((if f x - L x = 0 then 1 else 0 : ℝ) : ℂ))
        =
          cavg
            (fun x : HadAmbient F m =>
              (∑ a : F, ψF (a * (f x - L x))) / q) := by
          apply congrArg cavg
          funext x
          dsimp [q]
          rw [pointIndicator_eq_char_sum (F := F) (r := f x - L x)]
    _ =
        (∑ a : F,
            cavg (fun x : HadAmbient F m => ψF (a * (f x - L x)))) / q := by
          let qinv : ℂ := (Fintype.card F : ℂ)⁻¹
          let Ninv : ℂ := (Fintype.card (HadAmbient F m) : ℂ)⁻¹
          let T : HadAmbient F m → F → ℂ :=
            fun x a => ψF (a * (f x - L x))
          unfold PCP.complexAvg
          change (∑ x : HadAmbient F m, (∑ a : F, T x a) * qinv) * Ninv =
            (∑ a : F, (∑ x : HadAmbient F m, T x a) * Ninv) * qinv
          calc
            (∑ x : HadAmbient F m, (∑ a : F, T x a) * qinv) * Ninv
                = (∑ x : HadAmbient F m, ∑ a : F, T x a * qinv) * Ninv := by
                  congr 1
                  apply Finset.sum_congr rfl
                  intro x _
                  rw [Finset.sum_mul]
            _ = (∑ a : F, ∑ x : HadAmbient F m, T x a * qinv) * Ninv := by
                  rw [Finset.sum_comm]
            _ = (∑ a : F, (∑ x : HadAmbient F m, T x a) * qinv) * Ninv := by
                  congr 1
                  apply Finset.sum_congr rfl
                  intro a _
                  rw [Finset.sum_mul]
            _ = ∑ a : F, ((∑ x : HadAmbient F m, T x a) * qinv) * Ninv := by
                  rw [Finset.sum_mul]
            _ = ∑ a : F, ((∑ x : HadAmbient F m, T x a) * Ninv) * qinv := by
                  apply Finset.sum_congr rfl
                  intro a _
                  ring
            _ = (∑ a : F, (∑ x : HadAmbient F m, T x a) * Ninv) * qinv := by
                  rw [Finset.sum_mul]

/--
For homogeneous folded words, the probability of agreement with `L` is
`(1 + (|F| - 1) · foldedComplexCoeff f L) / |F|`.
-/
theorem linearAgreementProb_complex_eq_foldedComplexCoeff [DecidableEq F]
    {f : HadAmbient F m → F} (hf : HomogeneousWord f)
    (L : HadAmbient F m →ₗ[F] F) :
    (linearAgreementProb f L : ℂ) =
      (1 + ((Fintype.card F : ℂ) - 1) *
          foldedComplexCoeff (F := F) (m := m) f L) /
        (Fintype.card F : ℂ) := by
  classical
  have hsum :
      (∑ a : F,
          cavg (fun x : HadAmbient F m => ψF (a * (f x - L x)))) =
        1 + ((Fintype.card F : ℂ) - 1) *
          foldedComplexCoeff (F := F) (m := m) f L := by
    rw [← Finset.add_sum_erase (s := (Finset.univ : Finset F))
      (a := 0)
      (f := fun a : F =>
        cavg (fun x : HadAmbient F m => ψF (a * (f x - L x))))
      (Finset.mem_univ 0)]
    rw [foldedAgreementCharacterTerm_zero (F := F) (m := m) f L]
    have hnonzero :
        (∑ a ∈ (Finset.univ : Finset F).erase 0,
            cavg (fun x : HadAmbient F m => ψF (a * (f x - L x)))) =
          ((Fintype.card F : ℂ) - 1) *
            foldedComplexCoeff (F := F) (m := m) f L := by
      calc
        (∑ a ∈ (Finset.univ : Finset F).erase 0,
            cavg (fun x : HadAmbient F m => ψF (a * (f x - L x))))
            =
          ∑ a ∈ (Finset.univ : Finset F).erase 0,
            foldedComplexCoeff (F := F) (m := m) f L := by
              apply Finset.sum_congr rfl
              intro a ha
              exact foldedComplexCoeff_nonzero_character_eq
                (F := F) (m := m) hf L (Finset.mem_erase.mp ha).1
        _ =
          ((Fintype.card F : ℂ) - 1) *
            foldedComplexCoeff (F := F) (m := m) f L := by
              have hcard :
                  ((Fintype.card F - 1 : ℕ) : ℂ) = (Fintype.card F : ℂ) - 1 := by
                norm_num [Nat.cast_sub (Fintype.one_lt_card (α := F)).le]
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : F))]
              simp [nsmul_eq_mul, hcard]
    rw [hnonzero]
  rw [linearAgreementProb_complex_eq_character_average (F := F) (m := m) f L]
  rw [hsum]

/--
For homogeneous folded words, the folded complex coefficient is real and equals
`(|F| · Pr[f = L] - 1) / (|F| - 1)`; this inverts the agreement formula of MR Appendix C.
-/
theorem foldedComplexCoeff_eq_realAgreementCoeff [DecidableEq F]
    {f : HadAmbient F m → F} (hf : HomogeneousWord f)
    (L : HadAmbient F m →ₗ[F] F) :
    foldedComplexCoeff (F := F) (m := m) f L =
      (((Fintype.card F : ℝ) * linearAgreementProb f L - 1) /
        ((Fintype.card F : ℝ) - 1) : ℝ) := by
  have hlin := linearAgreementProb_complex_eq_foldedComplexCoeff (F := F) (m := m) hf L
  have hqC : (Fintype.card F : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := F))
  have hqC1 : ((Fintype.card F : ℂ) - 1) ≠ 0 := by
    have hR : ((Fintype.card F : ℝ) - 1) ≠ 0 := by
      have hgt : (1 : ℝ) < Fintype.card F := by
        exact_mod_cast Fintype.one_lt_card (α := F)
      linarith
    exact_mod_cast hR
  have hsolve :
      foldedComplexCoeff (F := F) (m := m) f L =
        ((Fintype.card F : ℂ) * (linearAgreementProb f L : ℂ) - 1) /
          ((Fintype.card F : ℂ) - 1) := by
    field_simp [hqC, hqC1] at hlin ⊢
    linear_combination -hlin
  rw [hsolve]
  norm_num

end BLRCharacters

end HadLintest

end

end PCP.DHK
