import UniqueGames.ConstantRegime.Coordinates.Direct.TailCoeffCubicReduction
import UniqueGames.ConstantRegime.RealChain.Basis.TensorizedWolff

/-!
# UniqueGames.ConstantRegime.Coordinates.Direct.AveragedCoeffCubicWolff

Useful fixed-`γ` alignment facts for the recursive Wolff cubic route.

The direct all-`γ` coefficient theorem does not follow formally from the recursive Wolff scaled
tail-basis theorem: the noisy factor sits on the wrong side of the coefficient family in general.
The one case where the two surfaces align exactly is the fixed parameter

`γ = 1 - mooPaperWolffEta q`.

At that value, every nonzero active tail coefficient carries exactly one external
`mooPaperWolffEta q` factor and the remaining degree weight is the same
`(mooPaperWolffEta q) ^ longCodeDegree` that appears in the recursive noisy cube theorem.

These exact algebraic identities are used by
`UniqueGames.ConstantRegime.Coordinates.Direct.AveragedCoeffWolffReduction`
to derive the averaged coefficient-cube bound at this fixed `γ`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- The fixed smoothing parameter whose nonzero tail coefficients match the Wolff noisy factor. -/
def mooPaperWolffGamma (q : ℕ) : ℝ :=
  1 - mooPaperWolffEta q

lemma one_sub_mooPaperWolffGamma (q : ℕ) :
    1 - mooPaperWolffGamma q = mooPaperWolffEta q := by
  unfold mooPaperWolffGamma
  ring

lemma mooPaperWolffGamma_pos (q : ℕ) [NeZero q] :
    0 < mooPaperWolffGamma q := by
  have heta_lt_one : mooPaperWolffEta q < 1 := by
    have hsqrt2_gt_one : 1 < Real.sqrt 2 := by
      have hsqrt2_nonneg : 0 ≤ Real.sqrt 2 := by positivity
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by positivity)]
    have hsqrt2_pos : 0 < Real.sqrt 2 := by positivity
    have hinv_lt_one : (1 / Real.sqrt 2 : ℝ) < 1 := by
      have hrecip := one_div_lt_one_div_of_lt (show (0 : ℝ) < 1 by norm_num) hsqrt2_gt_one
      simpa using hrecip
    exact lt_of_le_of_lt (mooPaperWolffEta_le_inv_sqrt_two q) hinv_lt_one
  unfold mooPaperWolffGamma
  linarith

lemma mooPaperWolffGamma_lt_one (q : ℕ) [NeZero q] :
    mooPaperWolffGamma q < 1 := by
  have heta_pos : 0 < mooPaperWolffEta q := mooPaperWolffEta_pos q
  unfold mooPaperWolffGamma
  linarith

theorem longCodePaperCoordinateTailCoeffC_eq_wolffEta_mul_scaledFourier
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1))
    (b : LongCodeValue q)
    (hb : b ≠ 0)
    (β : LongCodePoint q R) :
    longCodePaperCoordinateTailCoeffC
        (q := q) (R := R) (mooPaperWolffGamma q) k h b β
      =
    (((mooPaperWolffEta q : ℝ) : ℂ) *
      ((((mooPaperWolffEta q ^ longCodeDegree (q := q) β : ℝ) : ℂ) *
        longCodeFourierCoeffReal (q := q) (R := R + 1) h
          (longCodePointInsertAt (q := q) k b β)))) := by
  have hgamma : 1 - mooPaperWolffGamma q = mooPaperWolffEta q :=
    one_sub_mooPaperWolffGamma q
  calc
    longCodePaperCoordinateTailCoeffC
        (q := q) (R := R) (mooPaperWolffGamma q) k h b β
      =
    ((((if b = 0 then 1 else 1 - mooPaperWolffGamma q : ℝ) : ℂ) *
          ((1 - mooPaperWolffGamma q : ℂ) ^ longCodeDegree (q := q) β)) *
        longCodeFourierCoeffReal (q := q) (R := R + 1) h
          (longCodePointInsertAt (q := q) k b β)) := by
            rfl
    _ =
    ((((mooPaperWolffEta q : ℝ) : ℂ) *
          ((1 - mooPaperWolffGamma q : ℂ) ^ longCodeDegree (q := q) β)) *
        longCodeFourierCoeffReal (q := q) (R := R + 1) h
          (longCodePointInsertAt (q := q) k b β)) := by
            simp [hb, hgamma]
    _ =
    ((((mooPaperWolffEta q : ℝ) : ℂ) *
          (((mooPaperWolffEta q ^ longCodeDegree (q := q) β : ℝ) : ℂ))) *
        longCodeFourierCoeffReal (q := q) (R := R + 1) h
          (longCodePointInsertAt (q := q) k b β)) := by
            have hpow :
                ((1 - mooPaperWolffGamma q : ℂ) ^ longCodeDegree (q := q) β)
                  =
                (((mooPaperWolffEta q ^ longCodeDegree (q := q) β : ℝ) : ℂ)) := by
              simpa [Complex.ofReal_pow] using
                congrArg
                  (fun t : ℝ =>
                    (((t ^ longCodeDegree (q := q) β : ℝ) : ℂ)))
                  hgamma
            rw [hpow]
    _ =
    (((mooPaperWolffEta q : ℝ) : ℂ) *
      ((((mooPaperWolffEta q ^ longCodeDegree (q := q) β : ℝ) : ℂ) *
        longCodeFourierCoeffReal (q := q) (R := R + 1) h
          (longCodePointInsertAt (q := q) k b β)))) := by
            ring

theorem longCodePaperCoordinateGaussianLabelCoeffC_eq_wolffEta_mul_scaledFourierTailBasisSum
    {q R : ℕ} [NeZero q]
    (d : ℕ)
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1))
    (a : LongCodePaperGaussianLabel q)
    (x : LongCodePoint q (R + 1))
    (z : Fin (longCodePaperGaussianDim q (R + 1)) → ℝ) :
    longCodePaperCoordinateGaussianLabelCoeffC
        (q := q) (R := R + 1) (mooPaperWolffGamma q) d k h a x z
      =
    (((mooPaperWolffEta q : ℝ) : ℂ) *
      longCodePaperCoordinateTailBasisSumC
        (q := q) (R := R) d k
        (fun β =>
          (((mooPaperWolffEta q ^ longCodeDegree (q := q) β : ℝ) : ℂ) *
            longCodeFourierCoeffReal (q := q) (R := R + 1) h
              (longCodePointInsertAt (q := q) k a.1 β)))
        x z) := by
  rw [longCodePaperCoordinateGaussianLabelCoeffC_eq_sum_tailCoeff_mul_tailBasis
    (q := q) (R := R) (mooPaperWolffGamma q) d k h a x z]
  unfold longCodePaperCoordinateTailBasisSumC
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro β hβ
  by_cases hdeg : longCodeDegree (q := q) β < d
  · simp [hdeg,
      longCodePaperCoordinateTailCoeffC_eq_wolffEta_mul_scaledFourier
        (q := q) (R := R) k h a.1 a.2 β,
      mul_left_comm, mul_comm]
  · simp [hdeg]

end

end UniqueGames.ConstantRegime
