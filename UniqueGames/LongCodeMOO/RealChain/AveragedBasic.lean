import UniqueGames.LongCodeMOO.RealChain.AveragedCore
import UniqueGames.LongCodeMOO.RealChain.Gaussian.CubicIntegrable

/-!
# Averaged one-step comparison for the real-basis replacement chain

This file averages the one-step Taylor comparison `abs_longCodePaperRealChainCommonApprox_le` of
the real-basis replacement chain over the discrete point `x` and the Gaussian vector `y`: the
averaged difference between the discrete and the Gaussian step evaluations at coordinate `i` is
at most `M/6` times the sum of the averaged discrete and Gaussian cubic majorants.

The statement concerns the chain itself; it does not identify the chain's endpoint with the
canonical Gaussian polynomial.
-/

namespace UniqueGames
section

open MeasureTheory ProbabilityTheory

noncomputable section

/-- Averaged one-step comparison: if `Ψ` is `C³` with `|Ψ'''| ≤ M`, the absolute value of the
average over `x` of the Gaussian mean of the difference between the discrete and the Gaussian
step evaluations at coordinate `i` is at most `M/6` times the sum of the averaged discrete and
Gaussian cubic majorants. -/
theorem abs_avg_longCodePaperRealChainCommonApprox_le
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) (M : ℝ)
    (hΨ : MooUniformThirdDerivBound Ψ M) :
    |Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            longCodePaperRealChainDiscreteEval
              (q := q) (R := R) γ d i h Ψ x y -
            longCodePaperRealChainGaussianEval
              (q := q) (R := R) γ d i h Ψ x y))|
      ≤
    M * ((1 : ℝ) / 6) * (
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y => longCodePaperRealChainDiscreteCubicMajorant
            (q := q) (R := R) γ d i h x y)) +
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y => longCodePaperRealChainGaussianCubicMajorant
            (q := q) (R := R) γ d i h x y))) := by
  let A := fun x : LongCodePoint q R =>
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun y => longCodePaperRealChainDiscreteCubicMajorant
        (q := q) (R := R) γ d i h x y)
  let B := fun x : LongCodePoint q R =>
    Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
      (fun y => longCodePaperRealChainGaussianCubicMajorant
        (q := q) (R := R) γ d i h x y)
  let c : ℝ := M * ((1 : ℝ) / 6)
  have havg_majorant :
      Probability.avg (fun x : LongCodePoint q R => c * (A x + B x))
        =
      c * (Probability.avg A + Probability.avg B) := by
    unfold Probability.avg
    calc
      (∑ x : LongCodePoint q R, c * (A x + B x)) / (Fintype.card (LongCodePoint q R) : ℝ)
          =
        (c * ∑ x : LongCodePoint q R, (A x + B x)) / (Fintype.card (LongCodePoint q R) : ℝ) := by
            rw [Finset.mul_sum]
      _ =
        (c * ((∑ x : LongCodePoint q R, A x) + ∑ x : LongCodePoint q R, B x)) /
          (Fintype.card (LongCodePoint q R) : ℝ) := by
            rw [Finset.sum_add_distrib]
      _ =
        c * ((∑ x : LongCodePoint q R, A x) / (Fintype.card (LongCodePoint q R) : ℝ) +
          (∑ x : LongCodePoint q R, B x) / (Fintype.card (LongCodePoint q R) : ℝ)) := by
            ring
      _ = c * (Probability.avg A + Probability.avg B) := by
            rfl
  refine le_trans (Probability.abs_avg_le_avg_abs _) ?_
  refine le_trans
    (Probability.avg_le_avg
      (α := LongCodePoint q R)
      (f := fun x =>
        |Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              longCodePaperRealChainDiscreteEval
                (q := q) (R := R) γ d i h Ψ x y -
              longCodePaperRealChainGaussianEval
                (q := q) (R := R) γ d i h Ψ x y)|)
      (g := fun x => c * (A x + B x))
      (fun x => by
      let G := fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        M * ((1 : ℝ) / 6) *
          (longCodePaperRealChainDiscreteCubicMajorant
            (q := q) (R := R) γ d i h x y +
          longCodePaperRealChainGaussianCubicMajorant
            (q := q) (R := R) γ d i h x y)
      have hG_int :
          Integrable G (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
        dsimp [G]
        exact ((integrable_longCodePaperRealChainDiscreteCubicMajorant
          (q := q) (R := R) γ d i h x).add
            (integrable_longCodePaperRealChainGaussianCubicMajorant
              (q := q) (R := R) γ d i h x)).const_mul
              (M * ((1 : ℝ) / 6))
      have hx :
          |Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
              (fun y =>
                longCodePaperRealChainDiscreteEval
                  (q := q) (R := R) γ d i h Ψ x y -
                longCodePaperRealChainGaussianEval
                  (q := q) (R := R) γ d i h Ψ x y)|
            ≤
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R) G := by
        refine abs_gaussianMean_le_gaussianMean_of_abs_le hG_int ?_
        intro y
        dsimp [G]
        exact abs_longCodePaperRealChainCommonApprox_le
          (q := q) (R := R) γ d i h Ψ M hΨ x y
      calc
        |Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              longCodePaperRealChainDiscreteEval
                (q := q) (R := R) γ d i h Ψ x y -
              longCodePaperRealChainGaussianEval
                (q := q) (R := R) γ d i h Ψ x y)|
          ≤
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R) G := hx
        _ =
          M * ((1 : ℝ) / 6) *
            (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
              (fun y => longCodePaperRealChainDiscreteCubicMajorant
                (q := q) (R := R) γ d i h x y) +
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
              (fun y => longCodePaperRealChainGaussianCubicMajorant
                (q := q) (R := R) γ d i h x y)) := by
              have hdisc_int :=
                integrable_longCodePaperRealChainDiscreteCubicMajorant
                  (q := q) (R := R) γ d i h x
              have hgauss_int :=
                integrable_longCodePaperRealChainGaussianCubicMajorant
                  (q := q) (R := R) γ d i h x
              let F := fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
                longCodePaperRealChainDiscreteCubicMajorant
                  (q := q) (R := R) γ d i h x y
              let H := fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
                longCodePaperRealChainGaussianCubicMajorant
                  (q := q) (R := R) γ d i h x y
              let c : ℝ := M * ((1 : ℝ) / 6)
              have hG_eq : G = fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
                  (F y + H y) * c := by
                funext y
                dsimp [G, F, H, c]
                ring
              have hsum_mean :
                  Gaussian.gaussianMean (longCodePaperRealGaussianDim q R) (fun y => F y + H y)
                    =
                  Gaussian.gaussianMean (longCodePaperRealGaussianDim q R) F
                    +
                  Gaussian.gaussianMean (longCodePaperRealGaussianDim q R) H := by
                let μ := Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)
                change (∫ y, F y + H y ∂ μ) = (∫ y, F y ∂ μ) + ∫ y, H y ∂ μ
                exact MeasureTheory.integral_add hdisc_int hgauss_int
              have hmul_mean :
                  Gaussian.gaussianMean (longCodePaperRealGaussianDim q R) (fun y => (F y + H y) * c)
                    =
                  Gaussian.gaussianMean (longCodePaperRealGaussianDim q R) (fun y => F y + H y) * c := by
                let μ := Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)
                change (∫ y, (F y + H y) * c ∂ μ) = (∫ y, F y + H y ∂ μ) * c
                exact MeasureTheory.integral_mul_const
                  (μ := μ) (r := c) (f := fun y => F y + H y)
              rw [hG_eq]
              rw [hmul_mean, hsum_mean]
              ring)) ?_
  exact le_of_eq (by simpa [A, B, c] using havg_majorant)

end

end
end UniqueGames
