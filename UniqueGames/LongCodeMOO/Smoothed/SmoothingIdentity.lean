import UniqueGames.LongCodeMOO.Smoothed.CrossFourier

/-!
# The smoothing identity for a noisy correlation

This file proves the Fourier identity

`⟨f, T_rho g⟩ = ⟨T_lam f, T_rhoPrime T_lam g⟩`  whenever `rho = rhoPrime * lam^2`

for real long-code functions `f`, `g`, first for the complex inner product and then in real form.
It moves part of the noise onto both functions before the low-degree truncation step.
-/

namespace UniqueGames
section

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

/-- Complex inner product agrees with the real long-code inner product on real inputs. -/
theorem longCodeComplexInner_complexify_eq_inner
    {q R : ℕ} [NeZero q]
    (f g : LongCodeRealFunc q R) :
    longCodeComplexInner (q := q) (R := R)
        (longCodeComplexify f) (longCodeComplexify g)
      =
    (longCodeInner (q := q) (R := R) f g : ℂ) := by
  unfold longCodeComplexInner longCodeInner Probability.avg longCodeComplexify
  simp [div_eq_mul_inv, mul_comm]

/-- The smoothing identity in complex Fourier form, for the complexified functions. -/
theorem longCodeInner_complex_smoothing_identity
    {q R : ℕ} [NeZero q] {rho rhoPrime lam : ℝ}
    (hrho : rho = rhoPrime * lam ^ 2)
    (f g : LongCodeRealFunc q R) :
    ((longCodeInner (q := q) (R := R) f
        (longCodeNoise (q := q) (R := R) rho g) : ℂ))
      =
    longCodeComplexInner (q := q) (R := R)
      (longCodeNoiseC (q := q) (R := R) lam (longCodeComplexify f))
      (longCodeNoiseC (q := q) (R := R) rhoPrime
        (longCodeNoiseC (q := q) (R := R) lam (longCodeComplexify g))) := by
  rw [longCodeInner_eq_fourierCrossWeightedSumC]
  rw [longCodeComplexInner_eq_fourierCoeffSum]
  rw [hrho]
  refine Finset.sum_congr rfl ?_
  intro α _hα
  rw [longCodeNoiseC_fourierCoeff_eq]
  rw [longCodeNoiseC_fourierCoeff_eq]
  rw [longCodeNoiseC_fourierCoeff_eq]
  unfold longCodeFourierCoeffReal
  exact (complex_smoothing_cross_weight rhoPrime lam
    (longCodeDegree (q := q) α)
    (longCodeFourierCoeff (q := q) (R := R) (longCodeComplexify f) α)
    (longCodeFourierCoeff (q := q) (R := R) (longCodeComplexify g) α)).symm

/-- Real-valued form of the exact smoothing identity. -/
theorem longCodeInner_eq_re_complexInner_smoothing_identity
    {q R : ℕ} [NeZero q] {rho rhoPrime lam : ℝ}
    (hrho : rho = rhoPrime * lam ^ 2)
    (f g : LongCodeRealFunc q R) :
    longCodeInner (q := q) (R := R) f
        (longCodeNoise (q := q) (R := R) rho g)
      =
    (longCodeComplexInner (q := q) (R := R)
      (longCodeNoiseC (q := q) (R := R) lam (longCodeComplexify f))
      (longCodeNoiseC (q := q) (R := R) rhoPrime
        (longCodeNoiseC (q := q) (R := R) lam (longCodeComplexify g)))).re := by
  have hcomplex :=
    longCodeInner_complex_smoothing_identity
      (q := q) (R := R) hrho f g
  simpa using congrArg Complex.re hcomplex

/--
Exact real smoothing identity:
`<f, T_rho g> = <T_lam f, T_rhoPrime T_lam g>` when
`rho = rhoPrime * lam^2`.
-/
theorem longCodeInner_smoothing_identity
    {q R : ℕ} [NeZero q] {rho rhoPrime lam : ℝ}
    (hrho : rho = rhoPrime * lam ^ 2)
    (f g : LongCodeRealFunc q R) :
    longCodeInner (q := q) (R := R) f
        (longCodeNoise (q := q) (R := R) rho g)
      =
    longCodeInner (q := q) (R := R)
      (longCodeNoise (q := q) (R := R) lam f)
      (longCodeNoise (q := q) (R := R) rhoPrime
        (longCodeNoise (q := q) (R := R) lam g)) := by
  apply Complex.ofReal_injective
  have hcomplex :=
    longCodeInner_complex_smoothing_identity
      (q := q) (R := R) hrho f g
  have hright :
      longCodeComplexInner (q := q) (R := R)
          (longCodeNoiseC (q := q) (R := R) lam (longCodeComplexify f))
          (longCodeNoiseC (q := q) (R := R) rhoPrime
            (longCodeNoiseC (q := q) (R := R) lam (longCodeComplexify g)))
        =
      (longCodeInner (q := q) (R := R)
        (longCodeNoise (q := q) (R := R) lam f)
        (longCodeNoise (q := q) (R := R) rhoPrime
          (longCodeNoise (q := q) (R := R) lam g)) : ℂ) := by
    rw [longCodeNoiseC_complexify_eq (q := q) (R := R) lam f]
    rw [longCodeNoiseC_complexify_eq (q := q) (R := R) lam g]
    rw [longCodeNoiseC_complexify_eq
      (q := q) (R := R) rhoPrime
      (longCodeNoise (q := q) (R := R) lam g)]
    exact longCodeComplexInner_complexify_eq_inner
      (q := q) (R := R)
      (longCodeNoise (q := q) (R := R) lam f)
      (longCodeNoise (q := q) (R := R) rhoPrime
        (longCodeNoise (q := q) (R := R) lam g))
  calc
    ((longCodeInner (q := q) (R := R) f
        (longCodeNoise (q := q) (R := R) rho g) : ℂ))
        =
      longCodeComplexInner (q := q) (R := R)
        (longCodeNoiseC (q := q) (R := R) lam (longCodeComplexify f))
        (longCodeNoiseC (q := q) (R := R) rhoPrime
          (longCodeNoiseC (q := q) (R := R) lam (longCodeComplexify g))) := hcomplex
    _ =
      (longCodeInner (q := q) (R := R)
        (longCodeNoise (q := q) (R := R) lam f)
        (longCodeNoise (q := q) (R := R) rhoPrime
          (longCodeNoise (q := q) (R := R) lam g)) : ℂ) := hright

end

end
end UniqueGames
