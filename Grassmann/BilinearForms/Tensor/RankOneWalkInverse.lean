import Grassmann.BilinearForms.Tensor.RankOneWalk
import Grassmann.BilinearForms.Tensor.RestrictedRulingEndpoint

/-!
# Balanced inverse theorem for the rank-one tensor walk

This file proves Fourier inversion and Parseval on `F₂^{p×r×q}`, diagonalizes the rank-one tensor
walk on the Fourier expansion, and derives an inverse theorem: a balanced sign function whose
rank-one tensor-walk correlation is within `η` of `3/4` is close to a sign function that is
measurable in a Segre frame (`robustScalarTensorFKN_of_rankOneTensorWalk`). The proof combines the
spectrum of `Grassmann.BilinearForms.Tensor.RankOneWalk` (pure frequencies have eigenvalue `3/4`,
other nonzero frequencies at most `5/8`), which bounds the non-pure Fourier tail by `8η`, with the
scalar tensor Friedgut–Kalai–Naor (FKN) theorem `robustScalarTensorFKN`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

open scoped BigOperators

/-- Fourier inversion on the binary tensor space. -/
theorem tensorFourier_inversion {p r q : ℕ} (f : TensorSpace p r q → ℝ)
    (T : TensorSpace p r q) :
    f T = ∑ A : TensorSpace p r q,
      tensorFourierCoeff f A * tensorCharacter A T := by
  let e := tensorFlattenUV p r q
  calc
    f T = (fun M => f (e.symm M)) (e T) := by simp [e]
    _ = ∑ B : MatrixSpace (p * r) q,
        matrixFourierCoeff (fun M => f (e.symm M)) B *
          matrixCharacter B (e T) :=
      matrixFourier_inversion (fun M => f (e.symm M)) (e T)
    _ = ∑ A : TensorSpace p r q,
        tensorFourierCoeff f A * tensorCharacter A T := by
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl
      intro A _
      simp [e, tensorFourierCoeff, tensorCharacter]

/-- Parseval's identity on the binary tensor space. -/
theorem tensorFourier_parseval {p r q : ℕ} (f : TensorSpace p r q → ℝ) :
    Probability.avg (fun T => f T ^ 2) =
      ∑ A : TensorSpace p r q, (tensorFourierCoeff f A) ^ 2 := by
  let e := tensorFlattenUV p r q
  calc
    Probability.avg (fun T => f T ^ 2) =
        Probability.avg (fun M : MatrixSpace (p * r) q => f (e.symm M) ^ 2) := by
      simpa [e] using Probability.avg_equiv e (fun M => f (e.symm M) ^ 2)
    _ = ∑ B : MatrixSpace (p * r) q,
        (matrixFourierCoeff (fun M => f (e.symm M)) B) ^ 2 :=
      matrixFourier_parseval (fun M => f (e.symm M))
    _ = ∑ A : TensorSpace p r q, (tensorFourierCoeff f A) ^ 2 := by
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl
      intro A _
      simp [e, tensorFourierCoeff]

/-- The zero tensor Fourier coefficient is the mean. -/
theorem tensorFourierCoeff_zero {p r q : ℕ} (f : TensorSpace p r q → ℝ) :
    tensorFourierCoeff f 0 = Probability.avg f := by
  let e := tensorFlattenUV p r q
  change matrixFourierCoeff (fun M => f (e.symm M)) 0 = Probability.avg f
  rw [matrixFourierCoeff_zero]
  simpa [e] using (Probability.avg_equiv e (fun M => f (e.symm M))).symm

/-- The rank-one tensor walk acts diagonally on the tensor Fourier expansion. -/
theorem rankOneTensorWalk_fourierExpansion {p r q : ℕ}
    (f : TensorSpace p r q → ℝ) (T : TensorSpace p r q) :
    rankOneTensorWalk f T =
      ∑ A : TensorSpace p r q,
        rankOneTensorWalkBias A * tensorFourierCoeff f A * tensorCharacter A T := by
  unfold rankOneTensorWalk
  calc
    Probability.avg (fun c : Fin q → F2 =>
        Probability.avg (fun b : Fin r → F2 =>
          Probability.avg (fun a : Fin p → F2 => f (T + pureTensor a b c)))) =
        Probability.avg (fun c : Fin q → F2 =>
          Probability.avg (fun b : Fin r → F2 =>
            Probability.avg (fun a : Fin p → F2 =>
              ∑ A : TensorSpace p r q,
                tensorFourierCoeff f A *
                  tensorCharacter A (T + pureTensor a b c)))) := by
      apply Probability.avg_eq_of_const
      intro c
      apply Probability.avg_eq_of_const
      intro b
      apply Probability.avg_eq_of_const
      intro a
      rw [tensorFourier_inversion f (T + pureTensor a b c)]
    _ = Probability.avg (fun c : Fin q → F2 =>
        Probability.avg (fun b : Fin r → F2 =>
          ∑ A : TensorSpace p r q,
            Probability.avg (fun a : Fin p → F2 =>
              tensorFourierCoeff f A *
                tensorCharacter A (T + pureTensor a b c)))) := by
      apply Probability.avg_eq_of_const
      intro c
      apply Probability.avg_eq_of_const
      intro b
      rw [Probability.avg_sum_comm]
    _ = Probability.avg (fun c : Fin q → F2 =>
        ∑ A : TensorSpace p r q,
          Probability.avg (fun b : Fin r → F2 =>
            Probability.avg (fun a : Fin p → F2 =>
              tensorFourierCoeff f A *
                tensorCharacter A (T + pureTensor a b c)))) := by
      apply Probability.avg_eq_of_const
      intro c
      rw [Probability.avg_sum_comm]
    _ = ∑ A : TensorSpace p r q,
        Probability.avg (fun c : Fin q → F2 =>
          Probability.avg (fun b : Fin r → F2 =>
            Probability.avg (fun a : Fin p → F2 =>
              tensorFourierCoeff f A *
                tensorCharacter A (T + pureTensor a b c)))) := by
      rw [Probability.avg_sum_comm]
    _ = ∑ A : TensorSpace p r q,
        tensorFourierCoeff f A * rankOneTensorWalk (tensorCharacter A) T := by
      apply Finset.sum_congr rfl
      intro A _
      calc
        Probability.avg (fun c : Fin q → F2 =>
            Probability.avg (fun b : Fin r → F2 =>
              Probability.avg (fun a : Fin p → F2 =>
                tensorFourierCoeff f A *
                  tensorCharacter A (T + pureTensor a b c)))) =
            Probability.avg (fun c : Fin q → F2 =>
              Probability.avg (fun b : Fin r → F2 =>
                tensorFourierCoeff f A * Probability.avg (fun a : Fin p → F2 =>
                  tensorCharacter A (T + pureTensor a b c)))) := by
          apply Probability.avg_eq_of_const
          intro c
          apply Probability.avg_eq_of_const
          intro b
          rw [Probability.avg_mul_left]
        _ = Probability.avg (fun c : Fin q → F2 =>
            tensorFourierCoeff f A * Probability.avg (fun b : Fin r → F2 =>
              Probability.avg (fun a : Fin p → F2 =>
                tensorCharacter A (T + pureTensor a b c)))) := by
          apply Probability.avg_eq_of_const
          intro c
          rw [Probability.avg_mul_left]
        _ = tensorFourierCoeff f A * Probability.avg (fun c : Fin q → F2 =>
            Probability.avg (fun b : Fin r → F2 =>
              Probability.avg (fun a : Fin p → F2 =>
                tensorCharacter A (T + pureTensor a b c)))) := by
          rw [Probability.avg_mul_left]
        _ = tensorFourierCoeff f A *
            rankOneTensorWalk (tensorCharacter A) T := rfl
    _ = ∑ A : TensorSpace p r q,
        rankOneTensorWalkBias A * tensorFourierCoeff f A * tensorCharacter A T := by
      apply Finset.sum_congr rfl
      intro A _
      rw [rankOneTensorWalk_tensorCharacter]
      ring

/-- The tensor-walk quadratic form is Fourier square mass weighted by the
rank-one tensor-walk eigenvalues. -/
theorem avg_mul_rankOneTensorWalk_eq_fourierSum {p r q : ℕ}
    (f : TensorSpace p r q → ℝ) :
    Probability.avg (fun T => f T * rankOneTensorWalk f T) =
      ∑ A : TensorSpace p r q,
        rankOneTensorWalkBias A * (tensorFourierCoeff f A) ^ 2 := by
  rw [show rankOneTensorWalk f = fun T =>
      ∑ A : TensorSpace p r q,
        rankOneTensorWalkBias A * tensorFourierCoeff f A * tensorCharacter A T by
    funext T
    exact rankOneTensorWalk_fourierExpansion f T]
  calc
    Probability.avg (fun T => f T *
        ∑ A : TensorSpace p r q,
          rankOneTensorWalkBias A * tensorFourierCoeff f A * tensorCharacter A T) =
        Probability.avg (fun T => ∑ A : TensorSpace p r q,
          rankOneTensorWalkBias A * tensorFourierCoeff f A *
            (f T * tensorCharacter A T)) := by
      apply Probability.avg_eq_of_const
      intro T
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A _
      ring
    _ = ∑ A : TensorSpace p r q,
        Probability.avg (fun T => rankOneTensorWalkBias A * tensorFourierCoeff f A *
          (f T * tensorCharacter A T)) := by
      rw [Probability.avg_sum_comm]
    _ = ∑ A : TensorSpace p r q,
        rankOneTensorWalkBias A * (tensorFourierCoeff f A) ^ 2 := by
      apply Finset.sum_congr rfl
      intro A _
      rw [Probability.avg_mul_left]
      unfold tensorFourierCoeff tensorCharacter
      rw [show Probability.avg (fun T : TensorSpace p r q =>
          f T * matrixCharacter (tensorFlattenUV p r q A)
            (tensorFlattenUV p r q T)) =
          Probability.avg (fun M : MatrixSpace (p * r) q =>
            f ((tensorFlattenUV p r q).symm M) *
              matrixCharacter (tensorFlattenUV p r q A) M) by
        simpa using Probability.avg_equiv (tensorFlattenUV p r q)
          (fun M => f ((tensorFlattenUV p r q).symm M) *
            matrixCharacter (tensorFlattenUV p r q A) M)]
      change rankOneTensorWalkBias A *
          matrixFourierCoeff
            (fun M => f ((tensorFlattenUV p r q).symm M))
              (tensorFlattenUV p r q A) *
          matrixFourierCoeff
            (fun M => f ((tensorFlattenUV p r q).symm M))
              (tensorFlattenUV p r q A) =
        rankOneTensorWalkBias A *
          (matrixFourierCoeff
            (fun M => f ((tensorFlattenUV p r q).symm M))
              (tensorFlattenUV p r q A)) ^ 2
      ring

/-- Every sign-valued tensor function has total Fourier square mass one. -/
theorem sum_tensorFourierCoeff_sq_sign_eq_one {p r q : ℕ}
    (g : TensorSpace p r q → Sign) :
    ∑ A : TensorSpace p r q,
      (tensorFourierCoeff (fun T => (g T : ℝ)) A) ^ 2 = 1 := by
  rw [← tensorFourier_parseval]
  rw [show (fun T => (g T : ℝ) ^ 2) = fun _ => 1 by
    funext T
    rcases (g T).2 with h | h <;> simp [h]]
  exact Probability.avg_const 1

/-- For a balanced sign function `g`, the rank-one tensor-walk correlation
`avg (g · W g)` is at most `3/4 - (1/8) · (non-pure Fourier tail of g)`. -/
theorem avg_mul_rankOneTensorWalk_le_three_quarters_sub_eighth_nonPureTail
    {p r q : ℕ} (g : TensorSpace p r q → Sign)
    (hbalanced : Probability.avg (fun T => (g T : ℝ)) = 0) :
    Probability.avg (fun T => (g T : ℝ) *
        rankOneTensorWalk (fun S => (g S : ℝ)) T) ≤
      3 / 4 - 1 / 8 * tensorNonPureTail (fun T => (g T : ℝ)) := by
  classical
  let f : TensorSpace p r q → ℝ := fun T => (g T : ℝ)
  have hzeroCoeff : tensorFourierCoeff f 0 = 0 := by
    rw [tensorFourierCoeff_zero]
    exact hbalanced
  have hterm : ∀ A : TensorSpace p r q,
      rankOneTensorWalkBias A * (tensorFourierCoeff f A) ^ 2 ≤
        3 / 4 * (tensorFourierCoeff f A) ^ 2 -
          if IsPureTensorFrequency A then 0
          else 1 / 8 * (tensorFourierCoeff f A) ^ 2 := by
    intro A
    by_cases hAzero : A = 0
    · subst A
      rw [hzeroCoeff]
      norm_num
    · by_cases hpure : IsPureTensorFrequency A
      · rw [ite_eq_left hpure]
        have hbias :=
          (rankOneTensorWalkBias_eq_three_quarters_iff_isPureTensorFrequency
            A hAzero).2 hpure
        rw [hbias]
        simp
      · rw [ite_eq_right hpure]
        have hbias := rankOneTensorWalkBias_le_five_eighths_of_not_pure A hpure
        have hsquare : 0 ≤ (tensorFourierCoeff f A) ^ 2 := sq_nonneg _
        nlinarith [mul_le_mul_of_nonneg_right hbias hsquare]
  rw [avg_mul_rankOneTensorWalk_eq_fourierSum]
  calc
    (∑ A : TensorSpace p r q,
        rankOneTensorWalkBias A * (tensorFourierCoeff f A) ^ 2) ≤
        ∑ A : TensorSpace p r q,
          (3 / 4 * (tensorFourierCoeff f A) ^ 2 -
            if IsPureTensorFrequency A then 0
            else 1 / 8 * (tensorFourierCoeff f A) ^ 2) :=
      Finset.sum_le_sum fun A _ => hterm A
    _ = 3 / 4 * ∑ A : TensorSpace p r q,
          (tensorFourierCoeff f A) ^ 2 -
        1 / 8 * tensorNonPureTail f := by
      unfold tensorNonPureTail
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A _
      by_cases hpure : IsPureTensorFrequency A <;> simp [hpure]
    _ = 3 / 4 - 1 / 8 * tensorNonPureTail f := by
      rw [sum_tensorFourierCoeff_sq_sign_eq_one]
      ring

/-- If `g` is balanced and its rank-one tensor-walk correlation is at least `3/4 - η`, then its
non-pure Fourier tail is at most `8η`. -/
theorem tensorNonPureTail_le_eight_mul_of_rankOneTensorWalk
    {p r q : ℕ} (g : TensorSpace p r q → Sign) (eta : ℝ)
    (hbalanced : Probability.avg (fun T => (g T : ℝ)) = 0)
    (hcorrelation : 3 / 4 - eta ≤ Probability.avg (fun T => (g T : ℝ) *
      rankOneTensorWalk (fun S => (g S : ℝ)) T)) :
    tensorNonPureTail (fun T => (g T : ℝ)) ≤ 8 * eta := by
  have hupper :=
    avg_mul_rankOneTensorWalk_le_three_quarters_sub_eighth_nonPureTail
      g hbalanced
  nlinarith

/-- **Balanced rank-one tensor-walk inverse theorem.**

For `p, r ≥ 1` there is `η₀ > 0` such that for every `q ≥ 1`, every balanced sign function `g` on
`F₂^{p×r×q}` and every `0 ≤ η < η₀` with tensor-walk correlation at least `3/4 - η`, there is a sign
function `h` whose selected set is measurable in some Segre frame and with Hamming distance from `g`
at most `16η + 9 · fixedWidthGeneralizedCrossModulus (p·r) (8η)`. -/
theorem robustScalarTensorFKN_of_rankOneTensorWalk
    (p r : ℕ) (hp : 1 ≤ p) (hr : 1 ≤ r) :
    ∃ eta₀ : ℝ, 0 < eta₀ ∧
      ∀ (q : ℕ), 1 ≤ q → ∀ (g : TensorSpace p r q → Sign) (eta : ℝ),
        0 ≤ eta → eta < eta₀ →
        Probability.avg (fun T => (g T : ℝ)) = 0 →
        3 / 4 - eta ≤ Probability.avg (fun T => (g T : ℝ) *
          rankOneTensorWalk (fun S => (g S : ℝ)) T) →
          ∃ h : TensorSpace p r q → Sign,
            hammingDistance g h ≤
                16 * eta +
                  9 * fixedWidthGeneralizedCrossModulus (p * r) (8 * eta) ∧
              ∃ frame : TensorCrossFrame p r q,
                frame.Measurable (tensorSelectedSet h) := by
  obtain ⟨tailEta, htailEta, hFKN⟩ := robustScalarTensorFKN p r hp hr
  refine ⟨tailEta / 8, by positivity, ?_⟩
  intro q hq g eta heta hsmall hbalanced hcorrelation
  have htail : tensorNonPureTail (fun T => (g T : ℝ)) ≤ 8 * eta :=
    tensorNonPureTail_le_eight_mul_of_rankOneTensorWalk
      g eta hbalanced hcorrelation
  have hscaledSmall : 8 * eta < tailEta := by
    nlinarith
  obtain ⟨h, hdistance, hframe⟩ :=
    hFKN q hq g (8 * eta) (by positivity) hscaledSmall htail
  refine ⟨h, ?_, hframe⟩
  nlinarith

end
end Grassmann.BilinearForms
