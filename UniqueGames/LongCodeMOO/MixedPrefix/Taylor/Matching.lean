import UniqueGames.LongCodeMOO.MixedPrefix.ScalarTarget
import UniqueGames.LongCodeMOO.MixedPrefix.Taylor.Core
import UniqueGames.LongCodeMOO.MixedPrefix.Taylor.PointwiseReduction
import UniqueGames.LongCodeMOO.Analytic.TaylorRemainderSigned

/-!
# The mixed-prefix step bound from Taylor expansion

This file carries out the local replacement step of the Mossel–O'Donnell–Oleszkiewicz (MOO)
invariance proof:

* expand the discrete and the Gaussian step evaluations to second order around the common
  step base;
* the averaged second-order Taylor polynomials agree
  (`MooUniformQaryMixedPrefixSecondOrderMatch`);
* the cubic remainders are bounded at the influence scale
  (`MooUniformQaryMixedPrefixTaylorRemainderBound`).

Together with the integrability hypothesis `MooUniformQaryMixedPrefixTaylorIntegrable`, which
lets the Gaussian mean be split into Taylor polynomial and remainder, these give the scalar step
bound `MooUniformQaryMixedPrefixScalarBound` and hence the invariance statement.
-/

namespace UniqueGames
section

noncomputable section

/-- Second-order matching, Taylor integrability and the cubic remainder bound give the scalar
step bound `MooUniformQaryMixedPrefixScalarBound`. -/
theorem mooUniformQaryMixedPrefixScalarBound_of_secondOrderMatch
    {q : ℕ} [NeZero q]
    (hmatch : MooUniformQaryMixedPrefixSecondOrderMatch q)
    (hint : MooUniformQaryMixedPrefixTaylorIntegrable q)
    (hrem : MooUniformQaryMixedPrefixTaylorRemainderBound q) :
    MooUniformQaryMixedPrefixScalarBound q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf Ψ M hC3
  rcases hrem γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ M hC3 with
    ⟨BG, BD, hG, hD, hsum⟩
  refine ⟨fun k => if hk : k < R then (BG k + BD k) / 2 else 0, ?_, ?_⟩
  · intro k
    by_cases hk : k < R
    · have hmatchk := hmatch γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ k hk
      have hrewrite :
          longCodeMixedPrefixStepGaussianAverage (q := q) (R := R) γ d h hk Ψ -
              longCodeMixedPrefixStepDiscreteAverage (q := q) (R := R) γ d h hk Ψ
            =
          Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean
              (longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (fun z =>
                longCodeMixedPrefixStepGaussianEval (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z -
                longCodeMixedPrefixStepTaylor2GaussianEval (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z)) -
          Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean
              (longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (fun z =>
                longCodeMixedPrefixStepDiscreteEval (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z -
                longCodeMixedPrefixStepTaylor2DiscreteEval (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z)) := by
        have hgauss_sub :
            longCodeMixedPrefixStepGaussianAverage (q := q) (R := R) γ d h hk Ψ -
                Probability.avg (fun x : LongCodePoint q R =>
                  Gaussian.gaussianMean
                    (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                    (fun z =>
                      longCodeMixedPrefixStepTaylor2GaussianEval (q := q) (R := R) γ d h
                        (k := k) hk Ψ x z))
              =
            Probability.avg (fun x : LongCodePoint q R =>
              Gaussian.gaussianMean
                (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (fun z =>
                  longCodeMixedPrefixStepGaussianEval (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z -
                  longCodeMixedPrefixStepTaylor2GaussianEval (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z)) := by
          rw [show
            longCodeMixedPrefixStepGaussianAverage (q := q) (R := R) γ d h hk Ψ
              =
            Probability.avg (fun x : LongCodePoint q R =>
              Gaussian.gaussianMean
                (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (fun z =>
                  longCodeMixedPrefixStepGaussianEval (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z)) by rfl]
          rw [← Probability.avg_sub]
          unfold Probability.avg
          congr
          ext x
          rcases hint γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ M hC3 k hk x with
            ⟨hGInt, hTGInt, _, _, _⟩
          exact (gaussianMean_sub hGInt hTGInt).symm
        have hdisc_sub :
            longCodeMixedPrefixStepDiscreteAverage (q := q) (R := R) γ d h hk Ψ -
                Probability.avg (fun x : LongCodePoint q R =>
                  Gaussian.gaussianMean
                    (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                    (fun z =>
                      longCodeMixedPrefixStepTaylor2DiscreteEval (q := q) (R := R) γ d h
                        (k := k) hk Ψ x z))
              =
            Probability.avg (fun x : LongCodePoint q R =>
              Gaussian.gaussianMean
                (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (fun z =>
                  longCodeMixedPrefixStepDiscreteEval (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z -
                  longCodeMixedPrefixStepTaylor2DiscreteEval (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z)) := by
          rw [show
            longCodeMixedPrefixStepDiscreteAverage (q := q) (R := R) γ d h hk Ψ
              =
            Probability.avg (fun x : LongCodePoint q R =>
              Gaussian.gaussianMean
                (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (fun z =>
                  longCodeMixedPrefixStepDiscreteEval (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z)) by rfl]
          rw [← Probability.avg_sub]
          unfold Probability.avg
          congr
          ext x
          rcases hint γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ M hC3 k hk x with
            ⟨_, _, hDInt, hTDInt, _⟩
          exact (gaussianMean_sub hDInt hTDInt).symm
        calc
          longCodeMixedPrefixStepGaussianAverage (q := q) (R := R) γ d h hk Ψ -
              longCodeMixedPrefixStepDiscreteAverage (q := q) (R := R) γ d h hk Ψ
            =
          (longCodeMixedPrefixStepGaussianAverage (q := q) (R := R) γ d h hk Ψ -
              Probability.avg (fun x : LongCodePoint q R =>
                Gaussian.gaussianMean
                  (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  (fun z =>
                    longCodeMixedPrefixStepTaylor2GaussianEval (q := q) (R := R) γ d h
                      (k := k) hk Ψ x z))) -
            (longCodeMixedPrefixStepDiscreteAverage (q := q) (R := R) γ d h hk Ψ -
              Probability.avg (fun x : LongCodePoint q R =>
                Gaussian.gaussianMean
                  (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  (fun z =>
                    longCodeMixedPrefixStepTaylor2DiscreteEval (q := q) (R := R) γ d h
                      (k := k) hk Ψ x z))) := by
                rw [hmatchk]
                ring
          _ =
          Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean
              (longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (fun z =>
                longCodeMixedPrefixStepGaussianEval (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z -
                longCodeMixedPrefixStepTaylor2GaussianEval (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z)) -
          Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean
              (longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (fun z =>
                longCodeMixedPrefixStepDiscreteEval (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z -
                longCodeMixedPrefixStepTaylor2DiscreteEval (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z)) := by
                rw [hgauss_sub, hdisc_sub]
      have habs :
          |Probability.avg (fun x : LongCodePoint q R =>
              Gaussian.gaussianMean
                (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (fun z =>
                  longCodeMixedPrefixStepGaussianEval (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z -
                  longCodeMixedPrefixStepTaylor2GaussianEval (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z)) -
            Probability.avg (fun x : LongCodePoint q R =>
              Gaussian.gaussianMean
                (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (fun z =>
                  longCodeMixedPrefixStepDiscreteEval (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z -
                  longCodeMixedPrefixStepTaylor2DiscreteEval (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z))|
            ≤
          |Probability.avg (fun x : LongCodePoint q R =>
              Gaussian.gaussianMean
                (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (fun z =>
                  longCodeMixedPrefixStepGaussianEval (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z -
                  longCodeMixedPrefixStepTaylor2GaussianEval (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z))| +
          |Probability.avg (fun x : LongCodePoint q R =>
              Gaussian.gaussianMean
                (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (fun z =>
                  longCodeMixedPrefixStepDiscreteEval (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z -
                  longCodeMixedPrefixStepTaylor2DiscreteEval (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z))| := by
        simpa [sub_eq_add_neg, abs_neg] using
          norm_add_le
            (Probability.avg (fun x : LongCodePoint q R =>
              Gaussian.gaussianMean
                (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (fun z =>
                  longCodeMixedPrefixStepGaussianEval (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z -
                  longCodeMixedPrefixStepTaylor2GaussianEval (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z)))
            (-(Probability.avg (fun x : LongCodePoint q R =>
              Gaussian.gaussianMean
                (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (fun z =>
                  longCodeMixedPrefixStepDiscreteEval (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z -
                  longCodeMixedPrefixStepTaylor2DiscreteEval (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z))))
      calc
        longCodeMixedPrefixStepGapAt (q := q) (R := R) γ d h Ψ k
          =
          |longCodeMixedPrefixStepGaussianAverage (q := q) (R := R) γ d h hk Ψ -
            longCodeMixedPrefixStepDiscreteAverage (q := q) (R := R) γ d h hk Ψ| := by
              simp [longCodeMixedPrefixStepGapAt, longCodeMixedPrefixStepGap, hk]
        _ =
        |Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean
              (longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (fun z =>
                longCodeMixedPrefixStepGaussianEval (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z -
                longCodeMixedPrefixStepTaylor2GaussianEval (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z)) -
          Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean
              (longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (fun z =>
                longCodeMixedPrefixStepDiscreteEval (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z -
                longCodeMixedPrefixStepTaylor2DiscreteEval (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z))| := by
              rw [hrewrite]
        _ ≤
          |Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean
              (longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (fun z =>
                longCodeMixedPrefixStepGaussianEval (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z -
                longCodeMixedPrefixStepTaylor2GaussianEval (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z))| +
          |Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean
              (longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (fun z =>
                longCodeMixedPrefixStepDiscreteEval (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z -
                longCodeMixedPrefixStepTaylor2DiscreteEval (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z))| := habs
        _ ≤ M * ((1 : ℝ) / 6) * BG k + (M * ((1 : ℝ) / 6) * BD k) := by
              exact add_le_add (hG k hk) (hD k hk)
        _ = M * ((1 : ℝ) / 3) * (if hk : k < R then (BG k + BD k) / 2 else 0) := by
              simp [hk]
              ring
    · simp [longCodeMixedPrefixStepGapAt, hk]
  · intro k
    by_cases hk : k < R
    · have h := hsum k hk
      simp [hk]
      linarith
    · simp [hk]

/-- Second-order matching, Taylor integrability and the cubic remainder bound imply the
invariance statement `MooUniformQaryThirdDerivInvariancePrimitive`. -/
theorem mooUniformQaryThirdDerivInvariancePrimitive_of_secondOrderMatch
    {q : ℕ} [NeZero q]
    (hmatch : MooUniformQaryMixedPrefixSecondOrderMatch q)
    (hint : MooUniformQaryMixedPrefixTaylorIntegrable q)
    (hrem : MooUniformQaryMixedPrefixTaylorRemainderBound q) :
    MooUniformQaryThirdDerivInvariancePrimitive q := by
  apply mooUniformQaryThirdDerivInvariancePrimitive_of_scalarBound (q := q)
  exact mooUniformQaryMixedPrefixScalarBound_of_secondOrderMatch (q := q) hmatch hint hrem

end

end
end UniqueGames
