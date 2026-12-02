import UniqueGames.LongCodeMOO.MixedPrefix.Discrete.Targets
import UniqueGames.LongCodeMOO.MixedPrefix.LastFiberAveraging
import UniqueGames.LongCodeMOO.Coordinates.Join23

/-!
# Discrete mixed-prefix targets from fiber statements

On the discrete side of the mixed-prefix comparison two statements suffice:

* `MooUniformQaryMixedPrefixBaseFiberInvariant`: the mixed-prefix base is invariant under
  updating the active coordinate;
* `MooUniformQaryMixedPrefixWeightedFiberMass`: the weighted fiberwise second moment of the
  active block equals the averaged weight times the last-support Fourier mass.

This file shows that they imply the discrete targets `MooUniformQaryMixedPrefixDiscreteLinearZero`
and `MooUniformQaryMixedPrefixDiscreteQuadraticMass` of
`UniqueGames.LongCodeMOO.MixedPrefix.Discrete.Targets`.
-/

namespace UniqueGames
section

open MeasureTheory

noncomputable section

/-- The proposition that, under the hypotheses of the invariance theorem, the mixed-prefix base
`longCodeMixedPrefixStepBase` at step `k` is unchanged by updating discrete coordinate `k`.

This is a strong universal claim used as a hypothesis, and it fails in general: the base contains
the smoothed blocks at indices `i > k`, which may involve coordinate `k` (see
`MooUniformQaryFutureBlockFiberInvariant`). -/
def MooUniformQaryMixedPrefixBaseFiberInvariant
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ k : ℕ, ∀ hk : k < R,
        ∀ x : LongCodePoint q R,
          ∀ a : LongCodeValue q,
            ∀ z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ,
              longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk
                (Function.update x ⟨k, hk⟩ a) z
                =
              longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z

/-- The proposition that, under the hypotheses of the invariance theorem, for every `Ψ` and `k`
the average over `x` and Gaussian `z` of `Ψ''(base)/2` times the fiber average
`E_a[D_k(x with x_k = a)²]` of the squared smoothed block equals the average of `Ψ''(base)/2`
times the last-support Fourier mass `∑ |ĥ(α)|²` at `k`. It is a strong universal claim (over
all `Ψ`) used as a hypothesis. -/
def MooUniformQaryMixedPrefixWeightedFiberMass
    (q : ℕ) [NeZero q] : Prop :=
  ∀ γ : ℝ, ∀ d : ℕ, ∀ τ : ℝ,
    0 < γ →
    γ < 1 →
    0 < τ →
    τ < 1 / 2 →
    ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
      (∀ x, 0 ≤ h x) →
      (∀ x, h x ≤ 1) →
      longCodeMean h = 1 / q →
      (∀ i : Fin R,
        longCodeLowDegreeInfluence (q := q) (R := R) d h i ≤ τ) →
      ∀ Ψ : ℝ → ℝ,
        ∀ k : ℕ, ∀ hk : k < R,
          Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean
              (longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (fun z =>
                (iteratedDeriv 2 Ψ
                    (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2) *
                  Probability.avg (fun a : LongCodeValue q =>
                    (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d
                      ⟨k, hk⟩ h (Function.update x ⟨k, hk⟩ a)) ^ 2)))
            =
          Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean
              (longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (fun z =>
                iteratedDeriv 2 Ψ
                  (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2)) *
            Finset.sum
              (Finset.univ.filter
                (fun α : LongCodePoint q R =>
                  longCodeLastCoordBlockPred (q := q) d ⟨k, hk⟩ α))
              (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α))

/-- If the mixed-prefix base is invariant under updating coordinate `k`, the discrete linear term
of the step-`k` expansion averages to zero. -/
theorem avg_gaussianMean_longCodeMixedPrefixStepLinearDiscrete_eq_zero_of_baseFiberInvariant
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R)
    (Ψ : ℝ → ℝ)
    (hlin_int :
      ∀ x : LongCodePoint q R,
        Integrable
          (fun z =>
            longCodeMixedPrefixStepLinearDiscrete (q := q) (R := R) γ d h hk Ψ x z)
          (Gaussian.gaussianPi (longCodeCanonicalGaussianDim (q := q) (R := R) d)))
    (hbase :
      ∀ x : LongCodePoint q R,
        ∀ a : LongCodeValue q,
          ∀ z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ,
            longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk
              (Function.update x ⟨k, hk⟩ a) z
              =
            longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) :
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (fun z =>
          longCodeMixedPrefixStepLinearDiscrete (q := q) (R := R) γ d h hk Ψ x z)) = 0 := by
  classical
  rw [avg_gaussianMean_comm
    (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
    (g := fun x z =>
      longCodeMixedPrefixStepLinearDiscrete (q := q) (R := R) γ d h hk Ψ x z)
    hlin_int]
  have hpoint :
      ∀ z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ,
        Probability.avg (fun x : LongCodePoint q R =>
          longCodeMixedPrefixStepLinearDiscrete (q := q) (R := R) γ d h hk Ψ x z) = 0 := by
    intro z
    simpa [longCodeMixedPrefixStepLinearDiscrete,
      longCodeSmoothedLowDegreeLastCoordBlock] using
      (avg_mul_longCodeSmoothedLowDegreeLastCoordBlock_eq_zero_of_fiberInvariant
        (q := q) (R := R) γ d ⟨k, hk⟩ h
        (fun x : LongCodePoint q R =>
          deriv Ψ (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z))
        (by
          intro x a
          simp [hbase x a z]))
  have hzero :
      Gaussian.gaussianMean
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (fun z =>
          Probability.avg (fun x : LongCodePoint q R =>
            longCodeMixedPrefixStepLinearDiscrete (q := q) (R := R) γ d h hk Ψ x z))
        =
      Gaussian.gaussianMean
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (fun _ => 0) := by
    apply Gaussian.gaussianMean_eq_of_pointwise
    exact hpoint
  simpa [Gaussian.gaussianMean, gaussianMean] using hzero

/-- If the mixed-prefix base is invariant under updating coordinate `k`, the average of the
discrete quadratic term equals that of `Ψ''(base)/2` times the fiber average of the squared
smoothed block. -/
theorem avg_gaussianMean_longCodeMixedPrefixStepQuadraticDiscrete_eq_weightedFiberMass
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R)
    (Ψ : ℝ → ℝ)
    (hA_int :
      ∀ x : LongCodePoint q R,
        Integrable
          (fun z =>
            iteratedDeriv 2 Ψ
              (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2)
          (Gaussian.gaussianPi (longCodeCanonicalGaussianDim (q := q) (R := R) d)))
    (hquad_int :
      ∀ x : LongCodePoint q R,
        Integrable
          (fun z =>
            longCodeMixedPrefixStepQuadraticDiscrete (q := q) (R := R) γ d h hk Ψ x z)
          (Gaussian.gaussianPi (longCodeCanonicalGaussianDim (q := q) (R := R) d)))
    (hbase :
      ∀ x : LongCodePoint q R,
        ∀ a : LongCodeValue q,
          ∀ z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ,
            longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk
              (Function.update x ⟨k, hk⟩ a) z
              =
            longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) :
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (fun z =>
          longCodeMixedPrefixStepQuadraticDiscrete (q := q) (R := R) γ d h hk Ψ x z))
      =
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (fun z =>
          (iteratedDeriv 2 Ψ
              (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2) *
            Probability.avg (fun a : LongCodeValue q =>
              (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d
                ⟨k, hk⟩ h (Function.update x ⟨k, hk⟩ a)) ^ 2))) := by
  classical
  rw [avg_gaussianMean_comm
    (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
    (g := fun x z =>
      longCodeMixedPrefixStepQuadraticDiscrete (q := q) (R := R) γ d h hk Ψ x z)
    hquad_int]
  rw [avg_gaussianMean_comm
    (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
    (g := fun x z =>
      (iteratedDeriv 2 Ψ
          (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2) *
        Probability.avg (fun a : LongCodeValue q =>
          (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d
            ⟨k, hk⟩ h (Function.update x ⟨k, hk⟩ a)) ^ 2))
    (fun x => by
      simpa using
        (hA_int x).mul_const
          (Probability.avg (fun a : LongCodeValue q =>
            (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d
              ⟨k, hk⟩ h (Function.update x ⟨k, hk⟩ a)) ^ 2)))]
  have hpoint :
      ∀ z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ,
        Probability.avg (fun x : LongCodePoint q R =>
          longCodeMixedPrefixStepQuadraticDiscrete (q := q) (R := R) γ d h hk Ψ x z)
        =
      Probability.avg (fun x : LongCodePoint q R =>
        (iteratedDeriv 2 Ψ
            (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2) *
          Probability.avg (fun a : LongCodeValue q =>
            (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d
              ⟨k, hk⟩ h (Function.update x ⟨k, hk⟩ a)) ^ 2)) := by
    intro z
    simpa [longCodeMixedPrefixStepQuadraticDiscrete,
      longCodeSmoothedLowDegreeLastCoordBlock] using
      (avg_mul_longCodeSmoothedLowDegreeLastCoordBlock_sq_eq_avg_mul_fiberAvgSq_of_fiberInvariant
        (q := q) (R := R) γ d ⟨k, hk⟩ h
        (fun x : LongCodePoint q R =>
          iteratedDeriv 2 Ψ
            (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2)
        (by
          intro x a
          simp [hbase x a z]))
  exact Gaussian.gaussianMean_eq_of_pointwise hpoint

/-- Base fiber invariance and the integrability hypotheses give the discrete linear target. -/
theorem mooUniformQaryMixedPrefixDiscreteLinearZero_of_baseFiberInvariant
    {q : ℕ} [NeZero q]
    (hbase : MooUniformQaryMixedPrefixBaseFiberInvariant q)
    (hLQint : MooUniformQaryMixedPrefixLinearQuadraticIntegrable q) :
    MooUniformQaryMixedPrefixDiscreteLinearZero q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf Ψ k hk
  exact avg_gaussianMean_longCodeMixedPrefixStepLinearDiscrete_eq_zero_of_baseFiberInvariant
    (q := q) (R := R) γ d h hk Ψ
    (fun x => by
      rcases hLQint γ d τ hγ0 hγ1 hτ0 hτ1 (R := R) h hh0 hh1 hmean hinf Ψ k hk x with
        ⟨_, _, _, hlin_int, _, _⟩
      exact hlin_int)
    (hbase γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf k hk)

/-- Base fiber invariance, the weighted fiber-mass identity and the integrability hypotheses give
the discrete quadratic target. -/
theorem mooUniformQaryMixedPrefixDiscreteQuadraticMass_of_baseFiberInvariant_and_weightedFiberMass
    {q : ℕ} [NeZero q]
    (hbase : MooUniformQaryMixedPrefixBaseFiberInvariant q)
    (hweight : MooUniformQaryMixedPrefixWeightedFiberMass q)
    (hA_int :
      ∀ γ : ℝ, ∀ d : ℕ,
        ∀ {R : ℕ} [NeZero R] (h : LongCodeRealFunc q R),
          ∀ Ψ : ℝ → ℝ, ∀ k : ℕ, ∀ hk : k < R,
            ∀ x : LongCodePoint q R,
              Integrable
                (fun z =>
                  iteratedDeriv 2 Ψ
                    (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2)
                (Gaussian.gaussianPi (longCodeCanonicalGaussianDim (q := q) (R := R) d)))
    (hLQint : MooUniformQaryMixedPrefixLinearQuadraticIntegrable q) :
    MooUniformQaryMixedPrefixDiscreteQuadraticMass q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf Ψ k hk
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (fun z =>
          longCodeMixedPrefixStepQuadraticDiscrete (q := q) (R := R) γ d h hk Ψ x z))
      =
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (fun z =>
          (iteratedDeriv 2 Ψ
              (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2) *
            Probability.avg (fun a : LongCodeValue q =>
              (longCodeSmoothedLowDegreeLastCoordBlock (q := q) (R := R) γ d
                ⟨k, hk⟩ h (Function.update x ⟨k, hk⟩ a)) ^ 2))) := by
          exact avg_gaussianMean_longCodeMixedPrefixStepQuadraticDiscrete_eq_weightedFiberMass
            (q := q) (R := R) γ d h hk Ψ
            (hA_int γ d h Ψ k hk)
            (fun x => by
              rcases hLQint γ d τ hγ0 hγ1 hτ0 hτ1 (R := R) h hh0 hh1 hmean hinf Ψ k hk x with
                ⟨_, _, _, _, _, hquad_int⟩
              exact hquad_int)
            (hbase γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf k hk)
    _ =
      Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean
        (longCodeCanonicalGaussianDim (q := q) (R := R) d)
        (fun z =>
          iteratedDeriv 2 Ψ
            (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2)) *
      Finset.sum
        (Finset.univ.filter
          (fun α : LongCodePoint q R =>
            longCodeLastCoordBlockPred (q := q) d ⟨k, hk⟩ α))
        (fun α => Complex.normSq (longCodeFourierCoeffReal (q := q) (R := R) h α)) := by
          exact hweight γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ k hk

end

end
end UniqueGames
