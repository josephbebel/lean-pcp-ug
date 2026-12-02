import UniqueGames.LongCodeMOO.MixedPrefix.Taylor.AverageReduction
import UniqueGames.LongCodeMOO.Analytic.TaylorRemainderSigned
import Probability.Average.Lemmas

/-!
# Averaged Taylor remainders from the pointwise bound

The averaged Taylor-remainder estimate `MooUniformQaryMixedPrefixAverageTaylorRemainder` combines
two separate facts:

* the scalar Taylor bound `|Ψ(x + δ) - T₂(x, δ)| ≤ (M/6) |δ|³` for `C³` functions with
  `|Ψ'''| ≤ M`, applied pointwise to the mixed-prefix evaluations;
* the Gaussian integrability needed to pass that pointwise bound through `gaussianMean`
  (`MooUniformQaryMixedPrefixTaylorIntegrable`).

This file proves the scalar bound in the required form and derives the averaged estimate from
the integrability hypothesis.
-/

namespace UniqueGames
section

open MeasureTheory

noncomputable section

/-- Linearity of the Gaussian mean for a difference of integrable functions. -/
lemma gaussianMean_sub
    {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (hf :
      Integrable f
        (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hg :
      Integrable g
        (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))) :
    Gaussian.gaussianMean n (fun z => f z - g z) = Gaussian.gaussianMean n f - Gaussian.gaussianMean n g := by
  unfold Gaussian.gaussianMean _root_.gaussianMean
  rw [MeasureTheory.integral_sub hf hg]

/-- A pointwise bound `|F - G| ≤ δ` between integrable functions bounds the difference of their
Gaussian means by `δ`. -/
lemma abs_gaussianMean_sub_le_of_pointwise_sub_le
    {n : ℕ} (F G : (Fin n → ℝ) → ℝ) (δ : ℝ)
    (hF :
      Integrable F
        (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hG :
      Integrable G
        (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hFG : ∀ x, |F x - G x| ≤ δ) :
    |Gaussian.gaussianMean n F - Gaussian.gaussianMean n G| ≤ δ := by
  let μ : Measure (Fin n → ℝ) :=
    Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have : MeasureTheory.IsProbabilityMeasure μ := by
    infer_instance
  have hsub :
      Gaussian.gaussianMean n F - Gaussian.gaussianMean n G = ∫ x, (F x - G x) ∂μ := by
    have hF' : Integrable F μ := by simpa [μ] using hF
    have hG' : Integrable G μ := by simpa [μ] using hG
    unfold Gaussian.gaussianMean _root_.gaussianMean
    rw [MeasureTheory.integral_sub hF' hG']
  rw [hsub]
  calc
    |∫ x, (F x - G x) ∂μ| ≤ ∫ x, |F x - G x| ∂μ :=
      MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ _x, δ ∂μ := by
      refine MeasureTheory.integral_mono_of_nonneg ?_ (MeasureTheory.integrable_const δ) ?_
      · exact Filter.Eventually.of_forall fun x => abs_nonneg (F x - G x)
      · exact Filter.Eventually.of_forall hFG
    _ = δ := by
      rw [MeasureTheory.integral_const]
      simp

/-- A pointwise bound `|F| ≤ B` with `B` integrable gives `|E F| ≤ E B`. -/
lemma abs_gaussianMean_le_gaussianMean_of_pointwise_le
    {n : ℕ} (F B : (Fin n → ℝ) → ℝ)
    (hB :
      Integrable B
        (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hFB : ∀ x, |F x| ≤ B x) :
    |Gaussian.gaussianMean n F| ≤ Gaussian.gaussianMean n B := by
  let μ : Measure (Fin n → ℝ) :=
    Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  calc
    |Gaussian.gaussianMean n F|
      = |∫ x, F x ∂μ| := by rfl
    _ ≤ ∫ x, |F x| ∂μ := MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ x, B x ∂μ := by
      refine MeasureTheory.integral_mono_of_nonneg ?_ hB ?_
      · exact Filter.Eventually.of_forall fun x => abs_nonneg (F x)
      · exact Filter.Eventually.of_forall hFB
    _ = Gaussian.gaussianMean n B := by rfl

/-- A pointwise bound `|F| ≤ δ` gives `|E F| ≤ δ`. -/
lemma abs_gaussianMean_le_of_pointwise_le
    {n : ℕ} (F : (Fin n → ℝ) → ℝ) (δ : ℝ)
    (hF : ∀ x, |F x| ≤ δ) :
    |Gaussian.gaussianMean n F| ≤ δ := by
  calc
    |Gaussian.gaussianMean n F|
      = |∫ x, F x ∂Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)| := by
          rfl
    _ ≤ ∫ x, |F x| ∂Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) :=
          MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ _x, δ ∂Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) := by
          refine MeasureTheory.integral_mono_of_nonneg ?_ (MeasureTheory.integrable_const δ) ?_
          · exact Filter.Eventually.of_forall fun x => abs_nonneg (F x)
          · exact Filter.Eventually.of_forall hF
    _ = δ := by
          rw [MeasureTheory.integral_const]
          simp

/-- The pointwise Taylor-remainder bound for the mixed-prefix evaluations: for all admissible
parameters and `h`, all `C³` test functions `Ψ` with `|Ψ'''| ≤ M`, every step `k < R` and all
`x`, `z`, the Gaussian remainder is at most `(M/6) |Q_k(z)|³` and the discrete remainder at most
`(M/6) |u_k(x)|³`, where `Q_k` and `u_k` are the Gaussian and smoothed discrete
last-coordinate blocks at `k`. -/
def MooUniformQaryMixedPrefixPointwiseTaylorRemainder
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
      ∀ Ψ : ℝ → ℝ, ∀ M : ℝ,
        MooUniformThirdDerivBound Ψ M →
        ∀ k : ℕ, ∀ hk : k < R, ∀ x : LongCodePoint q R,
          (∀ z,
            |longCodeMixedPrefixStepGaussianEval (q := q) (R := R) γ d h
                (k := k) hk Ψ x z -
              longCodeMixedPrefixStepTaylor2GaussianEval (q := q) (R := R) γ d h
                (k := k) hk Ψ x z|
              ≤
            M * ((1 : ℝ) / 6) *
              |longCodeCanonicalGaussianLastCoordBlock
                (q := q) (R := R) d ⟨k, hk⟩ h z| ^ 3) ∧
          (∀ z,
            |longCodeMixedPrefixStepDiscreteEval (q := q) (R := R) γ d h
                (k := k) hk Ψ x z -
              longCodeMixedPrefixStepTaylor2DiscreteEval (q := q) (R := R) γ d h
                (k := k) hk Ψ x z|
              ≤
            M * ((1 : ℝ) / 6) *
              |Complex.re
                (longCodeSmoothedLowDegreeLastCoordBlockC
                  (q := q) (R := R) γ d ⟨k, hk⟩ h x)| ^ 3)

/-- Gaussian integrability needed to pass the pointwise Taylor-remainder bound through
`gaussianMean`: for all admissible parameters and `h`, all `C³` test functions `Ψ` with
`|Ψ'''| ≤ M`, every step `k < R` and every `x`, the Gaussian and discrete step evaluations, their
second-order Taylor polynomials, and `(M/6) |Q_k|³` are integrable in the Gaussian variables. -/
def MooUniformQaryMixedPrefixTaylorIntegrable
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
      ∀ Ψ : ℝ → ℝ, ∀ M : ℝ,
        MooUniformThirdDerivBound Ψ M →
        ∀ k : ℕ, ∀ hk : k < R, ∀ x : LongCodePoint q R,
          Integrable
            (fun z =>
              longCodeMixedPrefixStepGaussianEval (q := q) (R := R) γ d h
                (k := k) hk Ψ x z)
            (Measure.pi (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
              ProbabilityTheory.gaussianReal 0 1)) ∧
          Integrable
            (fun z =>
              longCodeMixedPrefixStepTaylor2GaussianEval (q := q) (R := R) γ d h
                (k := k) hk Ψ x z)
            (Measure.pi (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
              ProbabilityTheory.gaussianReal 0 1)) ∧
          Integrable
            (fun z =>
              longCodeMixedPrefixStepDiscreteEval (q := q) (R := R) γ d h
                (k := k) hk Ψ x z)
            (Measure.pi (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
              ProbabilityTheory.gaussianReal 0 1)) ∧
          Integrable
            (fun z =>
              longCodeMixedPrefixStepTaylor2DiscreteEval (q := q) (R := R) γ d h
                (k := k) hk Ψ x z)
            (Measure.pi (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
              ProbabilityTheory.gaussianReal 0 1)) ∧
          Integrable
            (fun z =>
              M * ((1 : ℝ) / 6) *
                |longCodeCanonicalGaussianLastCoordBlock
                  (q := q) (R := R) d ⟨k, hk⟩ h z| ^ 3)
            (Measure.pi (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
              ProbabilityTheory.gaussianReal 0 1))

/-- The second-order Taylor bound: for every `C³` function `Ψ` with `|Ψ'''| ≤ M`,
`|Ψ(x + δ) - (Ψ(x) + Ψ'(x) δ + Ψ''(x) δ²/2)| ≤ (M/6) |δ|³`. It is proved in
`mooUniformThirdDerivSharpTaylorRemainder_theorem`. -/
def MooUniformThirdDerivSharpTaylorRemainder : Prop :=
  ∀ {Ψ : ℝ → ℝ} {M x δ : ℝ},
    MooUniformThirdDerivBound Ψ M →
    |Ψ (x + δ) - (Ψ x + deriv Ψ x * δ + (iteratedDeriv 2 Ψ x / 2) * δ ^ 2)|
      ≤ M * ((1 : ℝ) / 6) * |δ| ^ 3

/-- The second-order Taylor bound `MooUniformThirdDerivSharpTaylorRemainder` holds. -/
theorem mooUniformThirdDerivSharpTaylorRemainder_theorem :
    MooUniformThirdDerivSharpTaylorRemainder := by
  intro Ψ M x δ hΨ
  simpa using abs_sub_explicit_taylor_two_le_sixth (Ψ := Ψ) (x := x) (δ := δ) (M := M) hΨ

/-- The scalar Taylor bound gives the pointwise Taylor-remainder bound for the mixed-prefix
evaluations. -/
theorem mooUniformQaryMixedPrefixPointwiseTaylorRemainder_of_sharpScalar
    {q : ℕ} [NeZero q]
    (hsharp : MooUniformThirdDerivSharpTaylorRemainder) :
    MooUniformQaryMixedPrefixPointwiseTaylorRemainder q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf Ψ M hC3 k hk x
  refine ⟨?_, ?_⟩
  · intro z
    simpa [longCodeMixedPrefixStepGaussianEval, longCodeMixedPrefixStepTaylor2GaussianEval]
      using hsharp
        (Ψ := Ψ) (M := M)
        (x := longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z)
        (δ := longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d ⟨k, hk⟩ h z)
        hC3
  · intro z
    simpa [longCodeMixedPrefixStepDiscreteEval, longCodeMixedPrefixStepTaylor2DiscreteEval]
      using hsharp
        (Ψ := Ψ) (M := M)
        (x := longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z)
        (δ := Complex.re
          (longCodeSmoothedLowDegreeLastCoordBlockC
            (q := q) (R := R) γ d ⟨k, hk⟩ h x))
        hC3

/-- Integrability and the pointwise Taylor-remainder bound give the averaged estimate
`MooUniformQaryMixedPrefixAverageTaylorRemainder`. -/
theorem mooUniformQaryMixedPrefixAverageTaylorRemainder_of_pointwise
    {q : ℕ} [NeZero q]
    (hint : MooUniformQaryMixedPrefixTaylorIntegrable q)
    (hpoint : MooUniformQaryMixedPrefixPointwiseTaylorRemainder q) :
    MooUniformQaryMixedPrefixAverageTaylorRemainder q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf Ψ M hC3
  refine ⟨?_, ?_⟩
  · intro k hk
    calc
      |Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean
            (longCodeCanonicalGaussianDim (q := q) (R := R) d)
            (fun z =>
              longCodeMixedPrefixStepGaussianEval (q := q) (R := R) γ d h
                (k := k) hk Ψ x z -
              longCodeMixedPrefixStepTaylor2GaussianEval (q := q) (R := R) γ d h
                (k := k) hk Ψ x z))|
        ≤
      Probability.avg (fun x : LongCodePoint q R =>
        |Gaussian.gaussianMean
          (longCodeCanonicalGaussianDim (q := q) (R := R) d)
          (fun z =>
            longCodeMixedPrefixStepGaussianEval (q := q) (R := R) γ d h
              (k := k) hk Ψ x z -
            longCodeMixedPrefixStepTaylor2GaussianEval (q := q) (R := R) γ d h
              (k := k) hk Ψ x z)|) := by
          exact Probability.abs_avg_le_avg_abs _
      _ ≤
      Probability.avg (fun x : LongCodePoint q R =>
        M * ((1 : ℝ) / 6) *
          Gaussian.gaussianMean
            (longCodeCanonicalGaussianDim (q := q) (R := R) d)
            (fun z =>
              |longCodeCanonicalGaussianLastCoordBlock
                (q := q) (R := R) d ⟨k, hk⟩ h z| ^ 3)) := by
          refine Probability.avg_le_avg ?_
          intro x
          rcases hint γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ M hC3 k hk x with
            ⟨hGInt, hTGInt, _, _, hBInt⟩
          have hpt := (hpoint γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ M hC3 k hk x).1
          have hscale :
              Gaussian.gaussianMean
                (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (fun z =>
                  M * ((1 : ℝ) / 6) *
                    |longCodeCanonicalGaussianLastCoordBlock
                      (q := q) (R := R) d ⟨k, hk⟩ h z| ^ 3)
              =
              M * ((1 : ℝ) / 6) *
                Gaussian.gaussianMean
                  (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  (fun z =>
                    |longCodeCanonicalGaussianLastCoordBlock
                      (q := q) (R := R) d ⟨k, hk⟩ h z| ^ 3) := by
            unfold Gaussian.gaussianMean _root_.gaussianMean
            rw [show
              (fun z =>
                M * ((1 : ℝ) / 6) *
                  |longCodeCanonicalGaussianLastCoordBlock
                    (q := q) (R := R) d ⟨k, hk⟩ h z| ^ 3)
                =
              (fun z =>
                (|longCodeCanonicalGaussianLastCoordBlock
                  (q := q) (R := R) d ⟨k, hk⟩ h z| ^ 3) *
                    (M * ((1 : ℝ) / 6))) by
                funext z
                ring]
            rw [MeasureTheory.integral_mul_const]
            ring
          rw [← hscale]
          exact abs_gaussianMean_le_gaussianMean_of_pointwise_le
            (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
            (fun z =>
              longCodeMixedPrefixStepGaussianEval (q := q) (R := R) γ d h
                (k := k) hk Ψ x z -
              longCodeMixedPrefixStepTaylor2GaussianEval (q := q) (R := R) γ d h
                (k := k) hk Ψ x z)
            (fun z =>
              M * ((1 : ℝ) / 6) *
                |longCodeCanonicalGaussianLastCoordBlock
                  (q := q) (R := R) d ⟨k, hk⟩ h z| ^ 3)
            hBInt
            hpt
      _ =
      M * ((1 : ℝ) / 6) *
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean
            (longCodeCanonicalGaussianDim (q := q) (R := R) d)
            (fun z =>
              |longCodeCanonicalGaussianLastCoordBlock
                (q := q) (R := R) d ⟨k, hk⟩ h z| ^ 3)) := by
          unfold Probability.avg
          rw [show
            ∑ x : LongCodePoint q R,
                M * ((1 : ℝ) / 6) *
                  Gaussian.gaussianMean
                    (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                    (fun z =>
                      |longCodeCanonicalGaussianLastCoordBlock
                        (q := q) (R := R) d ⟨k, hk⟩ h z| ^ 3)
              =
            (M * ((1 : ℝ) / 6)) *
              ∑ x : LongCodePoint q R,
                Gaussian.gaussianMean
                  (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                  (fun z =>
                    |longCodeCanonicalGaussianLastCoordBlock
                      (q := q) (R := R) d ⟨k, hk⟩ h z| ^ 3) by
            rw [Finset.mul_sum]]
          ring
  · intro k hk
    calc
      |Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean
            (longCodeCanonicalGaussianDim (q := q) (R := R) d)
            (fun z =>
              longCodeMixedPrefixStepDiscreteEval (q := q) (R := R) γ d h
                (k := k) hk Ψ x z -
              longCodeMixedPrefixStepTaylor2DiscreteEval (q := q) (R := R) γ d h
                (k := k) hk Ψ x z))|
        ≤
      Probability.avg (fun x : LongCodePoint q R =>
        |Gaussian.gaussianMean
          (longCodeCanonicalGaussianDim (q := q) (R := R) d)
          (fun z =>
            longCodeMixedPrefixStepDiscreteEval (q := q) (R := R) γ d h
              (k := k) hk Ψ x z -
            longCodeMixedPrefixStepTaylor2DiscreteEval (q := q) (R := R) γ d h
              (k := k) hk Ψ x z)|) := by
          exact Probability.abs_avg_le_avg_abs _
      _ ≤
      Probability.avg (fun x : LongCodePoint q R =>
        M * ((1 : ℝ) / 6) *
          |Complex.re
            (longCodeSmoothedLowDegreeLastCoordBlockC
              (q := q) (R := R) γ d ⟨k, hk⟩ h x)| ^ 3) := by
          refine Probability.avg_le_avg ?_
          intro x
          rcases hint γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ M hC3 k hk x with
            ⟨_, _, hDInt, hTDInt, _⟩
          have hpt := (hpoint γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ M hC3 k hk x).2
          have hsub :
              Gaussian.gaussianMean
                (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (fun z =>
                  longCodeMixedPrefixStepDiscreteEval (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z -
                  longCodeMixedPrefixStepTaylor2DiscreteEval (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z)
              =
              Gaussian.gaussianMean
                (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (fun z =>
                  longCodeMixedPrefixStepDiscreteEval (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z)
              -
              Gaussian.gaussianMean
                (longCodeCanonicalGaussianDim (q := q) (R := R) d)
                (fun z =>
                  longCodeMixedPrefixStepTaylor2DiscreteEval (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z) := by
            exact gaussianMean_sub hDInt hTDInt
          rw [hsub]
          exact abs_gaussianMean_sub_le_of_pointwise_sub_le
            (n := longCodeCanonicalGaussianDim (q := q) (R := R) d)
            (fun z =>
              longCodeMixedPrefixStepDiscreteEval (q := q) (R := R) γ d h
                (k := k) hk Ψ x z)
            (fun z =>
              longCodeMixedPrefixStepTaylor2DiscreteEval (q := q) (R := R) γ d h
                (k := k) hk Ψ x z)
            (M * ((1 : ℝ) / 6) *
              |Complex.re
                (longCodeSmoothedLowDegreeLastCoordBlockC
                  (q := q) (R := R) γ d ⟨k, hk⟩ h x)| ^ 3)
            hDInt hTDInt hpt
      _ =
      M * ((1 : ℝ) / 6) *
        Probability.avg (fun x : LongCodePoint q R =>
          |Complex.re
            (longCodeSmoothedLowDegreeLastCoordBlockC
              (q := q) (R := R) γ d ⟨k, hk⟩ h x)| ^ 3) := by
          unfold Probability.avg
          rw [show
            ∑ x : LongCodePoint q R,
                M * ((1 : ℝ) / 6) *
                  |Complex.re
                    (longCodeSmoothedLowDegreeLastCoordBlockC
                      (q := q) (R := R) γ d ⟨k, hk⟩ h x)| ^ 3
              =
            (M * ((1 : ℝ) / 6)) *
              ∑ x : LongCodePoint q R,
                |Complex.re
                  (longCodeSmoothedLowDegreeLastCoordBlockC
                    (q := q) (R := R) γ d ⟨k, hk⟩ h x)| ^ 3 by
            rw [Finset.mul_sum]]
          ring
      _ =
      M * ((1 : ℝ) / 6) *
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean
            (longCodeCanonicalGaussianDim (q := q) (R := R) d)
            (fun z =>
              |Complex.re
                (longCodeSmoothedLowDegreeLastCoordBlockC
                  (q := q) (R := R) γ d ⟨k, hk⟩ h x)| ^ 3)) := by
          congr 1
          exact (avg_gaussianMean_abs_longCodeSmoothedLowDegreeLastCoordBlockC_pow_three
            (q := q) (R := R) γ d h hk).symm

/-- The Taylor integrability hypothesis implies the averaged Taylor-remainder estimate
`MooUniformQaryMixedPrefixAverageTaylorRemainder`; the pointwise bound is supplied by
`mooUniformThirdDerivSharpTaylorRemainder_theorem`. -/
theorem mooUniformQaryMixedPrefixAverageTaylorRemainder_of_sharpScalar
    {q : ℕ} [NeZero q]
    (hint : MooUniformQaryMixedPrefixTaylorIntegrable q) :
    MooUniformQaryMixedPrefixAverageTaylorRemainder q := by
  apply mooUniformQaryMixedPrefixAverageTaylorRemainder_of_pointwise (q := q) hint
  exact
    mooUniformQaryMixedPrefixPointwiseTaylorRemainder_of_sharpScalar
      (q := q) mooUniformThirdDerivSharpTaylorRemainder_theorem

end

end
end UniqueGames
