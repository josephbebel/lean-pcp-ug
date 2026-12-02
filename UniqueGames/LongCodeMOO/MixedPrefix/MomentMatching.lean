import UniqueGames.LongCodeMOO.MixedPrefix.Taylor.Matching

/-!
# Linear and quadratic moment matching for the mixed-prefix step

At each step of the mixed-prefix chain used in the Mossel–O'Donnell–Oleszkiewicz (MOO)
invariance argument, the second-order Taylor expansions of `Ψ(base + block)` around the step
base, for the discrete and the Gaussian block, differ only in their linear terms
`Ψ'(base) · block` and their quadratic terms `(Ψ''(base)/2) · block²`. This file states the
matching of the averaged linear terms and of the averaged quadratic terms separately, and proves
that together with the integrability hypothesis
`MooUniformQaryMixedPrefixLinearQuadraticIntegrable` they give the second-order matching
statement `MooUniformQaryMixedPrefixSecondOrderMatch`.
-/

namespace UniqueGames
section

noncomputable section

/-- Gaussian linear term of the step-`k` Taylor expansion: `Ψ'(base) · Q_k`, with `Q_k` the
Gaussian last-coordinate block at `k`. -/
def longCodeMixedPrefixStepLinearGaussian
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) : ℝ :=
  deriv Ψ (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) *
    longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d ⟨k, hk⟩ h z

/-- Discrete linear term of the step-`k` Taylor expansion: `Ψ'(base)` times the smoothed
discrete last-coordinate block at `k`. -/
def longCodeMixedPrefixStepLinearDiscrete
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) : ℝ :=
  deriv Ψ (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) *
    Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC
      (q := q) (R := R) γ d ⟨k, hk⟩ h x)

/-- Gaussian quadratic term of the step-`k` Taylor expansion: `(Ψ''(base)/2) · Q_k²`. -/
def longCodeMixedPrefixStepQuadraticGaussian
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) : ℝ :=
  (iteratedDeriv 2 Ψ (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2) *
    (longCodeCanonicalGaussianLastCoordBlock (q := q) (R := R) d ⟨k, hk⟩ h z) ^ 2

/-- Discrete quadratic term of the step-`k` Taylor expansion: `(Ψ''(base)/2)` times the square
of the smoothed discrete last-coordinate block at `k`. -/
def longCodeMixedPrefixStepQuadraticDiscrete
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    {k : ℕ} (hk : k < R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (z : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) → ℝ) : ℝ :=
  (iteratedDeriv 2 Ψ (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z) / 2) *
    (Complex.re (longCodeSmoothedLowDegreeLastCoordBlockC
      (q := q) (R := R) γ d ⟨k, hk⟩ h x)) ^ 2

/-- Linear-term matching for the mixed-prefix step: for all admissible parameters and `h` (as in
`MooUniformQaryMixedPrefixStepBound`), every `Ψ` and every step `k < R`, the averaged Gaussian
and discrete linear terms are equal. -/
def MooUniformQaryMixedPrefixLinearMatch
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
                longCodeMixedPrefixStepLinearGaussian (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z))
            =
          Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean
              (longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (fun z =>
                longCodeMixedPrefixStepLinearDiscrete (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z))

/-- Quadratic-term matching for the mixed-prefix step: for all admissible parameters and `h`,
every `Ψ` and every step `k < R`, the averaged Gaussian and discrete quadratic terms are equal.
-/
def MooUniformQaryMixedPrefixQuadraticMatch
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
                longCodeMixedPrefixStepQuadraticGaussian (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z))
            =
          Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean
              (longCodeCanonicalGaussianDim (q := q) (R := R) d)
              (fun z =>
                longCodeMixedPrefixStepQuadraticDiscrete (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z))

/-- Integrability hypothesis for splitting the Gaussian mean of the second-order Taylor
polynomial: for all admissible parameters and `h`, every `Ψ`, every step `k < R` and every
discrete point `x`, the Gaussian and discrete Taylor-2 evaluations and the four linear and
quadratic terms are integrable in the Gaussian variables.

The matching statements alone do not justify splitting the Gaussian mean of the Taylor
polynomial into its pieces; this hypothesis does. It is quantified over all `Ψ : ℝ → ℝ`
without any measurability or growth assumption on `Ψ`, so as stated it fails, for example for
`Ψ t = exp (t ^ 4)`, at any step whose base is a nonconstant function of the Gaussian
variables. -/
def MooUniformQaryMixedPrefixLinearQuadraticIntegrable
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
          ∀ x : LongCodePoint q R,
            MeasureTheory.Integrable
              (fun z =>
                longCodeMixedPrefixStepTaylor2GaussianEval (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z)
              (MeasureTheory.Measure.pi
                (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
                ProbabilityTheory.gaussianReal 0 1)) ∧
            MeasureTheory.Integrable
              (fun z =>
                longCodeMixedPrefixStepTaylor2DiscreteEval (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z)
              (MeasureTheory.Measure.pi
                (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
                ProbabilityTheory.gaussianReal 0 1)) ∧
            MeasureTheory.Integrable
              (fun z =>
                longCodeMixedPrefixStepLinearGaussian (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z)
              (MeasureTheory.Measure.pi
                (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
                ProbabilityTheory.gaussianReal 0 1)) ∧
            MeasureTheory.Integrable
              (fun z =>
                longCodeMixedPrefixStepLinearDiscrete (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z)
              (MeasureTheory.Measure.pi
                (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
                ProbabilityTheory.gaussianReal 0 1)) ∧
            MeasureTheory.Integrable
              (fun z =>
                longCodeMixedPrefixStepQuadraticGaussian (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z)
              (MeasureTheory.Measure.pi
                (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
                ProbabilityTheory.gaussianReal 0 1)) ∧
            MeasureTheory.Integrable
              (fun z =>
                longCodeMixedPrefixStepQuadraticDiscrete (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z)
              (MeasureTheory.Measure.pi
                (fun _ : Fin (longCodeCanonicalGaussianDim (q := q) (R := R) d) =>
                ProbabilityTheory.gaussianReal 0 1))

/-- Linear and quadratic matching, with the integrability hypothesis, give second-order
matching `MooUniformQaryMixedPrefixSecondOrderMatch`. -/
theorem mooUniformQaryMixedPrefixSecondOrderMatch_of_linearQuadratic
    {q : ℕ} [NeZero q]
    (hLQint : MooUniformQaryMixedPrefixLinearQuadraticIntegrable q)
    (hlin : MooUniformQaryMixedPrefixLinearMatch q)
    (hquad : MooUniformQaryMixedPrefixQuadraticMatch q) :
    MooUniformQaryMixedPrefixSecondOrderMatch q := by
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf Ψ k hk
  have hlin' := hlin γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ k hk
  have hquad' := hquad γ d τ hγ0 hγ1 hτ0 hτ1 h hh0 hh1 hmean hinf Ψ k hk
  let n := longCodeCanonicalGaussianDim (q := q) (R := R) d
  let AG :=
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean n
        (fun z =>
          longCodeMixedPrefixStepTaylor2GaussianEval (q := q) (R := R) γ d h
            (k := k) hk Ψ x z))
  let AD :=
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean n
        (fun z =>
          longCodeMixedPrefixStepTaylor2DiscreteEval (q := q) (R := R) γ d h
            (k := k) hk Ψ x z))
  let LG :=
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean n
        (fun z =>
          longCodeMixedPrefixStepLinearGaussian (q := q) (R := R) γ d h
            (k := k) hk Ψ x z))
  let LD :=
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean n
        (fun z =>
          longCodeMixedPrefixStepLinearDiscrete (q := q) (R := R) γ d h
            (k := k) hk Ψ x z))
  let QG :=
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean n
        (fun z =>
          longCodeMixedPrefixStepQuadraticGaussian (q := q) (R := R) γ d h
            (k := k) hk Ψ x z))
  let QD :=
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean n
        (fun z =>
          longCodeMixedPrefixStepQuadraticDiscrete (q := q) (R := R) γ d h
            (k := k) hk Ψ x z))
  have havg_core :
      AG - LG - QG = AD - LD - QD := by
    have hfun :
        (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean n
            (fun z =>
              longCodeMixedPrefixStepTaylor2GaussianEval (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z) -
          Gaussian.gaussianMean n
            (fun z =>
              longCodeMixedPrefixStepLinearGaussian (q := q) (R := R) γ d h
                (k := k) hk Ψ x z) -
          Gaussian.gaussianMean n
            (fun z =>
              longCodeMixedPrefixStepQuadraticGaussian (q := q) (R := R) γ d h
                (k := k) hk Ψ x z))
          =
        (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean n
            (fun z =>
              longCodeMixedPrefixStepTaylor2DiscreteEval (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z) -
          Gaussian.gaussianMean n
            (fun z =>
              longCodeMixedPrefixStepLinearDiscrete (q := q) (R := R) γ d h
                (k := k) hk Ψ x z) -
          Gaussian.gaussianMean n
            (fun z =>
              longCodeMixedPrefixStepQuadraticDiscrete (q := q) (R := R) γ d h
                (k := k) hk Ψ x z)) := by
      funext x
      rcases hLQint γ d τ hγ0 hγ1 hτ0 hτ1 (R := R) h hh0 hh1 hmean hinf Ψ k hk x with
        ⟨hTG_int, hTD_int, hLG_int, hLD_int, hQG_int, hQD_int⟩
      have hG :
          Gaussian.gaussianMean n
              (fun z =>
                longCodeMixedPrefixStepTaylor2GaussianEval (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z) -
            Gaussian.gaussianMean n
              (fun z =>
                longCodeMixedPrefixStepLinearGaussian (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z) -
            Gaussian.gaussianMean n
              (fun z =>
                longCodeMixedPrefixStepQuadraticGaussian (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z)
            =
          Gaussian.gaussianMean n
            (fun z => Ψ (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z)) := by
        calc
          Gaussian.gaussianMean n
              (fun z =>
                longCodeMixedPrefixStepTaylor2GaussianEval (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z) -
            Gaussian.gaussianMean n
              (fun z =>
                longCodeMixedPrefixStepLinearGaussian (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z) -
            Gaussian.gaussianMean n
              (fun z =>
                longCodeMixedPrefixStepQuadraticGaussian (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z)
              =
            Gaussian.gaussianMean n
              (fun z =>
                longCodeMixedPrefixStepTaylor2GaussianEval (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z -
                  longCodeMixedPrefixStepLinearGaussian (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z -
                  longCodeMixedPrefixStepQuadraticGaussian (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z) := by
                have hTLG_int :
                    MeasureTheory.Integrable
                      (fun z =>
                        longCodeMixedPrefixStepTaylor2GaussianEval (q := q) (R := R)
                            γ d h (k := k) hk Ψ x z -
                          longCodeMixedPrefixStepLinearGaussian (q := q) (R := R)
                            γ d h (k := k) hk Ψ x z)
                      (MeasureTheory.Measure.pi
                        (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
                  change MeasureTheory.Integrable
                    ((fun z =>
                        longCodeMixedPrefixStepTaylor2GaussianEval (q := q) (R := R)
                          γ d h (k := k) hk Ψ x z) -
                      fun z =>
                        longCodeMixedPrefixStepLinearGaussian (q := q) (R := R)
                          γ d h (k := k) hk Ψ x z)
                    (MeasureTheory.Measure.pi
                      (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
                  exact hTG_int.sub hLG_int
                rw [← gaussianMean_sub hTG_int hLG_int]
                rw [← gaussianMean_sub hTLG_int hQG_int]
          _ =
            Gaussian.gaussianMean n
              (fun z => Ψ (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z)) := by
                apply Gaussian.gaussianMean_eq_of_pointwise
                intro z
                simp [longCodeMixedPrefixStepTaylor2GaussianEval,
                  longCodeMixedPrefixStepLinearGaussian,
                  longCodeMixedPrefixStepQuadraticGaussian, sub_eq_add_neg, add_assoc]
      have hD :
          Gaussian.gaussianMean n
              (fun z =>
                longCodeMixedPrefixStepTaylor2DiscreteEval (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z) -
            Gaussian.gaussianMean n
              (fun z =>
                longCodeMixedPrefixStepLinearDiscrete (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z) -
            Gaussian.gaussianMean n
              (fun z =>
                longCodeMixedPrefixStepQuadraticDiscrete (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z)
            =
          Gaussian.gaussianMean n
            (fun z => Ψ (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z)) := by
        calc
          Gaussian.gaussianMean n
              (fun z =>
                longCodeMixedPrefixStepTaylor2DiscreteEval (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z) -
            Gaussian.gaussianMean n
              (fun z =>
                longCodeMixedPrefixStepLinearDiscrete (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z) -
            Gaussian.gaussianMean n
              (fun z =>
                longCodeMixedPrefixStepQuadraticDiscrete (q := q) (R := R) γ d h
                  (k := k) hk Ψ x z)
              =
            Gaussian.gaussianMean n
              (fun z =>
                longCodeMixedPrefixStepTaylor2DiscreteEval (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z -
                  longCodeMixedPrefixStepLinearDiscrete (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z -
                  longCodeMixedPrefixStepQuadraticDiscrete (q := q) (R := R) γ d h
                    (k := k) hk Ψ x z) := by
                have hTLD_int :
                    MeasureTheory.Integrable
                      (fun z =>
                        longCodeMixedPrefixStepTaylor2DiscreteEval (q := q) (R := R)
                            γ d h (k := k) hk Ψ x z -
                          longCodeMixedPrefixStepLinearDiscrete (q := q) (R := R)
                            γ d h (k := k) hk Ψ x z)
                      (MeasureTheory.Measure.pi
                        (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) := by
                  change MeasureTheory.Integrable
                    ((fun z =>
                        longCodeMixedPrefixStepTaylor2DiscreteEval (q := q) (R := R)
                          γ d h (k := k) hk Ψ x z) -
                      fun z =>
                        longCodeMixedPrefixStepLinearDiscrete (q := q) (R := R)
                          γ d h (k := k) hk Ψ x z)
                    (MeasureTheory.Measure.pi
                      (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
                  exact hTD_int.sub hLD_int
                rw [← gaussianMean_sub hTD_int hLD_int]
                rw [← gaussianMean_sub hTLD_int hQD_int]
          _ =
            Gaussian.gaussianMean n
              (fun z => Ψ (longCodeMixedPrefixStepBase (q := q) (R := R) γ d h hk x z)) := by
                apply Gaussian.gaussianMean_eq_of_pointwise
                intro z
                simp [longCodeMixedPrefixStepTaylor2DiscreteEval,
                  longCodeMixedPrefixStepLinearDiscrete,
                  longCodeMixedPrefixStepQuadraticDiscrete, sub_eq_add_neg, add_assoc]
      exact hG.trans hD.symm
    have havg := congrArg Probability.avg hfun
    rw [Probability.avg_sub, Probability.avg_sub, Probability.avg_sub, Probability.avg_sub] at havg
    simpa [AG, AD, LG, LD, QG, QD, sub_eq_add_neg, add_assoc] using havg
  linarith [havg_core, hlin', hquad']

end

end
end UniqueGames
