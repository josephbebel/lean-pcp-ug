import UniqueGames.LongCodeMOO.Zeta.Reduction

/-!
# From `C^3` invariance to `ζ`-invariance

This file derives the `ζ`-invariance hypothesis `MooBoundedDegreeZetaInvarianceQary` from a
bounded-degree invariance principle for test functions with bounded third derivative
(`MooBoundedDegreeC3InvarianceQary`), together with a smooth family `ζ_λ` approximating
`dist(·, [0, 1])²` (`MooZetaSmoothApproximationC3Family`). The class of test functions is a
parameter `C3Bound`, so the passage

`C^3 invariance + smooth ζ approximation → ζ-invariance → MooRawLowDegreeClippedApproxQary`

is purely deterministic. `UniqueGames.LongCodeMOO.Analytic.C3Concrete` instantiates `C3Bound`
with `MooUniformThirdDerivBound`.
-/

namespace UniqueGames
section

noncomputable section

/-- Bounded-degree, low-influence invariance principle for a class `C3Bound` of test functions.

There are `K > 0` and `η > 1` such that for all `0 < γ < 1`, degrees `d` and `0 < τ < 1/2`,
every `[0, 1]`-valued `h` on `[q]^R` with mean `1/q` and degree-`≤ d` influences at most `τ` has
a measurable Gaussian function `s` with

* `|E[s] - 1/q|` and `|⟨h, T_ρ h⟩ - S_ρ(s)|` at most `K d η^d τ^(1/2)`, and
* for every `Ψ` with `C3Bound Ψ M`, `|E[Ψ(h_{γ,d})] - E[Ψ(s)]| ≤ K M d η^d τ^(1/2)`, where
  `h_{γ,d} = longCodeSmoothedLowDegreePart γ d h`. -/
def MooBoundedDegreeC3InvarianceQary
    (C3Bound : (ℝ → ℝ) → ℝ → Prop)
    (q : ℕ) [NeZero q] (ρ : ℝ) : Prop :=
  ∃ K η : ℝ, 0 < K ∧ 1 < η ∧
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
        ∃ n : ℕ, ∃ s : (Fin n → ℝ) → ℝ,
          Measurable s ∧
          MeasureTheory.Integrable
            (fun x => s x - Gaussian.clampFunction s x)
            (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) ∧
          MeasureTheory.Integrable
            (fun x => (s x - Gaussian.clampFunction s x) ^ 2)
            (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) ∧
          |gaussianMean n s - 1 / q|
            ≤ K * d * η ^ d * τ ^ (1 / 2 : ℝ) ∧
          |longCodeInner (q := q) (R := R) h
              (longCodeNoise (q := q) (R := R) ρ h) -
              Gaussian.gaussianNoiseStability n ρ s|
            ≤ K * d * η ^ d * τ ^ (1 / 2 : ℝ) ∧
          ∀ Ψ : ℝ → ℝ, ∀ M : ℝ,
            C3Bound Ψ M →
            |Probability.avg (fun x : LongCodePoint q R =>
                Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) -
                gaussianMean n (fun z => Ψ (s z))|
              ≤
            K * M * d * η ^ d * τ ^ (1 / 2 : ℝ)

/-- A smooth approximation family `ζ_λ` for `dist(·, [0, 1])²`, compatible with `C3Bound`:
there is `B > 0` such that each `ζ_λ` is measurable and, for `λ > 0`,
`|dist(t, [0, 1])² - ζ_λ(t)| ≤ 2 λ²` for all `t` and `C3Bound ζ_λ (B / λ)`. -/
def MooZetaSmoothApproximationC3Family
    (C3Bound : (ℝ → ℝ) → ℝ → Prop)
    (zetaSmooth : ℝ → ℝ → ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧
    (∀ lam : ℝ, Measurable (zetaSmooth lam)) ∧
    (∀ lam : ℝ, 0 < lam →
      ∀ t : ℝ,
        |(Gaussian.distToUnitInterval t) ^ 2 - zetaSmooth lam t| ≤ 2 * lam ^ 2) ∧
    (∀ lam : ℝ, 0 < lam →
      C3Bound (zetaSmooth lam) (B / lam))

/-- `C^3` invariance and a compatible smooth `ζ` family give `ζ`-invariance, with constant
`K · max B 1`. -/
theorem mooBoundedDegreeZetaInvarianceQary_of_c3Invariance
    (C3Bound : (ℝ → ℝ) → ℝ → Prop)
    {q : ℕ} [NeZero q] (ρ : ℝ) (zetaSmooth : ℝ → ℝ → ℝ)
    (hζ : MooZetaSmoothApproximationC3Family C3Bound zetaSmooth)
    (hc3 : MooBoundedDegreeC3InvarianceQary C3Bound q ρ) :
    MooBoundedDegreeZetaInvarianceQary q ρ zetaSmooth := by
  rcases hζ with ⟨B, hB0, hζmeas, hζapprox, hζc3⟩
  rcases hc3 with ⟨K, η, hK0, hη1, hc3⟩
  have hmax0 : 0 < max B 1 := by
    exact lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hKscale : K ≤ K * max B 1 := by
    nlinarith [hK0, le_max_right B 1]
  have hKBscale : K * B ≤ K * max B 1 := by
    nlinarith [hK0, le_max_left B 1]
  refine ⟨K * max B 1, η, mul_pos hK0 hmax0, hη1, ?_⟩
  intro γ d τ hγ0 hγ1 hτ0 hτ1 R _ h hh0 hh1 hmean hinf
  rcases hc3 γ d τ hγ0 hγ1 hτ0 hτ1 (R := R) h hh0 hh1 hmean hinf with
    ⟨n, s, hs_meas, hs_int, hs_sq_int, hs_mean, hstab, hΨ⟩
  have hfac_nonneg : 0 ≤ (d : ℝ) * η ^ d * τ ^ (1 / 2 : ℝ) := by
    positivity
  have hfac_div_nonneg :
      0 ≤ ((d : ℝ) * η ^ d * τ ^ (1 / 2 : ℝ)) / (1 : ℝ) := by
    positivity
  have hstab' :
      |longCodeInner (q := q) (R := R) h
          (longCodeNoise (q := q) (R := R) ρ h) -
          Gaussian.gaussianNoiseStability n ρ s|
        ≤ (K * max B 1) * d * η ^ d * τ ^ (1 / 2 : ℝ) := by
    calc
      |longCodeInner (q := q) (R := R) h
          (longCodeNoise (q := q) (R := R) ρ h) -
          Gaussian.gaussianNoiseStability n ρ s|
        ≤ K * d * η ^ d * τ ^ (1 / 2 : ℝ) := hstab
      _ ≤ (K * max B 1) * d * η ^ d * τ ^ (1 / 2 : ℝ) := by
        nlinarith [hKscale, hfac_nonneg]
  have hs_mean' :
      |gaussianMean n s - 1 / q|
        ≤ (K * max B 1) * d * η ^ d * τ ^ (1 / 2 : ℝ) := by
    calc
      |gaussianMean n s - 1 / q|
        ≤ K * d * η ^ d * τ ^ (1 / 2 : ℝ) := hs_mean
      _ ≤ (K * max B 1) * d * η ^ d * τ ^ (1 / 2 : ℝ) := by
        nlinarith [hKscale, hfac_nonneg]
  refine ⟨n, s, hs_meas, hs_int, hs_sq_int, hstab', hs_mean', ?_⟩
  intro lam hlam0
  have hfac_lam_nonneg :
      0 ≤ ((d : ℝ) * η ^ d * τ ^ (1 / 2 : ℝ)) / lam := by
    positivity
  calc
    |Probability.avg (fun x : LongCodePoint q R =>
        zetaSmooth lam
          (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) -
        gaussianMean n (fun z => zetaSmooth lam (s z))|
      ≤ K * (B / lam) * d * η ^ d * τ ^ (1 / 2 : ℝ) :=
        hΨ (zetaSmooth lam) (B / lam) (hζc3 lam hlam0)
    _ = (K * B) * (((d : ℝ) * η ^ d * τ ^ (1 / 2 : ℝ)) / lam) := by
          field_simp [hlam0.ne']
    _ ≤ (K * max B 1) * (((d : ℝ) * η ^ d * τ ^ (1 / 2 : ℝ)) / lam) := by
          nlinarith [hKBscale, hfac_lam_nonneg]
    _ = (K * max B 1) * d * η ^ d * τ ^ (1 / 2 : ℝ) / lam := by
          field_simp [hlam0.ne']

/-- `C^3` invariance and a compatible smooth `ζ` family give the fixed-degree hypothesis with
truncation tail, `MooRawLowDegreeClippedApproxQary`. -/
theorem mooRawLowDegreeClippedApproxQary_of_c3Invariance
    (C3Bound : (ℝ → ℝ) → ℝ → Prop)
    {q : ℕ} [NeZero q] (ρ : ℝ) (zetaSmooth : ℝ → ℝ → ℝ)
    (hζ : MooZetaSmoothApproximationC3Family C3Bound zetaSmooth)
    (hc3 : MooBoundedDegreeC3InvarianceQary C3Bound q ρ) :
    MooRawLowDegreeClippedApproxQary q ρ := by
  exact mooRawLowDegreeClippedApproxQary_of_zetaInvariance
    (q := q) ρ zetaSmooth
    (by
      rcases hζ with ⟨B, hB0, hζmeas, hζapprox, hζc3⟩
      exact ⟨B, hB0, hζmeas, hζapprox⟩)
    (mooBoundedDegreeZetaInvarianceQary_of_c3Invariance
      C3Bound (q := q) ρ zetaSmooth hζ hc3)

/-- Single-function local soundness from `C^3` invariance and a compatible smooth `ζ` family. -/
theorem singleFunctionLocalSoundness_qary_of_c3Invariance_of_two_le
    (C3Bound : (ℝ → ℝ) → ℝ → Prop)
    {q : ℕ} [NeZero q] (ρ : ℝ) (zetaSmooth : ℝ → ℝ → ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hζ : MooZetaSmoothApproximationC3Family C3Bound zetaSmooth)
    (hc3 : MooBoundedDegreeC3InvarianceQary C3Bound q ρ) :
    SingleFunctionLocalSoundnessQary q ρ := by
  exact singleFunctionLocalSoundness_qary_of_rawLowDegreeApprox_of_two_le
    (q := q) ρ hq hρ
    (mooRawLowDegreeClippedApproxQary_of_c3Invariance C3Bound (q := q) ρ zetaSmooth hζ hc3)

/-- Folded partition-family local soundness, with bound `q Γ_ρ(1/q)`, from `C^3` invariance and
a compatible smooth `ζ` family. -/
theorem foldedLongCodeLocalSoundness_of_c3Invariance_of_two_le
    (C3Bound : (ℝ → ℝ) → ℝ → Prop)
    {q R : ℕ} [NeZero q] [NeZero R] (ρ : ℝ) (zetaSmooth : ℝ → ℝ → ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hζ : MooZetaSmoothApproximationC3Family C3Bound zetaSmooth)
    (hc3 : MooBoundedDegreeC3InvarianceQary C3Bound q ρ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ τ : ℝ, ∃ L : ℕ,
      0 < τ ∧
      LongCodeFoldedLocalSoundness (q := q) (R := R) (ρ := ρ)
        ((q : ℝ) * Gaussian.borelGamma ρ (1 / q)) δ L τ := by
  exact foldedLongCodeLocalSoundness_of_rawLowDegreeApprox_of_two_le
    (q := q) (R := R) ρ hq hρ
    (mooRawLowDegreeClippedApproxQary_of_c3Invariance C3Bound (q := q) ρ zetaSmooth hζ hc3)
    δ hδ
