import UniqueGames.LongCodeMOO.Boundary

/-!
# Degree selection for the long-code invariance hypothesis

This file reduces the power-law invariance statement `SmoothedInvarianceClipPowerLawQary`
(from `UniqueGames.LongCodeMOO.Boundary`) to a fixed-degree statement, for the analysis of the
`q`-ary long-code test via the Mossel–O'Donnell–Oleszkiewicz (MOO) invariance principle.

* `MooLowDegreeClippedApproxQary` and `MooRawLowDegreeClippedApproxQary` are the fixed-degree
  hypotheses, with errors `A^d τ^(1/3)` and `A^d τ^(1/3) + exp(-γ d)` respectively.
* `mooDegreeToPowerLawQary_of_two_le` and `mooExpDecay_le_powerLaw_of_two_le` show that the
  choice `d = ⌊c log(1/τ) / log q⌋` makes both error terms `O(τ^(c γ / log q))`.
* `smoothedInvarianceClipPowerLawQary_of_rawLowDegreeApprox_of_two_le` combines them, and the
  remaining theorems pass the result on to the soundness statements of `Boundary`.
-/

namespace UniqueGames
section

noncomputable section

/-- Fixed-degree invariance hypothesis for the MOO long-code argument.

There is `A > 1` such that for every degree `d` and every `0 < τ < 1/2`: each `[0, 1]`-valued
`h` on `[q]^R` with mean `1/q` whose degree-`≤ d` influences are at most `τ` has a Gaussian
function `s` whose noise-stability error, squared distance to `[0, 1]` and mean error are all
at most `A^d τ^(1/3)`. This is the expected outcome of bounded-degree invariance, smooth
approximation and truncation at degree `d`.
-/
def MooLowDegreeClippedApproxQary
    (q : ℕ) [NeZero q] (ρ : ℝ) : Prop :=
  ∃ A : ℝ, 1 < A ∧
    ∀ d : ℕ, ∀ τ : ℝ,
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
          |longCodeInner (q := q) (R := R) h
              (longCodeNoise (q := q) (R := R) ρ h) -
              Gaussian.gaussianNoiseStability n ρ s| ≤ A ^ d * τ ^ (1 / 3 : ℝ) ∧
          gaussianMean n (fun x => (Gaussian.distToUnitInterval (s x)) ^ 2)
            ≤ A ^ d * τ ^ (1 / 3 : ℝ) ∧
          |gaussianMean n s - 1 / q| ≤ A ^ d * τ ^ (1 / 3 : ℝ)

/-- Fixed-degree invariance hypothesis with a separate truncation error.

As `MooLowDegreeClippedApproxQary`, but for every `0 < γ < 1` the three errors are bounded by
the sum of

* a bounded-degree invariance / smoothing term `A^d τ^(1/3)`, and
* a truncation tail `exp(-γ d)`.

The theorem `smoothedInvarianceClipPowerLawQary_of_rawLowDegreeApprox_of_two_le` below
shows that this estimate already implies `SmoothedInvarianceClipPowerLawQary`.
-/
def MooRawLowDegreeClippedApproxQary
    (q : ℕ) [NeZero q] (ρ : ℝ) : Prop :=
  ∃ A : ℝ, 1 < A ∧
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
          |longCodeInner (q := q) (R := R) h
              (longCodeNoise (q := q) (R := R) ρ h) -
              Gaussian.gaussianNoiseStability n ρ s|
            ≤ A ^ d * τ ^ (1 / 3 : ℝ) + Real.exp (-γ * d) ∧
          gaussianMean n (fun x => (Gaussian.distToUnitInterval (s x)) ^ 2)
            ≤ A ^ d * τ ^ (1 / 3 : ℝ) + Real.exp (-γ * d) ∧
          |gaussianMean n s - 1 / q|
            ≤ A ^ d * τ ^ (1 / 3 : ℝ) + Real.exp (-γ * d)

/-- Degree-selection inequality: for every `A > 1` there are `c, C > 0` such that, with
`d = ⌊c log(1/τ) / log q⌋`, `A^d τ^(1/3) ≤ C τ^(c γ / log q)` for all `0 < γ < 1` and
`0 < τ < 1/2`. It holds for `q ≥ 2` (`mooDegreeToPowerLawQary_of_two_le`).
-/
def MooDegreeToPowerLawQary
    (q : ℕ) [NeZero q] : Prop :=
  ∀ A : ℝ, 1 < A →
    ∃ c C : ℝ,
      0 < c ∧
      0 < C ∧
      ∀ γ τ : ℝ,
        0 < γ →
        γ < 1 →
        0 < τ →
        τ < 1 / 2 →
        A ^ (Nat.floor (c * Real.log (1 / τ) / Real.log q))
            * τ ^ (1 / 3 : ℝ)
          ≤ C * τ ^ (c * γ / Real.log q)

/-- The fixed-degree hypothesis and the degree-selection inequality imply the power-law
invariance statement. -/
theorem smoothedInvarianceClipPowerLawQary_of_lowDegreeApprox
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (happrox : MooLowDegreeClippedApproxQary q ρ)
    (hdeg : MooDegreeToPowerLawQary q) :
    SmoothedInvarianceClipPowerLawQary q ρ := by
  rcases happrox with ⟨A, hA, happrox⟩
  rcases hdeg A hA with ⟨c, C, hc, hC, hdeg_bound⟩
  refine ⟨c, C, hc, hC, ?_⟩
  intro γ τ hγ0 hγ1 hτ0 hτ1
  let d : ℕ := Nat.floor (c * Real.log (1 / τ) / Real.log q)
  refine ⟨d, ?_⟩
  intro R _ h h0 h1 hmean hinf
  rcases happrox d τ hτ0 hτ1 (R := R) h h0 h1 hmean
      (by intro i; exact hinf i) with
    ⟨n, s, hs_meas, hs_int, hs_sq_int, hstab, hdistsq, hs_mean⟩
  refine ⟨n, s, hs_meas, hs_int, hs_sq_int, ?_, ?_, ?_⟩
  · exact le_trans hstab (hdeg_bound γ τ hγ0 hγ1 hτ0 hτ1)
  · exact le_trans hdistsq (hdeg_bound γ τ hγ0 hγ1 hτ0 hτ1)
  · exact le_trans hs_mean (hdeg_bound γ τ hγ0 hγ1 hτ0 hτ1)

/-- For `q ≥ 2` and `c > 0`, the truncation tail at `d = ⌊c log(1/τ) / log q⌋` satisfies
`exp(-γ d) ≤ e · τ^(c γ / log q)` for `0 < γ < 1`, `0 < τ < 1/2`. -/
theorem mooExpDecay_le_powerLaw_of_two_le
    {q : ℕ} [NeZero q] (hq : 2 ≤ q) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ γ τ : ℝ,
        0 < γ →
        γ < 1 →
        0 < τ →
        τ < 1 / 2 →
        let d : ℕ := Nat.floor (c * Real.log (1 / τ) / Real.log q)
        Real.exp (-γ * d) ≤ C * τ ^ (c * γ / Real.log q) := by
  refine ⟨Real.exp 1, Real.exp_pos 1, ?_⟩
  intro γ τ hγ0 hγ1 hτ0 hτ1 d
  have hτlt1 : τ < 1 := by
    linarith
  have hq_real : (1 : ℝ) < q := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hq)
  have hlogq : 0 < Real.log q := Real.log_pos hq_real
  have hx_nonneg : 0 ≤ c * Real.log (1 / τ) / Real.log q := by
    have hgt : 1 < 1 / τ := by
      exact one_lt_one_div hτ0 hτlt1
    have hloginv : 0 < Real.log (1 / τ) := Real.log_pos hgt
    positivity
  have hfloor_ge : c * Real.log (1 / τ) / Real.log q - 1 ≤ d := by
    have hlt : c * Real.log (1 / τ) / Real.log q < d + 1 := Nat.lt_floor_add_one _
    linarith
  have hbound :
      -γ * d ≤ γ - γ * (c * Real.log (1 / τ) / Real.log q) := by
    nlinarith
  have hexp : Real.exp (-γ * d)
      ≤ Real.exp (γ - γ * (c * Real.log (1 / τ) / Real.log q)) := by
    exact Real.exp_le_exp.mpr hbound
  have hrewrite :
      Real.exp (γ - γ * (c * Real.log (1 / τ) / Real.log q)) =
        Real.exp γ * τ ^ (c * γ / Real.log q) := by
    rw [sub_eq_add_neg, Real.exp_add]
    congr 1
    rw [Real.rpow_def_of_pos hτ0]
    have hlog_inv : Real.log (1 / τ) = -Real.log τ := by
      simp [one_div, Real.log_inv]
    have hEq :
        -(γ * (c * Real.log (1 / τ) / Real.log q)) =
          Real.log τ * (c * γ / Real.log q) := by
      rw [hlog_inv]
      ring
    rw [hEq]
  have hγexp : Real.exp γ ≤ Real.exp 1 := by
    exact Real.exp_le_exp.mpr (le_of_lt hγ1)
  calc
    Real.exp (-γ * d)
      ≤ Real.exp (γ - γ * (c * Real.log (1 / τ) / Real.log q)) := hexp
    _ = Real.exp γ * τ ^ (c * γ / Real.log q) := hrewrite
    _ ≤ Real.exp 1 * τ ^ (c * γ / Real.log q) := by
          gcongr

/-- The degree-selection inequality holds for `q ≥ 2`, with `c = log q / (6 (log A + 1))` and
`C = A`. -/
theorem mooDegreeToPowerLawQary_of_two_le
    {q : ℕ} [NeZero q] (hq : 2 ≤ q) :
    MooDegreeToPowerLawQary q := by
  intro A hA
  let c : ℝ := Real.log q / (6 * (Real.log A + 1))
  refine ⟨c, A, ?_, ?_, ?_⟩
  · have hq_real : (1 : ℝ) < q := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hq)
    have hlogq : 0 < Real.log q := Real.log_pos hq_real
    have hlogA : 0 < Real.log A := Real.log_pos hA
    dsimp [c]
    positivity
  · exact lt_trans zero_lt_one hA
  · intro γ τ hγ0 hγ1 hτ0 hτ1
    have hτlt1 : τ < 1 := by
      linarith
    have hτle1 : τ ≤ 1 := le_of_lt hτlt1
    have hq_real : (1 : ℝ) < q := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hq)
    have hlogq : 0 < Real.log q := Real.log_pos hq_real
    have hApos : 0 < A := lt_trans zero_lt_one hA
    have hlogA : 0 < Real.log A := Real.log_pos hA
    have hc : 0 < c := by
      dsimp [c]
      positivity
    have hx_nonneg : 0 ≤ c * Real.log (1 / τ) / Real.log q := by
      have hgt : 1 < 1 / τ := by
        exact one_lt_one_div hτ0 hτlt1
      have hloginv : 0 < Real.log (1 / τ) := Real.log_pos hgt
      positivity
    have hpow1 :
        A ^ (Nat.floor (c * Real.log (1 / τ) / Real.log q))
          ≤ A ^ (c * Real.log (1 / τ) / Real.log q) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hA) (Nat.floor_le hx_nonneg)
    have hrew :
        A ^ (c * Real.log (1 / τ) / Real.log q) =
          (1 / τ) ^ (c * Real.log A / Real.log q) := by
      rw [Real.rpow_def_of_pos hApos, Real.rpow_def_of_pos (one_div_pos.mpr hτ0)]
      congr 1
      ring
    have hmul :
        A ^ (c * Real.log (1 / τ) / Real.log q) * τ ^ (1 / 3 : ℝ) =
          τ ^ (1 / 3 - c * Real.log A / Real.log q) := by
      rw [hrew, one_div, Real.inv_rpow hτ0.le, ← Real.rpow_neg hτ0.le]
      rw [← Real.rpow_add hτ0]
      ring_nf
    have hcg :
        c * γ / Real.log q ≤ 1 / 3 - c * Real.log A / Real.log q := by
      have h1 : c * γ / Real.log q ≤ c / Real.log q := by
        calc
          c * γ / Real.log q = (c * γ) * (Real.log q)⁻¹ := by ring
          _ ≤ c * (Real.log q)⁻¹ := by
            gcongr
            nlinarith [hc, hγ1]
          _ = c / Real.log q := by ring
      have h2 : c / Real.log q ≤ 1 / 3 - c * Real.log A / Real.log q := by
        dsimp [c]
        field_simp [hlogq.ne']
        nlinarith [hlogA]
      exact le_trans h1 h2
    have hmono :
        τ ^ (1 / 3 - c * Real.log A / Real.log q) ≤
          τ ^ (c * γ / Real.log q) := by
      apply Real.rpow_le_rpow_of_exponent_ge hτ0 hτle1
      exact hcg
    calc
      A ^ (Nat.floor (c * Real.log (1 / τ) / Real.log q)) * τ ^ (1 / 3 : ℝ)
          ≤ A ^ (c * Real.log (1 / τ) / Real.log q) * τ ^ (1 / 3 : ℝ) := by
            gcongr
      _ = τ ^ (1 / 3 - c * Real.log A / Real.log q) := hmul
      _ ≤ τ ^ (c * γ / Real.log q) := hmono
      _ ≤ A * τ ^ (c * γ / Real.log q) := by
            have hA1 : 1 ≤ A := le_of_lt hA
            have hpow_nonneg : 0 ≤ τ ^ (c * γ / Real.log q) := by positivity
            nlinarith

/-- For `q ≥ 2`, the fixed-degree hypothesis with truncation tail implies the power-law
invariance statement. -/
theorem smoothedInvarianceClipPowerLawQary_of_rawLowDegreeApprox_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hraw : MooRawLowDegreeClippedApproxQary q ρ) :
    SmoothedInvarianceClipPowerLawQary q ρ := by
  rcases hraw with ⟨A, hA, hraw⟩
  rcases mooDegreeToPowerLawQary_of_two_le (q := q) hq A hA with
    ⟨c, C1, hc, hC1, hpowA⟩
  rcases mooExpDecay_le_powerLaw_of_two_le (q := q) hq hc with
    ⟨C2, hC2, hexp⟩
  refine ⟨c, C1 + C2, hc, by positivity, ?_⟩
  intro γ τ hγ0 hγ1 hτ0 hτ1
  let d : ℕ := Nat.floor (c * Real.log (1 / τ) / Real.log q)
  refine ⟨d, ?_⟩
  intro R _ h h0 h1 hmean hinf
  rcases hraw γ d τ hγ0 hγ1 hτ0 hτ1 (R := R) h h0 h1 hmean hinf with
    ⟨n, s, hs_meas, hs_int, hs_sq_int, hstab, hdistsq, hs_mean⟩
  have hpowA' : A ^ d * τ ^ (1 / 3 : ℝ) ≤ C1 * τ ^ (c * γ / Real.log q) := by
    simpa [d] using hpowA γ τ hγ0 hγ1 hτ0 hτ1
  have hexp' : Real.exp (-γ * d) ≤ C2 * τ ^ (c * γ / Real.log q) := by
    simpa [d] using hexp γ τ hγ0 hγ1 hτ0 hτ1
  have hsum :
      A ^ d * τ ^ (1 / 3 : ℝ) + Real.exp (-γ * d)
        ≤ (C1 + C2) * τ ^ (c * γ / Real.log q) := by
    nlinarith
  refine ⟨n, s, hs_meas, hs_int, hs_sq_int, ?_, ?_, ?_⟩
  · exact le_trans hstab hsum
  · exact le_trans hdistsq hsum
  · exact le_trans hs_mean hsum

/-- For `q ≥ 2`, the fixed-degree hypothesis implies the power-law invariance statement. -/
theorem smoothedInvarianceClipPowerLawQary_of_lowDegreeApprox_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (happrox : MooLowDegreeClippedApproxQary q ρ) :
    SmoothedInvarianceClipPowerLawQary q ρ := by
  exact smoothedInvarianceClipPowerLawQary_of_lowDegreeApprox
    (q := q) ρ happrox
    (mooDegreeToPowerLawQary_of_two_le (q := q) hq)

/-- Single-function local soundness from the fixed-degree hypothesis (`q ≥ 2`, `0 < ρ < 1`). -/
theorem singleFunctionLocalSoundness_qary_of_lowDegreeApprox_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (happrox : MooLowDegreeClippedApproxQary q ρ) :
    SingleFunctionLocalSoundnessQary q ρ := by
  exact singleFunctionLocalSoundness_qary_of_powerLaw
    (q := q) ρ hq hρ
    (smoothedInvarianceClipPowerLawQary_of_lowDegreeApprox_of_two_le
      (q := q) ρ hq happrox)

/-- Folded partition-family local soundness, with bound `q Γ_ρ(1/q)`, from the fixed-degree
hypothesis. -/
theorem foldedLongCodeLocalSoundness_of_lowDegreeApprox_of_two_le
    {q R : ℕ} [NeZero q] [NeZero R] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (happrox : MooLowDegreeClippedApproxQary q ρ)
    (δ : ℝ) (hδ : 0 < δ) :
      ∃ τ : ℝ, ∃ L : ℕ,
        0 < τ ∧
        LongCodeFoldedLocalSoundness (q := q) (R := R) (ρ := ρ)
          ((q : ℝ) * Gaussian.borelGamma ρ (1 / q)) δ L τ := by
  exact foldedLongCodeLocalSoundness_of_powerLaw
    (q := q) (R := R) ρ hq hρ
    (smoothedInvarianceClipPowerLawQary_of_lowDegreeApprox_of_two_le
      (q := q) ρ hq happrox)
    δ hδ

/-- Single-function local soundness from the fixed-degree hypothesis with truncation tail. -/
theorem singleFunctionLocalSoundness_qary_of_rawLowDegreeApprox_of_two_le
    {q : ℕ} [NeZero q] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hraw : MooRawLowDegreeClippedApproxQary q ρ) :
    SingleFunctionLocalSoundnessQary q ρ := by
  exact singleFunctionLocalSoundness_qary_of_powerLaw
    (q := q) ρ hq hρ
    (smoothedInvarianceClipPowerLawQary_of_rawLowDegreeApprox_of_two_le
      (q := q) ρ hq hraw)

/-- Folded partition-family local soundness, with bound `q Γ_ρ(1/q)`, from the fixed-degree
hypothesis with truncation tail. -/
theorem foldedLongCodeLocalSoundness_of_rawLowDegreeApprox_of_two_le
    {q R : ℕ} [NeZero q] [NeZero R] (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hraw : MooRawLowDegreeClippedApproxQary q ρ)
    (δ : ℝ) (hδ : 0 < δ) :
      ∃ τ : ℝ, ∃ L : ℕ,
        0 < τ ∧
        LongCodeFoldedLocalSoundness (q := q) (R := R) (ρ := ρ)
          ((q : ℝ) * Gaussian.borelGamma ρ (1 / q)) δ L τ := by
  exact foldedLongCodeLocalSoundness_of_powerLaw
    (q := q) (R := R) ρ hq hρ
    (smoothedInvarianceClipPowerLawQary_of_rawLowDegreeApprox_of_two_le
      (q := q) ρ hq hraw)
    δ hδ

/-- Acceptance above `q Γ_ρ(1/q) + δ` at an outer vertex yields a nonempty candidate set of
high-influence coordinates, assuming the fixed-degree hypothesis with truncation tail. -/
theorem longCodeCloudCandidate_nonempty_of_acceptance_gt_of_rawLowDegreeApprox_of_two_le
    {q R D : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D)
    (ρ : ℝ)
    (hq : 2 ≤ q)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hraw : MooRawLowDegreeClippedApproxQary q ρ)
    (δ : ℝ) (hδ : 0 < δ)
    (F : LongCodeProofFamily (q := q) G)
    (hF : ∀ v, LongCodeFolded (F v))
    {u : G.U}
    (hacc :
      ((q : ℝ) * Gaussian.borelGamma ρ (1 / q)) + δ <
        longCodeCloudAcceptance (q := q) G ρ F u) :
    ∃ τ : ℝ, ∃ L : ℕ,
      0 < τ ∧
      (longCodeCandidateSet
        (fun i a =>
          longCodeLowDegreeInfluence (q := q) (R := R) L
            (longCodeCloudFiber (q := q) G F u a) i) τ).Nonempty := by
  exact longCodeCloudCandidate_nonempty_of_acceptance_gt_of_powerLaw
    (q := q) (R := R) G ρ hq hρ
    (smoothedInvarianceClipPowerLawQary_of_rawLowDegreeApprox_of_two_le
      (q := q) ρ hq hraw)
    δ hδ F hF hacc

end

end
end UniqueGames
