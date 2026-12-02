import Gaussian.RobustBorell.TimeReversal.NormNoiseSens.Plackett

/-!
# Parallel halfspaces: crossflow as a bivariate Gaussian rectangle

For parallel halfspaces `B = {⟨a,x⟩ ≥ b}` and `B' = {⟨a,x⟩ ≥ c}` in `ℝⁿ`, the crossflow
`E[1_B(X) · P_t 1_{B'}(X)]` equals the bivariate Gaussian quadrant probability
`P[U ≥ b/σ, V ≥ c/σ]` at correlation `e^{-t}`, where `σ² = ∑ i, (a i)²`. The difference form at
times `t` and `t + s` is the identity used in the norm/noise-sensitivity lemma of Mossel–Neeman.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

namespace NormNoiseSensPaper

/-- The correlated expectation `E_ρ[1_{⟨a,X⟩ ≥ b} · 1_{⟨a,Y⟩ ≥ c}]` is the bivariate Gaussian
quadrant probability `P[U ≥ b/σ, V ≥ c/σ]` at correlation `ρ`, where `σ² = ∑ i, (a i)²`. -/
theorem gaussianExpectation_linearForm_halfspaces_eq_bivariateGaussian_real_Ici_prod_Ici
    (a : Fin n → ℝ) (b c ρ : ℝ) (hσ_pos : 0 < ∑ i : Fin n, (a i) ^ 2) :
    gaussianExpectation (n := n) ρ (fun x y : Rn(n) =>
        gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b} x *
          gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ c} y) =
      (bivariateGaussian ρ).real (Set.Ici
        (b / Real.sqrt (∑ i : Fin n, (a i) ^ 2),
          c / Real.sqrt (∑ i : Fin n, (a i) ^ 2))) := by
  classical
  let μn : MeasureTheory.Measure (Fin n → ℝ × ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  let σ : ℝ := Real.sqrt (∑ i : Fin n, (a i) ^ 2)
  -- The same `Lσ` as in `bivariateGaussian_linearForm_map`, so that `hmap` applies directly.
  let Lσ : (Fin n → ℝ × ℝ) → ℝ × ℝ := fun xy =>
    (∑ i : Fin n, a i * (xy i).1 / σ, ∑ i : Fin n, a i * (xy i).2 / σ)
  let L₁ : (Fin n → ℝ × ℝ) → ℝ := fun xy => ∑ i : Fin n, a i * (xy i).1
  let L₂ : (Fin n → ℝ × ℝ) → ℝ := fun xy => ∑ i : Fin n, a i * (xy i).2

  have hσ : 0 < σ := by
    simpa [σ] using Real.sqrt_pos.2 hσ_pos

  -- Map identity: `(L₁/σ, L₂/σ)_* μn = bivariateGaussian ρ`.
  have hmap : Measure.map Lσ μn = bivariateGaussian ρ := by
    simpa [μn, σ, Lσ] using
      (bivariateGaussian_linearForm_map (n := n) (a := a) (ρ := ρ) hσ_pos)

  have hS_meas :
      MeasurableSet (Set.Ici (b / σ, c / σ) : Set (ℝ × ℝ)) :=
    measurableSet_Ici

  -- Rewrite the integrand as the indicator of the preimage rectangle under `Lσ`.
  have hpoint :
      (fun xy : Fin n → ℝ × ℝ =>
          (fun x y : Rn(n) =>
              gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b} x *
                gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ c} y)
            (fun i => (xy i).1) (fun i => (xy i).2)) =
        (Set.Ici (b / σ, c / σ) : Set (ℝ × ℝ)).indicator (fun _ => (1 : ℝ)) ∘ Lσ := by
    funext xy
    by_cases hb : (∑ i : Fin n, a i * (xy i).1 ≥ b)
    · by_cases hc : (∑ i : Fin n, a i * (xy i).2 ≥ c)
      · have hb' : L₁ xy / σ ≥ b / σ := by
          exact (div_le_div_iff_of_pos_right hσ).2 (by simpa [L₁] using hb)
        have hc' : L₂ xy / σ ≥ c / σ := by
          exact (div_le_div_iff_of_pos_right hσ).2 (by simpa [L₂] using hc)
        have hmem : Lσ xy ∈ (Set.Ici (b / σ, c / σ) : Set (ℝ × ℝ)) := by
          have h1 : (∑ i : Fin n, a i * (xy i).1 / σ) = L₁ xy / σ := by
            simpa [L₁, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
              (Finset.sum_div (s := Finset.univ) (f := fun i : Fin n => a i * (xy i).1) (a := σ)).symm
          have h2 : (∑ i : Fin n, a i * (xy i).2 / σ) = L₂ xy / σ := by
            simpa [L₂, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
              (Finset.sum_div (s := Finset.univ) (f := fun i : Fin n => a i * (xy i).2) (a := σ)).symm
          simp [Lσ, h1, h2, hb', hc']
        simp [gaussianIndicator, setIndicator', hb, hc, Set.indicator_of_mem hmem]
      · have hc' : ¬L₂ xy / σ ≥ c / σ := by
          intro hge
          have : ∑ i : Fin n, a i * (xy i).2 ≥ c :=
            (div_le_div_iff_of_pos_right hσ).1 (by simpa [L₂, ge_iff_le] using hge)
          exact hc this
        have hmem : Lσ xy ∉ (Set.Ici (b / σ, c / σ) : Set (ℝ × ℝ)) := by
          have h2 : ¬(∑ i : Fin n, a i * (xy i).2 / σ) ≥ c / σ := by
            have h2' : (∑ i : Fin n, a i * (xy i).2 / σ) = L₂ xy / σ := by
              simpa [L₂, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
                (Finset.sum_div (s := Finset.univ) (f := fun i : Fin n => a i * (xy i).2) (a := σ)).symm
            simpa [h2'] using hc'
          intro hmem
          exact h2 hmem.2
        simp [gaussianIndicator, setIndicator', hb, hc, Set.indicator_of_notMem hmem]
    · have hb' : ¬L₁ xy / σ ≥ b / σ := by
        intro hge
        have : ∑ i : Fin n, a i * (xy i).1 ≥ b :=
          (div_le_div_iff_of_pos_right hσ).1 (by simpa [L₁, ge_iff_le] using hge)
        exact hb this
      have hmem : Lσ xy ∉ (Set.Ici (b / σ, c / σ) : Set (ℝ × ℝ)) := by
        have h1 : ¬(∑ i : Fin n, a i * (xy i).1 / σ) ≥ b / σ := by
          have h1' : (∑ i : Fin n, a i * (xy i).1 / σ) = L₁ xy / σ := by
            simpa [L₁, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
              (Finset.sum_div (s := Finset.univ) (f := fun i : Fin n => a i * (xy i).1) (a := σ)).symm
          simpa [h1'] using hb'
        intro hmem
        exact h1 hmem.1
      simp [gaussianIndicator, setIndicator', hb, Set.indicator_of_notMem hmem]

  -- Evaluate the expectation as the rectangle measure using `integral_indicator_one`,
  -- then push forward along `Lσ` using `hmap`.
  have hmeas_Lσ : Measurable Lσ := by
    have h1 : Measurable fun xy : Fin n → ℝ × ℝ => ∑ i : Fin n, a i * (xy i).1 / σ := by
      classical
      refine Finset.measurable_sum _ (fun i _ => ?_)
      exact (measurable_const.mul (measurable_fst.comp (measurable_pi_apply i))).div_const σ
    have h2 : Measurable fun xy : Fin n → ℝ × ℝ => ∑ i : Fin n, a i * (xy i).2 / σ := by
      classical
      refine Finset.measurable_sum _ (fun i _ => ?_)
      exact (measurable_const.mul (measurable_snd.comp (measurable_pi_apply i))).div_const σ
    exact Measurable.prodMk h1 h2
  let S : Set (ℝ × ℝ) := Set.Ici (b / σ, c / σ)
  have hS_meas' : MeasurableSet S := by simp [S]
  let Spre : Set (Fin n → ℝ × ℝ) := Lσ ⁻¹' S
  have hSpre_meas : MeasurableSet Spre := by
    simpa [Spre] using (hS_meas'.preimage hmeas_Lσ)

  have hind :
      (fun xy : Fin n → ℝ × ℝ =>
          (fun x y : Rn(n) =>
              gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b} x *
                gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ c} y)
            (fun i => (xy i).1) (fun i => (xy i).2)) =
        Spre.indicator (1 : (Fin n → ℝ × ℝ) → ℝ) := by
    funext xy
    have hptxy :
        (fun x y : Rn(n) =>
            gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b} x *
              gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ c} y)
          (fun i => (xy i).1) (fun i => (xy i).2) =
          S.indicator (fun _ : ℝ × ℝ => (1 : ℝ)) (Lσ xy) := by
      simpa [Function.comp, S] using congrArg (fun f => f xy) hpoint
    by_cases hLS : Lσ xy ∈ S
    · have hxy : xy ∈ Spre := by simpa [Spre] using hLS
      -- both indicators are `1`
      simpa [Spre, S, hLS, hxy, Set.indicator_of_mem] using hptxy
    · have hxy : xy ∉ Spre := by simpa [Spre] using hLS
      -- both indicators are `0`
      simpa [Spre, S, hLS, hxy, Set.indicator_of_notMem] using hptxy

  have hintegral :
      (∫ xy : Fin n → ℝ × ℝ, Spre.indicator (1 : (Fin n → ℝ × ℝ) → ℝ) xy ∂μn) = μn.real Spre := by
    simpa using (MeasureTheory.integral_indicator_one (μ := μn) (hs := hSpre_meas))
  -- Push forward `μn.real Spre` to `(bivariateGaussian ρ).real S`.
  have hpre : μn.real Spre = (bivariateGaussian ρ).real S := by
    have hpre' : μn Spre = (bivariateGaussian ρ) S := by
      have := (Measure.map_apply hmeas_Lσ hS_meas' (μ := μn)).symm
      simpa [Spre, S, hmap] using this
    simp [MeasureTheory.Measure.real, Spre, S, hpre']
  calc
    gaussianExpectation (n := n) ρ (fun x y : Rn(n) =>
        gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b} x *
          gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ c} y)
        = ∫ xy : Fin n → ℝ × ℝ, Spre.indicator (1 : (Fin n → ℝ × ℝ) → ℝ) xy ∂μn := by
            simp [gaussianExpectation, μn, hind]
    _ = μn.real Spre := hintegral
    _ = (bivariateGaussian ρ).real S := hpre
    _ = (bivariateGaussian ρ).real (Set.Ici (b / σ, c / σ)) := by simp [S]
    _ = (bivariateGaussian ρ).real (Set.Ici (b / Real.sqrt (∑ i : Fin n, (a i) ^ 2),
          c / Real.sqrt (∑ i : Fin n, (a i) ^ 2))) := by simp [σ]

/--
Crossflow for parallel halfspaces in `ℝⁿ` reduces to a 2D bivariate Gaussian rectangle probability:

`E[ 1_B(X) · P_t 1_{B'}(X) ] = P[ U ≥ b/σ, V ≥ c/σ ]` where `(U,V) ~ bivariateGaussian(exp(-t))`
and `σ² = ∑ i, (a i)²`.
-/
theorem gaussianMean_halfspace_mul_ornsteinUhlenbeck'_halfspace_eq_bivariateGaussian_real_Ici
    (a : Fin n → ℝ) (b c t : ℝ) (hσ_pos : 0 < ∑ i : Fin n, (a i) ^ 2) :
    gaussianMean n (fun x : Rn(n) =>
        gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b} x *
          ornsteinUhlenbeck' n t
            (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ c}) x) =
      (bivariateGaussian (Real.exp (-t))).real
        (Set.Ici
          (b / Real.sqrt (∑ i : Fin n, (a i) ^ 2),
            c / Real.sqrt (∑ i : Fin n, (a i) ^ 2))) := by
  classical
  -- Rewrite `ornsteinUhlenbeck'` as `gaussianNoiseOp` with `ρ = exp(-t)`.
  simp [ornsteinUhlenbeck']
  -- Apply the tower-law identity to rewrite as a correlated expectation.
  have hB_meas :
      MeasurableSet ({x : Rn(n) | ∑ i : Fin n, a i * x i ≥ b} : Set (Rn(n))) := by
    apply measurableSet_le measurable_const
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
  have hB'_meas :
      MeasurableSet ({x : Rn(n) | ∑ i : Fin n, a i * x i ≥ c} : Set (Rn(n))) := by
    apply measurableSet_le measurable_const
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)

  have htower :=
    gaussianMean_mul_gaussianNoiseOp_indicator_eq_gaussianExpectation (n := n)
      (ρ := Real.exp (-t))
      (B := {x : Rn(n) | ∑ i : Fin n, a i * x i ≥ b})
      (B' := {x : Rn(n) | ∑ i : Fin n, a i * x i ≥ c})
      hB_meas hB'_meas
  -- Now reduce the correlated expectation to a bivariate rectangle.
  have hrect :=
    gaussianExpectation_linearForm_halfspaces_eq_bivariateGaussian_real_Ici_prod_Ici (n := n)
      (a := a) (b := b) (c := c) (ρ := Real.exp (-t)) hσ_pos
  simpa [mul_assoc, mul_left_comm, mul_comm] using htower.trans hrect

/--
Difference form used in the norm/noise-sensitivity lemma: for `σ² = ∑ i, (a i)² > 0`,
`E[1_B (P_t 1_{B'} - P_{t+s} 1_{B'})]` equals the difference of the bivariate Gaussian quadrant
probabilities `P[U ≥ b/σ, V ≥ c/σ]` at correlations `exp(-t)` and `exp(-(t+s))`.
-/
theorem gaussianMean_halfspace_mul_ornsteinUhlenbeck'_halfspace_sub_eq_bivariateGaussian_real_sub
    (a : Fin n → ℝ) (b c t s : ℝ) (hσ_pos : 0 < ∑ i : Fin n, (a i) ^ 2) :
    gaussianMean n (fun x : Rn(n) =>
        gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b} x *
          (ornsteinUhlenbeck' n t
              (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ c}) x -
            ornsteinUhlenbeck' n (t + s)
              (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ c}) x)) =
      (bivariateGaussian (Real.exp (-t))).real
          (Set.Ici
            (b / Real.sqrt (∑ i : Fin n, (a i) ^ 2),
              c / Real.sqrt (∑ i : Fin n, (a i) ^ 2))) -
        (bivariateGaussian (Real.exp (-(t + s)))).real
        (Set.Ici
            (b / Real.sqrt (∑ i : Fin n, (a i) ^ 2),
              c / Real.sqrt (∑ i : Fin n, (a i) ^ 2))) := by
  classical
  let B : Set (Rn(n)) := {x | ∑ i : Fin n, a i * x i ≥ b}
  let B' : Set (Rn(n)) := {x | ∑ i : Fin n, a i * x i ≥ c}
  let indB : Rn(n) → ℝ := gaussianIndicator (n := n) B
  let indB' : Rn(n) → ℝ := gaussianIndicator (n := n) B'
  let Pt : Rn(n) → ℝ := ornsteinUhlenbeck' n t indB'
  let Pts : Rn(n) → ℝ := ornsteinUhlenbeck' n (t + s) indB'

  have hB_meas : MeasurableSet B := by
    apply measurableSet_le measurable_const
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
  have hB'_meas : MeasurableSet B' := by
    apply measurableSet_le measurable_const
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
  have hindB_meas : Measurable indB := by
    unfold indB gaussianIndicator setIndicator'
    exact Measurable.ite (by simpa [B] using hB_meas) measurable_const measurable_const
  have hindB'_meas : Measurable indB' := by
    unfold indB' gaussianIndicator setIndicator'
    exact Measurable.ite (by simpa [B'] using hB'_meas) measurable_const measurable_const
  have hPt_meas : Measurable Pt := by
    unfold Pt ornsteinUhlenbeck'
    simpa using
      (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t)) indB' hindB'_meas).measurable
  have hPts_meas : Measurable Pts := by
    unfold Pts ornsteinUhlenbeck'
    simpa using
      (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-(t + s))) indB' hindB'_meas).measurable

  -- Pointwise bounds: both `indB` and `Pt/Pts` lie in `[0,1]`, so the products are bounded by `1`.
  have hindB01 : ∀ x, 0 ≤ indB x ∧ indB x ≤ 1 := by
    intro x
    by_cases hx : x ∈ B <;> simp [indB, gaussianIndicator, setIndicator', hx]
  have hindB'01 : ∀ x, 0 ≤ indB' x ∧ indB' x ≤ 1 := by
    intro x
    by_cases hx : x ∈ B' <;> simp [indB', gaussianIndicator, setIndicator', hx]
  have hPt01 : ∀ x, 0 ≤ Pt x ∧ Pt x ≤ 1 := by
    intro x
    have h0 : ∀ y, 0 ≤ indB' y := fun y => (hindB'01 y).1
    have h1 : ∀ y, indB' y ≤ 1 := fun y => (hindB'01 y).2
    refine ⟨ornsteinUhlenbeck'_nonneg (n := n) (t := t) (f := indB') h0 (x := x), ?_⟩
    exact ornsteinUhlenbeck'_le_one (n := n) (t := t) (f := indB') h0 h1 (x := x)
  have hPts01 : ∀ x, 0 ≤ Pts x ∧ Pts x ≤ 1 := by
    intro x
    have h0 : ∀ y, 0 ≤ indB' y := fun y => (hindB'01 y).1
    have h1 : ∀ y, indB' y ≤ 1 := fun y => (hindB'01 y).2
    refine ⟨ornsteinUhlenbeck'_nonneg (n := n) (t := t + s) (f := indB') h0 (x := x), ?_⟩
    exact ornsteinUhlenbeck'_le_one (n := n) (t := t + s) (f := indB') h0 h1 (x := x)

  let γn : MeasureTheory.Measure (Rn(n)) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have : MeasureTheory.IsProbabilityMeasure γn := inferInstance
  have : MeasureTheory.IsFiniteMeasure γn := inferInstance

  have hInt1 : Integrable (fun x => indB x * Pt x) γn := by
    refine MeasureTheory.Integrable.of_bound (hf := (hindB_meas.mul hPt_meas).aestronglyMeasurable) 1 ?_
    filter_upwards with x
    have h1 := hindB01 x
    have h2 := hPt01 x
    have habs : |indB x * Pt x| ≤ 1 := by
      have hBabs : |indB x| ≤ 1 := by
        simpa [abs_of_nonneg h1.1] using h1.2
      have hPabs : |Pt x| ≤ 1 := by
        simpa [abs_of_nonneg h2.1] using h2.2
      calc
        |indB x * Pt x| = |indB x| * |Pt x| := by simp [abs_mul]
        _ ≤ 1 * 1 := by exact mul_le_mul hBabs hPabs (abs_nonneg _) (by linarith)
        _ = 1 := by ring
    simpa [Real.norm_eq_abs] using habs

  have hInt2 : Integrable (fun x => indB x * Pts x) γn := by
    refine MeasureTheory.Integrable.of_bound (hf := (hindB_meas.mul hPts_meas).aestronglyMeasurable) 1 ?_
    filter_upwards with x
    have h1 := hindB01 x
    have h2 := hPts01 x
    have habs : |indB x * Pts x| ≤ 1 := by
      have hBabs : |indB x| ≤ 1 := by
        simpa [abs_of_nonneg h1.1] using h1.2
      have hPabs : |Pts x| ≤ 1 := by
        simpa [abs_of_nonneg h2.1] using h2.2
      calc
        |indB x * Pts x| = |indB x| * |Pts x| := by simp [abs_mul]
        _ ≤ 1 * 1 := by exact mul_le_mul hBabs hPabs (abs_nonneg _) (by linarith)
        _ = 1 := by ring
    simpa [Real.norm_eq_abs] using habs

  -- Linearity: pull the subtraction out of the integral.
  have hmean_sub :
      gaussianMean n (fun x : Rn(n) => indB x * (Pt x - Pts x)) =
        gaussianMean n (fun x : Rn(n) => indB x * Pt x) -
          gaussianMean n (fun x : Rn(n) => indB x * Pts x) := by
    change (∫ x, indB x * (Pt x - Pts x) ∂γn) =
        (∫ x, indB x * Pt x ∂γn) - ∫ x, indB x * Pts x ∂γn
    have hInt_l : Integrable (fun x => indB x * Pt x) γn := hInt1
    have hInt_r : Integrable (fun x => indB x * Pts x) γn := hInt2
    have hrewrite :
        (fun x => indB x * (Pt x - Pts x)) = fun x => indB x * Pt x - indB x * Pts x := by
      funext x; ring
    rw [hrewrite]
    simpa using (MeasureTheory.integral_sub hInt_l hInt_r)

  -- Substitute the two rectangle identities.
  have h1 :=
    gaussianMean_halfspace_mul_ornsteinUhlenbeck'_halfspace_eq_bivariateGaussian_real_Ici
      (n := n) (a := a) (b := b) (c := c) (t := t) hσ_pos
  have h2 :=
    gaussianMean_halfspace_mul_ornsteinUhlenbeck'_halfspace_eq_bivariateGaussian_real_Ici
      (n := n) (a := a) (b := b) (c := c) (t := t + s) hσ_pos

  have h1' :
      gaussianMean n (fun x : Rn(n) => indB x * Pt x) =
        (bivariateGaussian (Real.exp (-t))).real
          (Set.Ici
            (b / Real.sqrt (∑ i : Fin n, (a i) ^ 2),
              c / Real.sqrt (∑ i : Fin n, (a i) ^ 2))) := by
    simpa [indB, Pt, B, B'] using h1
  have h2' :
      gaussianMean n (fun x : Rn(n) => indB x * Pts x) =
        (bivariateGaussian (Real.exp (-(t + s)))).real
          (Set.Ici
            (b / Real.sqrt (∑ i : Fin n, (a i) ^ 2),
              c / Real.sqrt (∑ i : Fin n, (a i) ^ 2))) := by
    simpa [indB, Pts, B, B'] using h2
  have hmain :
      gaussianMean n (fun x : Rn(n) => indB x * (Pt x - Pts x)) =
        (bivariateGaussian (Real.exp (-t))).real
            (Set.Ici
              (b / Real.sqrt (∑ i : Fin n, (a i) ^ 2),
                c / Real.sqrt (∑ i : Fin n, (a i) ^ 2))) -
          (bivariateGaussian (Real.exp (-(t + s)))).real
            (Set.Ici
              (b / Real.sqrt (∑ i : Fin n, (a i) ^ 2),
                c / Real.sqrt (∑ i : Fin n, (a i) ^ 2))) := by
    rw [hmean_sub, h1', h2']
  simpa [indB, Pt, Pts, indB', B, B'] using hmain

/-! The rectangle reduction above is combined with Plackett's formula and the OU time-shift
bound in `norm_noise_sens_paper_bound`. -/

end NormNoiseSensPaper

end

end Gaussian.RobustBorell
