import Gaussian.OU.Regularization.Main
import Gaussian.RobustBorell.Base.L1Triangle
import Gaussian.RobustBorell.Base.L2SqLeL1
import Gaussian.RobustBorell.Base.MeanDifference
import Gaussian.RobustBorell.Base.RegularizationFacts
import Gaussian.RobustBorell.Base.VarianceLower
import Gaussian.RobustBorell.Poincare.SideHermiteGrowth
import Gaussian.RobustBorell.Poincare.SideVtBasics
import Gaussian.RobustBorell.Poincare.SideHermiteVt
import Gaussian.RobustBorell.SmoothedHalfspace.ScaledD0UnitInterval
import Gaussian.RobustBorell.SmoothedHalfspace.ScaledD0PaperWindow
import Gaussian.RobustBorell.SmoothedHalfspace.MeanMatched
import Gaussian.RobustBorell.SmoothedHalfspace.ThresholdFromMeasureGap
import Gaussian.RobustBorell.SmoothedHalfspace.MeanMatchOU
import Gaussian.RobustBorell.Halfspace.OUThresholdLipschitz
import Gaussian.RobustBorell.PaperMoment.SetWitness.Defs
import Gaussian.RobustBorell.PaperMoment.SetWitness.Lower
import Gaussian.RobustBorell.PaperMoment.SetWitness.Quantities
import Gaussian.RobustBorell.PaperMoment.SetWitness.Bridge
import Gaussian.RobustBorell.PaperMoment.Witness.Shared
import Gaussian.RobustBorell.Assembly.PartialPullbackL2Dist
import Gaussian.RobustBorell.TimeReversal.SmallS.SetFinish
import Gaussian.RobustBorell.Assembly.DegenerateSlopeExclusion
import Gaussian.RobustBorell.DerivativeChain.TimeChoice.PaperMomentSimplified
import Gaussian.RobustBorell.Section6.PartialPullback
import Gaussian.RobustBorell.Section6.SlopeBound
import Gaussian.NoiseStability.Indicator
import ForMathlib.Analysis.SpecialFunctions.SqrtBounds
import Gaussian.RobustBorell.Slope.PoincareBridge
import Gaussian.RobustBorell.Slope.TimeShiftBound
import Gaussian.RobustBorell.TimeReversal.SetFinish
import Gaussian.RobustBorell.Epigraph.PerLevelL2FromSymmDiff
import Boolean.Polynomial.InfluenceBounds
import Gaussian.NoiseStability.BooleanBridge
import Gaussian.Borell.HalfspaceIndicator
import Gaussian.OU.ViaNoiseOp
import Gaussian.Borell.CrossingCore
import Gaussian.RobustBorell.TimeReversal.NormNoiseSens.PaperHalfspace
import Gaussian.NoiseOp.Semigroup
import Gaussian.Borell.Common

/-!
# Indicator and halfspace identities for the robust Borell inequality for sets

Elementary facts used in the proof of the robust Borell inequality for sets (Mossel–Neeman,
*Robust optimality of Gaussian noise stability*):

* `L¹` and `L²` distances between Gaussian indicators in terms of `γ(A △ B)`, and
  `γ(A △ B) = |γ(A) - γ(B)|` for nested sets, in particular for parallel halfspaces;
* a bound on the measure gap `|γ(B') - γ(B)|` from the `L²` distance of two `[0,1]`-valued
  functions with means `γ(B)` and `γ(B')`;
* `E[1_A · P_t 1_A] = S_ρ(A)` for `ρ = e^{-t}`, where `S_ρ` is noise stability, and
  `S_ρ(H) = J(μ, μ; ρ)` for a halfspace `H` of measure `μ`
  (`gaussianNoiseStabilitySet_halfspace_eq_borellJ`);
* the same-time bound `γ(A △ B) ≤ 8 max(ε, (e^{2t} - 1)^{1/4} √ε)` for a halfspace `B` with
  `‖P_t 1_A - P_t 1_B‖₂ ≤ ε` (`symmDiff_bound_same_time_of_closeTR`);
* `J(x, y; ρ) = xy` for `x, y ∈ {0,1}`, so the functional noise stability of `1_A` equals
  `S_ρ(A)`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

/-! ## Indicators: `L¹` distance equals symmetric-difference measure -/

lemma gaussianL1Distance'_gaussianIndicator_eq_gaussianMeasure_symmDiff
    (A B : Set (Fin n → ℝ)) (hD : MeasurableSet (symmDiff A B)) :
    gaussianL1Distance' n (gaussianIndicator (n := n) A) (gaussianIndicator (n := n) B) =
      gaussianMeasure' n (symmDiff A B) := by
  classical
  simp [gaussianL1Distance', gaussianMeasure',
    abs_sub_gaussianIndicator_eq_gaussianIndicator_symmDiff (n := n) A B]
  have hInd :
      (fun x : Fin n → ℝ => gaussianIndicator (n := n) (symmDiff A B) x) =
        Set.indicator (symmDiff A B) (fun _ : Fin n → ℝ => (1 : ℝ)) := by
    funext x
    by_cases hx : x ∈ symmDiff A B <;> simp [gaussianIndicator, setIndicator', Set.indicator, hx]
  simp [hInd, hD, MeasureTheory.Measure.real]

/-! ## Indicators: `L²` distance and nesting bounds -/

lemma l2Dist_gaussianIndicator_eq_sqrt_gaussianMeasure'_symmDiff
    (A B : Set (Fin n → ℝ)) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    l2Dist (gaussianIndicator (n := n) A) (gaussianIndicator (n := n) B) =
      Real.sqrt (gaussianMeasure' n (symmDiff A B)) := by
  classical
  let γn : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hsymm : MeasurableSet (symmDiff A B) := hA.symmDiff hB
  have hInd :
      (fun x : Fin n → ℝ => gaussianIndicator (n := n) (symmDiff A B) x) =
        Set.indicator (symmDiff A B) (fun _ : Fin n → ℝ => (1 : ℝ)) := by
    funext x
    by_cases hx : x ∈ symmDiff A B <;> simp [gaussianIndicator, setIndicator', Set.indicator, hx]
  have hint :
      ∫ x : Fin n → ℝ,
          (gaussianIndicator (n := n) A x - gaussianIndicator (n := n) B x) ^ 2 ∂γn =
        (γn (symmDiff A B)).toReal := by
    calc
      ∫ x : Fin n → ℝ,
          (gaussianIndicator (n := n) A x - gaussianIndicator (n := n) B x) ^ 2 ∂γn
          = ∫ x : Fin n → ℝ, gaussianIndicator (n := n) (symmDiff A B) x ∂γn := by
              simp [gaussianIndicator_sub_sq_eq_symmDiff (n := n) A B]
      _ = (γn (symmDiff A B)).toReal := by
            simpa [hInd, gaussianIndicator, setIndicator', Set.indicator, MeasureTheory.Measure.real, hsymm] using
              (MeasureTheory.integral_indicator_one (μ := γn) (s := symmDiff A B) hsymm)
  unfold l2Dist
  simp [gaussianL2Distance', gaussianMeasure']
  simpa [γn] using congrArg Real.sqrt hint

lemma l2Dist_eq_sqrt_gaussianMean_sq
    (f g : (Fin n → ℝ) → ℝ) :
    l2Dist (n := n) f g =
      Real.sqrt (gaussianMean n (fun x => (f x - g x) ^ 2)) := by
  -- Both `l2Dist` and `gaussianMean` integrate against the same Gaussian product measure.
  unfold l2Dist gaussianL2Distance'
  let γn : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  show Real.sqrt (∫ x : Fin n → ℝ, (f x - g x) ^ 2 ∂γn) =
    Real.sqrt (gaussianMean n (fun x => (f x - g x) ^ 2))
  rw [show gaussianMean n (fun x => (f x - g x) ^ 2) =
      ∫ x : Fin n → ℝ, (f x - g x) ^ 2 ∂MeasureTheory.Measure.pi
        (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) by rfl]

lemma l2Dist_sq_eq_gaussianMean_sub_sq
    (f g : (Fin n → ℝ) → ℝ) :
    (l2Dist (n := n) f g) ^ 2 = gaussianMean n (fun x => (f x - g x) ^ 2) := by
  have h := l2Dist_eq_sqrt_gaussianMean_sq (n := n) f g
  have hnonneg :
      0 ≤ gaussianMean n (fun x => (f x - g x) ^ 2) := by
    unfold gaussianMean
    refine MeasureTheory.integral_nonneg ?_
    intro x
    exact sq_nonneg _
  calc
    (l2Dist (n := n) f g) ^ 2 =
        (Real.sqrt (gaussianMean n (fun x => (f x - g x) ^ 2))) ^ 2 := by
          simp [h]
    _ = gaussianMean n (fun x => (f x - g x) ^ 2) := by
          simpa using Real.sq_sqrt hnonneg

lemma gaussianMean_congr
    (f g : (Fin n → ℝ) → ℝ) (hfg : ∀ x, f x = g x) :
    gaussianMean n f = gaussianMean n g := by
  unfold gaussianMean
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards with x
  exact hfg x

/-- If `γ(B) = μ`, `f` and `g` take values in `[0,1]`, `E f = μ`, `E g = γ(B')` and
`‖f - g‖₂ ≤ E`, then `|γ(B') - γ(B)| ≤ E`. -/
lemma gaussianMeasure'_raw_gap_le_of_l2_close
    (Braw B : Set (Fin n → ℝ))
    (PtA gAff : (Fin n → ℝ) → ℝ)
    {μ : ℝ}
    (hμB : gaussianMeasure' n B = μ)
    (hPtA_mean : gaussianMean n PtA = μ)
    (hgAff_mean : gaussianMean n gAff = gaussianMeasure' n Braw)
    (hPtA01 : ∀ x, 0 ≤ PtA x ∧ PtA x ≤ 1)
    (hgAff01 : ∀ x, 0 ≤ gAff x ∧ gAff x ≤ 1)
    (hPtA_meas : Measurable PtA)
    (hgAff_meas : Measurable gAff)
    {E : ℝ}
    (hL2 : gaussianL2Distance' n PtA gAff ≤ E) :
    |gaussianMeasure' n Braw - gaussianMeasure' n B| ≤ E := by
  have hmean_diff :
      |gaussianMean n PtA - gaussianMean n gAff| ≤ gaussianL2Distance' n PtA gAff :=
    abs_gaussianMean_sub_le_gaussianL2Distance'_of_range01 (n := n)
      (f := PtA) (g := gAff) hPtA01 hgAff01 hPtA_meas hgAff_meas
  have := le_trans hmean_diff hL2
  simpa [hμB, hPtA_mean, hgAff_mean, abs_sub_comm] using this

lemma gaussianMeasure'_raw_gap_le_of_l2_close_meanHalf
    (Braw B : Set (Fin n → ℝ))
    (PtA gAff : (Fin n → ℝ) → ℝ)
    (hμB : gaussianMeasure' n B = (1 / 2 : ℝ))
    (hPtA_mean : gaussianMean n PtA = (1 / 2 : ℝ))
    (hgAff_mean : gaussianMean n gAff = gaussianMeasure' n Braw)
    (hPtA01 : ∀ x, 0 ≤ PtA x ∧ PtA x ≤ 1)
    (hgAff01 : ∀ x, 0 ≤ gAff x ∧ gAff x ≤ 1)
    (hPtA_meas : Measurable PtA)
    (hgAff_meas : Measurable gAff)
    {E : ℝ}
    (hL2 : gaussianL2Distance' n PtA gAff ≤ E) :
    |gaussianMeasure' n Braw - gaussianMeasure' n B| ≤ E := by
  exact gaussianMeasure'_raw_gap_le_of_l2_close
    (n := n) (Braw := Braw) (B := B) (PtA := PtA) (gAff := gAff)
    (μ := (1 / 2 : ℝ)) hμB hPtA_mean hgAff_mean
    hPtA01 hgAff01 hPtA_meas hgAff_meas hL2

lemma sqrt_gaussianMeasure'_raw_gap_le_sqrt
    (Braw B : Set (Fin n → ℝ))
    {E : ℝ}
    (hgap : |gaussianMeasure' n Braw - gaussianMeasure' n B| ≤ E) :
    Real.sqrt (|gaussianMeasure' n Braw - gaussianMeasure' n B|) ≤ Real.sqrt E := by
  exact Real.sqrt_le_sqrt hgap

/-- For parallel halfspaces `{⟪a, x⟫ ≥ b}` and `{⟪a, x⟫ ≥ c}`, the Gaussian measure of the
symmetric difference is the absolute difference of their measures. -/
lemma gaussianMeasure'_symmDiff_linear_halfspace_threshold_eq_abs_gap
    (a : Fin n → ℝ) (b c : ℝ) :
    gaussianMeasure' n
        (symmDiff
          ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b})
          ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ c})) =
      |gaussianMeasure' n ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b}) -
        gaussianMeasure' n ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ c})| := by
  classical
  let Hb : Set (Fin n → ℝ) := {x | ∑ i : Fin n, a i * x i ≥ b}
  let Hc : Set (Fin n → ℝ) := {x | ∑ i : Fin n, a i * x i ≥ c}
  have hHb_meas : MeasurableSet Hb := measurableSet_halfspace_ge' (n := n) a b
  have hHc_meas : MeasurableSet Hc := measurableSet_halfspace_ge' (n := n) a c
  by_cases hbc : b ≤ c
  · have hsub : Hc ⊆ Hb := by
      intro x hx
      exact le_trans hbc hx
    have hsymm : symmDiff Hb Hc = Hb \ Hc := by
      simpa [Hb, Hc] using (symmDiff_of_ge hsub)
    have hdiff :
        (gaussianPi n).real (Hb \ Hc) = (gaussianPi n).real Hb - (gaussianPi n).real Hc :=
      MeasureTheory.measureReal_sdiff hsub hHc_meas
    have hle : gaussianMeasure' n Hc ≤ gaussianMeasure' n Hb := by
      simpa [gaussianMeasure', gaussianPi, MeasureTheory.Measure.real, Hb, Hc] using
        (MeasureTheory.measureReal_mono (μ := gaussianPi n) hsub)
    have habs :
        |gaussianMeasure' n Hb - gaussianMeasure' n Hc| =
          gaussianMeasure' n Hb - gaussianMeasure' n Hc := by
      exact abs_of_nonneg (sub_nonneg.2 hle)
    calc
      gaussianMeasure' n (symmDiff Hb Hc) = gaussianMeasure' n (Hb \ Hc) := by
        simp [hsymm]
      _ = gaussianMeasure' n Hb - gaussianMeasure' n Hc := by
        simpa [gaussianMeasure', gaussianPi, MeasureTheory.Measure.real, Hb, Hc] using hdiff
      _ = |gaussianMeasure' n Hb - gaussianMeasure' n Hc| := by
        simp [habs]
  · have hcb : c ≤ b := le_of_not_ge hbc
    have hsub : Hb ⊆ Hc := by
      intro x hx
      exact le_trans hcb hx
    have hsymm : symmDiff Hb Hc = Hc \ Hb := by
      -- swap order and use the lemma above.
      simpa [symmDiff_comm, Hb, Hc] using (symmDiff_of_ge hsub)
    have hdiff :
        (gaussianPi n).real (Hc \ Hb) = (gaussianPi n).real Hc - (gaussianPi n).real Hb :=
      MeasureTheory.measureReal_sdiff hsub hHb_meas
    have hle : gaussianMeasure' n Hb ≤ gaussianMeasure' n Hc := by
      simpa [gaussianMeasure', gaussianPi, MeasureTheory.Measure.real, Hb, Hc] using
        (MeasureTheory.measureReal_mono (μ := gaussianPi n) hsub)
    have habs :
        |gaussianMeasure' n Hb - gaussianMeasure' n Hc| =
          gaussianMeasure' n Hc - gaussianMeasure' n Hb := by
      simpa [abs_sub_comm] using (abs_of_nonneg (sub_nonneg.2 hle))
    calc
      gaussianMeasure' n (symmDiff Hb Hc) = gaussianMeasure' n (Hc \ Hb) := by
        simp [hsymm]
      _ = gaussianMeasure' n Hc - gaussianMeasure' n Hb := by
        simpa [gaussianMeasure', gaussianPi, MeasureTheory.Measure.real, Hb, Hc] using hdiff
      _ = |gaussianMeasure' n Hb - gaussianMeasure' n Hc| := by
        simp [habs]

lemma l2Dist_base_le_ecloseTR_of_hclose_base
    (A B : Set (Fin n → ℝ))
    (tBase s α : ℝ)
    {gap Eclose : ℝ}
    (hclose_base :
      l2Dist (ornsteinUhlenbeck' n tBase (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (tBase + s) (gaussianIndicator (n := n) B)) ≤
          (Eclose + Real.sqrt gap) ^ (1 / (1 + α)))
    (hsqrt_gap : Real.sqrt gap ≤ Real.sqrt Eclose)
    (hEclose_nonneg : 0 ≤ Eclose)
    (hα : 0 < α) :
    l2Dist (ornsteinUhlenbeck' n tBase (gaussianIndicator (n := n) A))
      (ornsteinUhlenbeck' n (tBase + s) (gaussianIndicator (n := n) B)) ≤
        (Eclose + Real.sqrt Eclose) ^ (1 / (1 + α)) := by
  have hpow_nonneg : 0 ≤ (1 / (1 + α) : ℝ) := by
    have hpos : 0 < (1 + α : ℝ) := by linarith
    exact (one_div_pos.2 hpos).le
  refine le_trans hclose_base ?_
  exact Real.rpow_le_rpow
    (add_nonneg hEclose_nonneg (Real.sqrt_nonneg _))
    (by simpa [add_comm, add_left_comm, add_assoc] using add_le_add_right hsqrt_gap Eclose)
    hpow_nonneg

/-- For a measurable `A`, a halfspace `B` and `t > 0`, if `‖P_t 1_A - P_t 1_B‖₂ ≤ ε` then
`γ(A △ B) ≤ 8 max(ε, (e^{2t} - 1)^{1/4} √ε)`. -/
lemma symmDiff_bound_of_l2Dist_smoothed_indicators_named
    (A B : Set (Fin n → ℝ))
    (hA : MeasurableSet A) (hB : IsHalfspace B)
    (t : ℝ) (ht : 0 < t)
    (εTR : ℝ)
    (hclose :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B)) ≤ εTR) :
    gaussianMeasure' n (symmDiff A B) ≤
      8 * max εTR ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt εTR) := by
  exact symmDiff_bound_of_l2Dist_smoothed_indicators (n := n)
    (A := A) (B := B) hA hB t ht εTR hclose

/-- For measurable `A` and `e^{-t} = ρ`, `E[1_A · P_t 1_A]` is the noise stability of `A` at
correlation `ρ`. -/
lemma gaussianMean_mul_ou_indicator_eq_gaussianNoiseStabilitySet
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (ρ t : ℝ)
    (hρt : Real.exp (-t) = ρ) :
    gaussianMean n (fun x => gaussianIndicator (n := n) A x *
      ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A) x) =
      gaussianNoiseStabilitySet (n := n) A ρ := by
  have hmean :=
    NormNoiseSensPaper.gaussianMean_mul_gaussianNoiseOp_indicator_eq_gaussianExpectation (n := n)
      (ρ := ρ) (B := A) (B' := A) hA hA
  have hstab :
      gaussianNoiseStabilitySet (n := n) A ρ =
        gaussianExpectation (n := n) ρ (fun x y =>
          gaussianIndicator (n := n) A x * gaussianIndicator (n := n) A y) := by
    unfold gaussianNoiseStabilitySet gaussianNoiseStabilitySet' gaussianNoiseStability gaussianExpectation
      gaussianIndicator setIndicator'
    simp [mul_comm]
  have hmean' :
      gaussianMean n (fun x =>
          gaussianIndicator (n := n) A x *
            gaussianNoiseOp n ρ (gaussianIndicator (n := n) A) x) =
        gaussianNoiseStabilitySet (n := n) A ρ :=
    hmean.trans hstab.symm
  simpa [ornsteinUhlenbeck', hρt] using hmean'

/-- The noise stability at correlation `0 < ρ < 1` of a halfspace of Gaussian measure
`μ ∈ (0,1)` is Borell's bound `J(μ, μ; ρ)`. -/
lemma gaussianNoiseStabilitySet_halfspace_eq_borellJ
    (B : Set (Fin n → ℝ))
    (hB : IsHalfspace B)
    {μ : ℝ}
    (hμ : 0 < μ ∧ μ < 1)
    (hμB : gaussianMeasure (n := n) B = μ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
    gaussianNoiseStabilitySet (n := n) B ρ = borellJ μ μ ρ := by
  classical
  rcases hB with ⟨a, b, rfl⟩
  set σsq : ℝ := ∑ i : Fin n, (a i) ^ 2
  have hσsq_nonneg : 0 ≤ σsq := by
    dsimp [σsq]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hσ_pos : 0 < σsq := by
    by_contra hσ_not_pos
    push Not at hσ_not_pos
    have hσ_zero : σsq = 0 := le_antisymm hσ_not_pos hσsq_nonneg
    have hall_zero : ∀ i : Fin n, a i = 0 := by
      intro i
      have hsum := Finset.sum_eq_zero_iff_of_nonneg
        (s := (Finset.univ : Finset (Fin n))) (fun j _ => sq_nonneg (a j))
      exact sq_eq_zero_iff.mp ((hsum.mp hσ_zero) i (Finset.mem_univ i))
    have hsum_zero : ∀ x : Fin n → ℝ, ∑ i : Fin n, a i * x i = 0 := by
      intro x
      simp [hall_zero]
    have hμB_cases :
        gaussianMeasure (n := n) ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b}) = 0 ∨
          gaussianMeasure (n := n) ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b}) = 1 := by
      by_cases hb : b ≤ 0
      · right
        have hset_univ :
            {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} = Set.univ := by
          ext x
          simp [hsum_zero x, hb]
        simp [gaussianMeasure, gaussianMeasure', hset_univ]
      · left
        have hb' : 0 < b := by linarith
        have hset_empty :
            {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} = ∅ := by
          ext x
          simp [hsum_zero x, not_le_of_gt hb']
        simp [gaussianMeasure, gaussianMeasure', hset_empty]
    rcases hμB_cases with hzero | hone
    · linarith [hμ.1, hμB, hzero]
    · linarith [hμ.2, hμB, hone]
  set σ : ℝ := Real.sqrt σsq
  have hσ_def : σ = Real.sqrt (∑ i : Fin n, (a i) ^ 2) := by
    simp [σ, σsq]
  have hσ_pos' : 0 < σ := by
    simpa [σ, σsq] using Real.sqrt_pos_of_pos hσ_pos
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ_pos'
  have hμB' :
      gaussianMeasure' n ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b}) = μ := by
    simpa [gaussianMeasure] using hμB
  have hmeasure :
      gaussianMeasure' n ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b}) =
        1 - stdNormalCDF (b / σ) := by
    simpa [σ, σsq, GaussianHalfspace.linearForm, GaussianHalfspace.sigma] using
      GaussianHalfspace.gaussianMeasure'_halfspace_linearForm (n := n) (a := a) (b := b) hσ_pos
  have hcdf : stdNormalCDF (b / σ) = 1 - μ := by
    linarith [hμB', hmeasure]
  have hq :
      b / σ = stdNormalQuantile (1 - μ) := by
    apply stdNormalCDF_injective
    rw [hcdf, stdNormalQuantile_spec]
    · linarith [hμ.2]
    · linarith [hμ.1]
  have hq' :
      b / Real.sqrt (∑ i : Fin n, (a i) ^ 2) = stdNormalQuantile (1 - μ) := by
    simpa [σ, σsq] using hq
  have ht : 0 < -Real.log ρ := by
    have hlog : Real.log ρ < 0 := by
      exact Real.log_neg hρ.1 hρ.2
    linarith
  have hstab_mean :
      gaussianMean n (fun x =>
        gaussianIndicator (n := n) ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b}) x *
          ornsteinUhlenbeck' n (-Real.log ρ)
            (gaussianIndicator (n := n) ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b})) x) =
        (bivariateGaussian ρ).real
          (Set.Ici (stdNormalQuantile (1 - μ), stdNormalQuantile (1 - μ))) := by
    have hstab :=
      NormNoiseSensPaper.gaussianMean_halfspace_mul_ornsteinUhlenbeck'_halfspace_eq_bivariateGaussian_real_Ici
        (n := n) (a := a) (b := b) (c := b) (t := -Real.log ρ) hσ_pos
    have hρexp : Real.exp (Real.log ρ) = ρ := by
      rw [Real.exp_log hρ.1]
    simpa [hρexp, hq'] using hstab
  have hgauss :
      gaussianMean n (fun x =>
        gaussianIndicator (n := n) ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b}) x *
          ornsteinUhlenbeck' n (-Real.log ρ)
            (gaussianIndicator (n := n) ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b})) x) =
        gaussianNoiseStabilitySet (n := n) ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b}) ρ := by
    exact gaussianMean_mul_ou_indicator_eq_gaussianNoiseStabilitySet (n := n)
      (A := {x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b})
      (measurableSet_halfspace_ge' (n := n) a b)
      ρ (-Real.log ρ) (by simp [Real.exp_log hρ.1])
  have hIci :
      (bivariateGaussian ρ).real
          (Set.Ici (stdNormalQuantile (1 - μ), stdNormalQuantile (1 - μ))) =
        borellJ μ μ ρ := by
    have hsymm :=
      bivariateGaussian_Ici_eq_Iic ρ (stdNormalQuantile (1 - μ))
    have hquant :
        -stdNormalQuantile (1 - μ) = stdNormalQuantile μ := by
      have hq' := stdNormalQuantile_one_sub μ hμ.1 hμ.2
      linarith
    have hborell :
        borellJ μ μ ρ =
          (bivariateGaussian ρ).real
            (Set.Iic (stdNormalQuantile μ) ×ˢ Set.Iic (stdNormalQuantile μ)) := by
      have hμ0 : ¬ μ ≤ 0 := by linarith [hμ.1]
      have hμ1 : ¬ 1 ≤ μ := by linarith [hμ.2]
      unfold borellJ
      simp [hμ0, hμ1]
    rw [hborell]
    have hIci_prod :
        (Set.Ici (stdNormalQuantile (1 - μ)) ×ˢ
            Set.Ici (stdNormalQuantile (1 - μ)) : Set (ℝ × ℝ)) =
          Set.Ici (stdNormalQuantile (1 - μ), stdNormalQuantile (1 - μ)) := by
      ext x
      simp [Set.Ici, Prod.le_def]
    rw [← hIci_prod]
    simpa [hquant] using hsymm
  simpa [hgauss] using hstab_mean.trans hIci

lemma gaussianNoiseStabilitySet_halfspace_eq_borellJ_meanHalf
    (B : Set (Fin n → ℝ))
    (hB : IsHalfspace B)
    (hμB : gaussianMeasure (n := n) B = (1 / 2 : ℝ))
    (ρ : ℝ) :
    gaussianNoiseStabilitySet (n := n) B ρ = borellJ (1 / 2) (1 / 2) ρ := by
  have hcross := halfspace_crossing_eq_borellJ (n := n) B hB hμB ρ
  dsimp [crossingProb] at hcross
  linarith

/-- If `A` has noise stability at least `J(μ, μ; ρ) - δ` and `B` is a halfspace of measure `μ`,
then `E[1_A · P_t 1_A] ≥ E[1_B · P_t 1_B] - δ` for `e^{-t} = ρ`. -/
lemma gaussianMean_mul_ou_indicator_ge_halfspace_minus_delta_of_near_opt_of_measure
    (A B : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hB_meas : MeasurableSet B)
    (hB : IsHalfspace B)
    {μ : ℝ}
    (hμ : 0 < μ ∧ μ < 1)
    (hμB : gaussianMeasure (n := n) B = μ)
    (ρ t : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hρt : Real.exp (-t) = ρ)
    (δ : ℝ)
    (hnear :
      gaussianNoiseStabilitySet (n := n) A ρ ≥ borellJ μ μ ρ - δ) :
    gaussianMean n (fun x => gaussianIndicator (n := n) A x *
      ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A) x) ≥
      gaussianMean n (fun x => gaussianIndicator (n := n) B x *
        ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B) x) - δ := by
  have hstabA :
      gaussianMean n (fun x => gaussianIndicator (n := n) A x *
        ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A) x) =
        gaussianNoiseStabilitySet (n := n) A ρ :=
    gaussianMean_mul_ou_indicator_eq_gaussianNoiseStabilitySet (n := n)
      (A := A) hA ρ t hρt
  have hstabB :
      gaussianMean n (fun x => gaussianIndicator (n := n) B x *
        ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B) x) =
        gaussianNoiseStabilitySet (n := n) B ρ :=
    gaussianMean_mul_ou_indicator_eq_gaussianNoiseStabilitySet (n := n)
      (A := B) hB_meas ρ t hρt
  have hstabB_eq :
      gaussianNoiseStabilitySet (n := n) B ρ = borellJ μ μ ρ :=
    gaussianNoiseStabilitySet_halfspace_eq_borellJ (n := n)
      (B := B) hB hμ hμB ρ hρ
  have hA_stab :
      gaussianNoiseStabilitySet (n := n) A ρ ≥ gaussianNoiseStabilitySet (n := n) B ρ - δ := by
    rw [hstabB_eq]
    exact hnear
  simpa [hstabA, hstabB] using hA_stab

lemma gaussianMean_mul_ou_indicator_ge_halfspace_minus_delta_of_near_opt
    (A B : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hB_meas : MeasurableSet B)
    (hB : IsHalfspace B)
    (hμB : gaussianMeasure (n := n) B = (1 / 2 : ℝ))
    (ρ t : ℝ)
    (hρt : Real.exp (-t) = ρ)
    (δ : ℝ)
    (hnear :
      gaussianNoiseStabilitySet (n := n) A ρ ≥ borellJ (1 / 2) (1 / 2) ρ - δ) :
    gaussianMean n (fun x => gaussianIndicator (n := n) A x *
      ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A) x) ≥
      gaussianMean n (fun x => gaussianIndicator (n := n) B x *
        ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B) x) - δ := by
  have hstabA :
      gaussianMean n (fun x => gaussianIndicator (n := n) A x *
        ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A) x) =
        gaussianNoiseStabilitySet (n := n) A ρ :=
    gaussianMean_mul_ou_indicator_eq_gaussianNoiseStabilitySet (n := n)
      (A := A) hA ρ t hρt
  have hstabB :
      gaussianMean n (fun x => gaussianIndicator (n := n) B x *
        ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B) x) =
        gaussianNoiseStabilitySet (n := n) B ρ :=
    gaussianMean_mul_ou_indicator_eq_gaussianNoiseStabilitySet (n := n)
      (A := B) hB_meas ρ t hρt
  have hstabB_eq :
      gaussianNoiseStabilitySet (n := n) B ρ = borellJ (1 / 2) (1 / 2) ρ :=
    gaussianNoiseStabilitySet_halfspace_eq_borellJ_meanHalf (n := n)
      (B := B) hB hμB ρ
  have hA_stab :
      gaussianNoiseStabilitySet (n := n) A ρ ≥ gaussianNoiseStabilitySet (n := n) B ρ - δ := by
    rw [hstabB_eq]
    exact hnear
  simpa [hstabA, hstabB] using hA_stab

lemma symmDiff_bound_same_time_of_closeTR
    (A B : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hB : IsHalfspace B)
    (t : ℝ) (ht : 0 < t)
    (εTR : ℝ)
    (hclose :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B)) ≤ εTR) :
    gaussianMeasure' n (symmDiff A B) ≤
      8 * max εTR ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) * Real.sqrt εTR) := by
  exact symmDiff_bound_of_l2Dist_smoothed_indicators_named (n := n)
    (A := A) (B := B) hA hB t ht εTR hclose

lemma gaussianMeasure'_symmDiff_eq_abs_sub_of_subset
    (A B : Set (Fin n → ℝ)) (hA : MeasurableSet A) (hAB : A ⊆ B) :
    gaussianMeasure' n (symmDiff A B) = |gaussianMeasure' n A - gaussianMeasure' n B| := by
  classical
  have hsymm : symmDiff A B = B \ A := by
    ext x
    constructor
    · intro hx
      rcases hx with hx | hx
      · exfalso
        exact hx.2 (hAB hx.1)
      · exact hx
    · intro hx
      exact Or.inr hx
  have hleENN : gaussianPi n A ≤ gaussianPi n B := MeasureTheory.measure_mono hAB
  have hμle : gaussianMeasure' n A ≤ gaussianMeasure' n B := by
    dsimp [gaussianMeasure']
    exact (ENNReal.toReal_le_toReal (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_ne_top _ _)).2 hleENN
  have habs :
      gaussianMeasure' n B - gaussianMeasure' n A =
        |gaussianMeasure' n A - gaussianMeasure' n B| := by
    have hnonneg : 0 ≤ gaussianMeasure' n B - gaussianMeasure' n A := sub_nonneg.2 hμle
    calc
      gaussianMeasure' n B - gaussianMeasure' n A =
          |gaussianMeasure' n B - gaussianMeasure' n A| := by
            simpa using (abs_of_nonneg hnonneg).symm
      _ = |gaussianMeasure' n A - gaussianMeasure' n B| := by
            simp [abs_sub_comm]
  have hdiffENN :
      gaussianPi n (B \ A) = gaussianPi n B - gaussianPi n A :=
    MeasureTheory.measure_sdiff hAB (hA.nullMeasurableSet) (MeasureTheory.measure_ne_top _ _)
  have hdiffReal :
      (gaussianPi n (B \ A)).toReal = (gaussianPi n B).toReal - (gaussianPi n A).toReal := by
    have := congrArg ENNReal.toReal hdiffENN
    have htop : gaussianPi n B ≠ ⊤ := MeasureTheory.measure_ne_top _ _
    calc
      (gaussianPi n (B \ A)).toReal = (gaussianPi n B - gaussianPi n A).toReal := by
        simpa using this
      _ = (gaussianPi n B).toReal - (gaussianPi n A).toReal := by
        simp [ENNReal.toReal_sub_of_le hleENN htop]
  have hgm :
      gaussianMeasure' n (B \ A) = gaussianMeasure' n B - gaussianMeasure' n A := by
    dsimp [gaussianMeasure']
    have hdiffReal' :
        (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) (B \ A)).toReal =
          (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) B).toReal -
            (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) A).toReal := by
      simpa [gaussianPi] using hdiffReal
    exact hdiffReal'
  calc
    gaussianMeasure' n (symmDiff A B) = gaussianMeasure' n (B \ A) := by simp [hsymm]
    _ = gaussianMeasure' n B - gaussianMeasure' n A := by simp [hgm]
    _ = |gaussianMeasure' n A - gaussianMeasure' n B| := by simpa using habs

lemma gaussianMeasure'_symmDiff_eq_abs_sub_of_subset_or_subset
    (A B : Set (Fin n → ℝ)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hsub : A ⊆ B ∨ B ⊆ A) :
    gaussianMeasure' n (symmDiff A B) = |gaussianMeasure' n A - gaussianMeasure' n B| := by
  classical
  rcases hsub with hAB | hBA
  · exact gaussianMeasure'_symmDiff_eq_abs_sub_of_subset (n := n) A B hA hAB
  · have h := gaussianMeasure'_symmDiff_eq_abs_sub_of_subset (n := n) B A hB hBA
    simpa [symmDiff_comm, abs_sub_comm] using h

lemma l2Dist_gaussianIndicator_eq_sqrt_abs_sub_gaussianMeasure'_of_subset_or_subset
    (A B : Set (Fin n → ℝ)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hsub : A ⊆ B ∨ B ⊆ A) :
    l2Dist (gaussianIndicator (n := n) A) (gaussianIndicator (n := n) B) =
      Real.sqrt (|gaussianMeasure' n A - gaussianMeasure' n B|) := by
  have hL2 :=
    l2Dist_gaussianIndicator_eq_sqrt_gaussianMeasure'_symmDiff (n := n) A B hA hB
  have hμ :=
    gaussianMeasure'_symmDiff_eq_abs_sub_of_subset_or_subset (n := n) A B hA hB hsub
  simpa [hμ] using hL2

/-! ## `J` on `{0,1}` equals multiplication -/

lemma borellJ_bool (x y ρ : ℝ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    borellJ x y ρ = x * y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [borellJ]

/-- The functional noise stability `E[J(1_A(X), 1_A(Y); ρ)]` of an indicator equals the noise
stability of the set `A`. -/
lemma gaussianNoiseStabilityJ'_gaussianIndicator_eq_gaussianNoiseStabilitySet
    (A : Set (Fin n → ℝ)) (ρ : ℝ) :
    gaussianNoiseStabilityJ' n ρ (gaussianIndicator (n := n) A) (gaussianIndicator (n := n) A) =
      gaussianNoiseStabilitySet (n := n) A ρ := by
  classical
  unfold gaussianNoiseStabilityJ' gaussianNoiseStabilitySet gaussianNoiseStabilitySet' gaussianNoiseStability
    gaussianIndicator setIndicator'
  simp only
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards with xy
  set x : Fin n → ℝ := fun i => (xy i).1
  set y : Fin n → ℝ := fun i => (xy i).2
  have hx : (if x ∈ A then (1 : ℝ) else 0) = 0 ∨ (if x ∈ A then (1 : ℝ) else 0) = 1 := by
    by_cases h : x ∈ A <;> simp [h]
  have hy : (if y ∈ A then (1 : ℝ) else 0) = 0 ∨ (if y ∈ A then (1 : ℝ) else 0) = 1 := by
    by_cases h : y ∈ A <;> simp [h]
  simp [x, y, borellJ_bool _ _ ρ hx hy, mul_comm]


end

end Gaussian.RobustBorell
