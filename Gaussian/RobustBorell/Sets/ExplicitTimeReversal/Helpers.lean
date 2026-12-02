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
import Gaussian.RobustBorell.PaperMoment.SetWitness.Uniform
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
import Gaussian.NoiseOp.Semigroup
import Gaussian.RobustBorell.Sets.ExplicitTimeReversal.Basics

/-!
# Helper lemmas for the time-reversal argument for sets

Lemmas used in the explicit-constant time-reversal argument for sets in Mossel–Neeman, *Robust
optimality of Gaussian noise stability* (Sections 5 and 6): scalar inequalities; the transfer of
near-optimality from a set `A` to its indicator and to a regularized representative `f_reg` of the
indicator; the choice of a time `t₀` at which `P_{t₀} f_reg` is `L²`-close to `Φ(⟨a,x⟩ - b)`
(`section6_time_choice_l2_model_of_regularized_set` and its variants for other means); closeness
bounds against constant models; and the transport of `L²` bounds between nearby halfspaces and
between times (`linear_mean_match_transport_l2_bound`, `close_t0_le_of_raw_and_matched`,
`close_base_le_of_close_t0`).
-/

namespace Gaussian.RobustBorell
open ForMathlib

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

lemma one_div_one_add_nonneg_of_pos
    {α : ℝ} (hα : 0 < α) :
    0 ≤ (1 / (1 + α) : ℝ) := by
  have hpos : 0 < (1 + α : ℝ) := by linarith
  exact (one_div_pos.2 hpos).le

lemma nonneg_one_add_max_eight
    (x : ℝ) :
    0 ≤ 1 + max x 8 := by
  have h8 : (8 : ℝ) ≤ max x 8 := le_max_right _ _
  nlinarith

lemma two_le_one_add_max_eight
    (x : ℝ) :
    (2 : ℝ) ≤ 1 + max x 8 := by
  have h8 : (8 : ℝ) ≤ max x 8 := le_max_right _ _
  nlinarith

lemma one_le_eight_mul_of_one_eighth_le
    {E : ℝ} (hE : (1 / 8 : ℝ) ≤ E) :
    (1 : ℝ) ≤ 8 * E := by
  nlinarith

lemma one_le_eight_mul_of_one_le
    {x : ℝ} (hx : 1 ≤ x) :
    (1 : ℝ) ≤ 8 * x := by
  nlinarith

lemma add_deficit_mono
    {δ ηreg η : ℝ} (hη : ηreg ≤ η) :
    δ + ηreg ≤ δ + η := by
  linarith

lemma borell_sub_add_mono
    {x δ ηreg η : ℝ} (hη : ηreg ≤ η) :
    x - (δ + η) ≤ x - (δ + ηreg) := by
  linarith

lemma gaussianNoiseStabilityJ'_near_opt_of_set_indicator
    (A : Set (Fin n → ℝ))
    {μ : ℝ}
    (ρ δ : ℝ)
    (h_near_opt :
      gaussianNoiseStabilitySet (n := n) A ρ ≥ borellJ μ μ ρ - δ) :
    gaussianNoiseStabilityJ' n ρ (gaussianIndicator (n := n) A) (gaussianIndicator (n := n) A) ≥
      borellJ μ μ ρ - δ := by
  have hEq :=
    (gaussianNoiseStabilityJ'_gaussianIndicator_eq_gaussianNoiseStabilitySet
      (n := n) (A := A) ρ).symm
  simpa [hEq] using h_near_opt

lemma regularized_indicator_near_opt_of_set_near_opt
    (A : Set (Fin n → ℝ))
    {μ : ℝ}
    (ρ δ η ηreg : ℝ)
    (f_reg : (Fin n → ℝ) → ℝ)
    (h_near_opt :
      gaussianNoiseStabilitySet (n := n) A ρ ≥ borellJ μ μ ρ - δ)
    (htransfer :
      gaussianNoiseStabilityJ' n ρ (gaussianIndicator (n := n) A) (gaussianIndicator (n := n) A) ≥
        borellJ μ μ ρ - δ →
      gaussianNoiseStabilityJ' n ρ f_reg f_reg ≥
        borellJ μ μ ρ - (δ + ηreg))
    (hηreg_le : ηreg ≤ η) :
    gaussianNoiseStabilityJ' n ρ f_reg f_reg ≥ borellJ μ μ ρ - (δ + η) := by
  have hJ :
      gaussianNoiseStabilityJ' n ρ (gaussianIndicator (n := n) A) (gaussianIndicator (n := n) A) ≥
        borellJ μ μ ρ - δ :=
    gaussianNoiseStabilityJ'_near_opt_of_set_indicator (n := n) A ρ δ h_near_opt
  have hreg := htransfer hJ
  exact le_trans (borell_sub_add_mono hηreg_le) hreg

lemma neg_log_pos_of_zero_lt_lt_one
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 < -Real.log ρ := by
  have hlog : Real.log ρ < 0 := by
    have := Real.log_lt_log hρ0 hρ1
    simpa using this
  linarith

lemma lt_mul_one_add_of_pos
    {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    t < (1 + α) * t := by
  have h1a : 1 < 1 + α := by linarith
  simpa [one_mul] using (mul_lt_mul_of_pos_right h1a ht)

lemma half_sub_pos_of_lt_half
    {x : ℝ} (hx : x < (1 / 2 : ℝ)) :
    0 < (1 / 2 : ℝ) - x := by
  linarith

lemma mean_eq_half_implies_between_zero_one
    {m : ℝ} (hm : m = (1 / 2 : ℝ)) :
    0 < m ∧ m < 1 := by
  constructor <;> linarith [hm]

lemma strict_of_interior_margin
    {ε u : ℝ} (hε : 0 < ε)
    (hu : ε < u ∧ u < 1 - ε) :
    0 < u ∧ u < 1 := by
  constructor
  · exact lt_trans hε hu.1
  · linarith

lemma lt_one_of_le_one_sub_of_pos
    {u ε : ℝ} (hu : u ≤ 1 - ε) (hε : 0 < ε) :
    u < 1 := by
  linarith

lemma sub_le_swap
    {a b c : ℝ} (h : a - c ≤ b) :
    a - b ≤ c := by
  linarith

lemma integrable_of_measurable_abs_le_one
    (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (h01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    MeasureTheory.Integrable f (gaussianPi n) := by
  refine MeasureTheory.Integrable.of_bound hf_meas.aestronglyMeasurable 1 ?_
  filter_upwards with x
  have hx := h01 x
  have habs : |f x| ≤ 1 := by
    refine abs_le.2 ?_
    exact ⟨by linarith [hx.1], hx.2⟩
  simpa [Real.norm_eq_abs] using habs

lemma gaussianL1Distance'_const_gaussianIndicator_eq_mean_mix
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    {μ ν : ℝ}
    (hμA : gaussianMeasure' n A = μ)
    (hν0 : 0 ≤ ν)
    (hν1 : ν ≤ 1) :
    gaussianL1Distance' n (fun _ : Fin n → ℝ => ν)
      (gaussianIndicator (n := n) A) =
        μ * (1 - ν) + (1 - μ) * ν := by
  unfold gaussianL1Distance'
  have hsplit :
      (fun x : Fin n → ℝ => |ν - gaussianIndicator (n := n) A x|) =
        (fun x => (1 - ν) * gaussianIndicator (n := n) A x +
          ν * gaussianIndicator (n := n) Aᶜ x) := by
    funext x
    by_cases hx : x ∈ A
    · have hA1 : gaussianIndicator (n := n) A x = 1 := by
        simp [gaussianIndicator, setIndicator', hx]
      have hAc0 : gaussianIndicator (n := n) Aᶜ x = 0 := by
        simp [gaussianIndicator, setIndicator', hx]
      rw [hA1, hAc0]
      have habs : |ν - 1| = 1 - ν := by
        rw [abs_of_nonpos]
        · ring
        · linarith
      simp [habs]
    · have hA0 : gaussianIndicator (n := n) A x = 0 := by
        simp [gaussianIndicator, setIndicator', hx]
      have hAc1 : gaussianIndicator (n := n) Aᶜ x = 1 := by
        simp [gaussianIndicator, setIndicator', hx]
      rw [hA0, hAc1]
      simp [abs_of_nonneg hν0]
  rw [hsplit]
  have hA_int : MeasureTheory.Integrable (gaussianIndicator (n := n) A) (gaussianPi n) := by
    have hA_eq : gaussianIndicator (n := n) A = A.indicator (fun _ => (1 : ℝ)) := by
      funext x
      simp [gaussianIndicator, setIndicator', Set.indicator]
    rw [hA_eq]
    exact (MeasureTheory.integrable_const (1 : ℝ)).indicator hA
  have hAc_int : MeasureTheory.Integrable (gaussianIndicator (n := n) Aᶜ) (gaussianPi n) := by
    have hAc_eq : gaussianIndicator (n := n) Aᶜ = Aᶜ.indicator (fun _ => (1 : ℝ)) := by
      funext x
      simp [gaussianIndicator, setIndicator', Set.indicator]
    rw [hAc_eq]
    exact (MeasureTheory.integrable_const (1 : ℝ)).indicator hA.compl
  rw [MeasureTheory.integral_add]
  · rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    have hA_mean :
        gaussianMean n (gaussianIndicator (n := n) A) = gaussianMeasure' n A :=
      gaussianMean_gaussianIndicator (n := n) (A := A) hA
    have hA_int_eq :
        ∫ x : Fin n → ℝ, gaussianIndicator (n := n) A x ∂gaussianPi n = μ := by
      calc
        ∫ x : Fin n → ℝ, gaussianIndicator (n := n) A x ∂gaussianPi n
            = gaussianMean n (gaussianIndicator (n := n) A) := by
                change
                  (∫ x : Fin n → ℝ, gaussianIndicator (n := n) A x ∂gaussianPi n) =
                    ∫ x : Fin n → ℝ, gaussianIndicator (n := n) A x ∂gaussianPi n
                rfl
        _ = gaussianMeasure' n A := hA_mean
        _ = μ := hμA
    have hAc :
        ∫ x : Fin n → ℝ, gaussianIndicator (n := n) Aᶜ x ∂gaussianPi n = 1 - μ := by
      have hAc_fun :
          gaussianIndicator (n := n) Aᶜ =
            fun x : Fin n → ℝ => 1 - gaussianIndicator (n := n) A x := by
        funext x
        by_cases hx : x ∈ A <;> simp [gaussianIndicator, setIndicator', hx]
      calc
        ∫ x : Fin n → ℝ, gaussianIndicator (n := n) Aᶜ x ∂gaussianPi n
            = ∫ x : Fin n → ℝ, (1 - gaussianIndicator (n := n) A x) ∂gaussianPi n := by
                simp [hAc_fun]
        _ = 1 - ∫ x : Fin n → ℝ, gaussianIndicator (n := n) A x ∂gaussianPi n := by
              rw [MeasureTheory.integral_sub (MeasureTheory.integrable_const 1) hA_int]
              simp
        _ = 1 - μ := by rw [hA_int_eq]
    have hA_int_eq' :
        ∫ x : Fin n → ℝ,
          gaussianIndicator (n := n) A x ∂(MeasureTheory.Measure.pi
            (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) = μ := by
      simpa [gaussianPi] using hA_int_eq
    have hAc' :
        ∫ x : Fin n → ℝ,
          gaussianIndicator (n := n) Aᶜ x ∂(MeasureTheory.Measure.pi
            (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) = 1 - μ := by
      simpa [gaussianPi] using hAc
    rw [hA_int_eq', hAc']
    ring
  · exact hA_int.const_mul (1 - ν)
  · exact hAc_int.const_mul ν

lemma gaussianVariance'_lower_bound_sq_of_l1_close_indicator_of_shifted_mean
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    {μ ν : ℝ}
    (hμA : gaussianMeasure' n A = μ)
    (g : (Fin n → ℝ) → ℝ)
    (hg_meas : Measurable g)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hg_mean : gaussianMean n g = ν)
    (hν0 : 0 ≤ ν)
    (hν1 : ν ≤ 1)
    (η : ℝ)
    (hη_lt : η ≤ μ * (1 - ν) + (1 - μ) * ν)
    (hL1 : gaussianL1Distance' n g (gaussianIndicator (n := n) A) ≤ η) :
    (μ * (1 - ν) + (1 - μ) * ν - η) ^ 2 ≤ gaussianVariance' n g := by
  let c : (Fin n → ℝ) → ℝ := fun _ => ν
  have hc_meas : Measurable c := measurable_const
  have hc01 : ∀ x, 0 ≤ c x ∧ c x ≤ 1 := by
    intro x
    exact ⟨hν0, hν1⟩
  have hA01 : ∀ x, 0 ≤ gaussianIndicator (n := n) A x ∧ gaussianIndicator (n := n) A x ≤ 1 := by
    intro x
    by_cases hx : x ∈ A <;> simp [gaussianIndicator, setIndicator', hx]
  have hconst :
      gaussianL1Distance' n c (gaussianIndicator (n := n) A) =
        μ * (1 - ν) + (1 - μ) * ν :=
    gaussianL1Distance'_const_gaussianIndicator_eq_mean_mix
      (n := n) A hA hμA hν0 hν1
  have htriangle :
      gaussianL1Distance' n c (gaussianIndicator (n := n) A) ≤
        gaussianL1Distance' n c g + gaussianL1Distance' n g (gaussianIndicator (n := n) A) :=
    gaussianL1Distance'_triangle_of_range01 (n := n) c g (gaussianIndicator (n := n) A)
      hc_meas hg_meas (measurable_gaussianIndicator (n := n) A hA) hc01 hg01 hA01
  have hdist_lower :
      μ * (1 - ν) + (1 - μ) * ν - η ≤ gaussianL1Distance' n c g := by
    have :
        μ * (1 - ν) + (1 - μ) * ν ≤ gaussianL1Distance' n c g + η := by
      calc
        μ * (1 - ν) + (1 - μ) * ν =
            gaussianL1Distance' n c (gaussianIndicator (n := n) A) := hconst.symm
        _ ≤ gaussianL1Distance' n c g + gaussianL1Distance' n g (gaussianIndicator (n := n) A) :=
          htriangle
        _ ≤ gaussianL1Distance' n c g + η := by gcongr
    linarith
  have hL1L2 :
      gaussianL1Distance' n c g ≤ gaussianL2Distance' n c g :=
    Gaussian.gaussianL1Distance'_le_gaussianL2Distance'_of_range01 (n := n)
      (g := c) (h := g) hc01 hg01 hc_meas hg_meas
  have hL2_eq : gaussianL2Distance' n c g = Real.sqrt (gaussianVariance' n g) := by
    have hg_mean_root : _root_.gaussianMean n g = ν := by
      simpa using hg_mean
    unfold gaussianL2Distance' gaussianVariance' c
    change
      Real.sqrt
        (∫ x : Fin n → ℝ, (ν - g x) ^ 2 ∂gaussianPi n) =
      Real.sqrt
        (∫ x : Fin n → ℝ, (g x - _root_.gaussianMean n g) ^ 2 ∂gaussianPi n)
    rw [hg_mean_root]
    apply congrArg Real.sqrt
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards with x
    ring
  have hsqrt_lower :
      μ * (1 - ν) + (1 - μ) * ν - η ≤ Real.sqrt (gaussianVariance' n g) := by
    calc
      μ * (1 - ν) + (1 - μ) * ν - η ≤ gaussianL1Distance' n c g := hdist_lower
      _ ≤ gaussianL2Distance' n c g := hL1L2
      _ = Real.sqrt (gaussianVariance' n g) := hL2_eq
  have hleft_nonneg : 0 ≤ μ * (1 - ν) + (1 - μ) * ν - η := by
    linarith
  have hvar_nonneg : 0 ≤ gaussianVariance' n g := gaussianVariance'_nonneg (n := n) g
  nlinarith [hsqrt_lower, Real.sq_sqrt hvar_nonneg]

lemma gaussianL2Distance'_indicator_model_of_regularization
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (t₀ ηreg E : ℝ)
    (ht0 : 0 ≤ t₀)
    (f_reg gAff : (Fin n → ℝ) → ℝ)
    (hf_reg_meas : Measurable f_reg)
    (hf_reg_range : ∀ x, 0 ≤ f_reg x ∧ f_reg x ≤ 1)
    (hgAff_meas : Measurable gAff)
    (hgAff01 : ∀ x, 0 ≤ gAff x ∧ gAff x ≤ 1)
    (hL1_indicator_reg :
      gaussianL1Distance' n (gaussianIndicator (n := n) A) f_reg ≤ ηreg)
    (hL2_reg_model :
      gaussianL2Distance' n (ornsteinUhlenbeck' n t₀ f_reg) gAff ≤ E) :
    gaussianL2Distance' n
        (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
        gAff ≤
      Real.sqrt ηreg + E := by
  have hA_meas : Measurable (gaussianIndicator (n := n) A) :=
    measurable_gaussianIndicator (n := n) A hA
  have hA_range : ∀ x, 0 ≤ gaussianIndicator (n := n) A x ∧ gaussianIndicator (n := n) A x ≤ 1 := by
    intro x
    by_cases hx : x ∈ A <;> simp [gaussianIndicator, setIndicator', hx]
  have hA_bdd : ∃ M, ∀ x, |gaussianIndicator (n := n) A x| ≤ M := by
    refine ⟨1, ?_⟩
    intro x
    have hx := hA_range x
    simpa using abs_le_one_of_zero_le_le_one hx.1 hx.2
  have hf_reg_bdd : ∃ M, ∀ x, |f_reg x| ≤ M := by
    refine ⟨1, ?_⟩
    intro x
    have hx := hf_reg_range x
    simpa using abs_le_one_of_zero_le_le_one hx.1 hx.2
  have hL1_Pt :
      gaussianL1Distance' n
          (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
          (ornsteinUhlenbeck' n t₀ f_reg) ≤
        ηreg := by
    have hcontr :
        gaussianL1Distance' n
            (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
            (ornsteinUhlenbeck' n t₀ f_reg) ≤
          gaussianL1Distance' n (gaussianIndicator (n := n) A) f_reg :=
      gaussianL1Distance'_ornsteinUhlenbeck'_le (n := n) (t := t₀) (ht := ht0)
        (f := gaussianIndicator (n := n) A) (g := f_reg)
        (hf_meas := hA_meas) (hg_meas := hf_reg_meas) hA_bdd hf_reg_bdd
    exact le_trans hcontr hL1_indicator_reg
  have hPtA01 :
      ∀ x,
        0 ≤ ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A) x ∧
          ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A) x ≤ 1 :=
    range01_ornsteinUhlenbeck'_gaussianIndicator (n := n) (A := A) t₀
  have hPtReg01 :
      ∀ x, 0 ≤ ornsteinUhlenbeck' n t₀ f_reg x ∧ ornsteinUhlenbeck' n t₀ f_reg x ≤ 1 := by
    intro x
    refine ⟨ornsteinUhlenbeck'_nonneg (f := f_reg) (fun y => (hf_reg_range y).1),
      ornsteinUhlenbeck'_le_one (f := f_reg)
        (fun y => (hf_reg_range y).1) (fun y => (hf_reg_range y).2)⟩
  have hPtA_meas : Measurable (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A)) :=
    measurable_ornsteinUhlenbeck' (n := n) t₀ (gaussianIndicator (n := n) A) hA_meas
  have hPtReg_meas : Measurable (ornsteinUhlenbeck' n t₀ f_reg) :=
    measurable_ornsteinUhlenbeck' (n := n) t₀ f_reg hf_reg_meas
  have hsq_le :
      (gaussianL2Distance' n
          (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
          (ornsteinUhlenbeck' n t₀ f_reg)) ^ 2 ≤
        gaussianL1Distance' n
          (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
          (ornsteinUhlenbeck' n t₀ f_reg) :=
    gaussianL2Distance'_sq_le_gaussianL1Distance'_of_range01 (n := n)
      (g := ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
      (h := ornsteinUhlenbeck' n t₀ f_reg)
      hPtA_meas hPtReg_meas hPtA01 hPtReg01
  have hL2_Pt :
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
          (ornsteinUhlenbeck' n t₀ f_reg) ≤
        Real.sqrt ηreg := by
    have h0 :
        0 ≤ gaussianL2Distance' n
          (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
          (ornsteinUhlenbeck' n t₀ f_reg) :=
      gaussianL2Distance'_nonneg n _ _
    have hy0 :
        0 ≤ gaussianL1Distance' n
          (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
          (ornsteinUhlenbeck' n t₀ f_reg) := by
      dsimp [gaussianL1Distance']
      positivity
    have h1 :
        gaussianL2Distance' n
            (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
            (ornsteinUhlenbeck' n t₀ f_reg) ≤
          Real.sqrt
            (gaussianL1Distance' n
              (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
              (ornsteinUhlenbeck' n t₀ f_reg)) := by
      exact (Real.le_sqrt h0 hy0).2 (by simpa using hsq_le)
    exact le_trans h1 (Real.sqrt_le_sqrt hL1_Pt)
  have htri :=
    gaussianL2Distance'_triangle_of_range01 (n := n)
      (f := ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
      (g := ornsteinUhlenbeck' n t₀ f_reg)
      (h := gAff)
      (ornsteinUhlenbeck'_gaussianIndicator_integrable (n := n) A hA t₀)
      (integrable_of_measurable_abs_le_one (n := n)
        (ornsteinUhlenbeck' n t₀ f_reg) hPtReg_meas hPtReg01)
      (integrable_of_measurable_abs_le_one (n := n) gAff hgAff_meas hgAff01)
      hPtA01 hPtReg01 hgAff01
  have htri' :
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
          gAff ≤
        gaussianL2Distance' n
            (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
            (ornsteinUhlenbeck' n t₀ f_reg) +
          gaussianL2Distance' n (ornsteinUhlenbeck' n t₀ f_reg) gAff := by
    simpa using htri
  have hclose :
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
          gAff ≤
        Real.sqrt ηreg + gaussianL2Distance' n (ornsteinUhlenbeck' n t₀ f_reg) gAff := by
    exact le_trans htri' (add_le_add hL2_Pt le_rfl)
  exact le_trans hclose (add_le_add le_rfl hL2_reg_model)

lemma R_t_top_le_borellJ_of_regularized
    {μ : ℝ}
    (ρ tTop ε : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hμ : 0 < μ ∧ μ < 1)
    (hε : 0 < ε) (hε_half : ε ≤ (1 / 2 : ℝ))
    (htTop_pos : 0 < tTop)
    (f_reg : (Fin n → ℝ) → ℝ)
    (hf_reg_meas : Measurable f_reg)
    (hf_reg_range : ∀ x, 0 ≤ f_reg x ∧ f_reg x ≤ 1)
    (hf_reg_interior : ∀ x, ε ≤ f_reg x ∧ f_reg x ≤ 1 - ε)
    (hf_reg_mean : gaussianMean n f_reg = μ) :
    R_t tTop f_reg f_reg ρ ≤ borellJ μ μ ρ := by
  classical
  set fTop : (Fin n → ℝ) → ℝ := ornsteinUhlenbeck' n tTop f_reg with hfTop_def
  have hfTop_meas : Measurable fTop := by
    simpa [hfTop_def] using measurable_ornsteinUhlenbeck' (n := n) tTop f_reg hf_reg_meas
  have hfTop_range : ∀ x, ε ≤ fTop x ∧ fTop x ≤ 1 - ε := by
    intro x
    have hε0 : 0 ≤ ε := le_of_lt hε
    have hlow : ε ≤ fTop x := by
      have hc : ∀ y, ε ≤ f_reg y := fun y => (hf_reg_interior y).1
      have hle1 : ∀ y, f_reg y ≤ 1 := fun y => (hf_reg_range y).2
      simpa [hfTop_def] using
        ornsteinUhlenbeck'_lower_bound_of_const_le (n := n) (t := tTop)
          (f := f_reg) (hf_meas := hf_reg_meas) (c := ε) hε0 hc hle1 x
    have hhigh : fTop x ≤ 1 - ε := by
      have hf0 : ∀ y, 0 ≤ f_reg y := fun y => (hf_reg_range y).1
      have hfc : ∀ y, f_reg y ≤ 1 - ε := fun y => (hf_reg_interior y).2
      simpa [hfTop_def] using
        ornsteinUhlenbeck'_upper_bound_of_le_const (n := n) (t := tTop) (f := f_reg)
          (c := 1 - ε) hf0 hfc x
    exact ⟨hlow, hhigh⟩
  have hbdd : ∃ M : ℝ, ∀ x, ‖f_reg x‖ ≤ M := by
    refine ⟨1, ?_⟩
    intro x
    have hx := hf_reg_range x
    have habs : |f_reg x| ≤ 1 := abs_le_one_of_zero_le_le_one hx.1 hx.2
    simpa [Real.norm_eq_abs] using habs
  have hfTop_contDiff : ContDiff ℝ 3 fTop := by
    simpa [hfTop_def] using
      Gaussian.Regularization.ornsteinUhlenbeck'_contDiff_three_of_bdd (n := n) (t := tTop)
        htTop_pos hf_reg_meas hbdd
  have hfTop_cont : Continuous fTop := hfTop_contDiff.continuous
  have hfTop_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' fTop y i‖ ≤ C * (1 + ‖y‖ ^ m) := by
    simpa [hfTop_def] using
      Gaussian.Regularization.ornsteinUhlenbeck'_grad_growth_of_bdd (n := n) (t := tTop)
        htTop_pos hf_reg_meas hbdd
  have hfTop_hess_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j y, ‖gradient' (gradient' fTop · i) y j‖ ≤ C * (1 + ‖y‖ ^ m) := by
    simpa [hfTop_def] using
      Gaussian.Regularization.ornsteinUhlenbeck'_hess_growth_of_bdd (n := n) (t := tTop)
        htTop_pos hf_reg_meas hbdd
  have hfTop_third_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j k y, ‖gradient' (gradient' (gradient' fTop · i) · j) y k‖ ≤ C * (1 + ‖y‖ ^ m) := by
    simpa [hfTop_def] using
      Gaussian.Regularization.ornsteinUhlenbeck'_third_growth_of_bdd (n := n) (t := tTop)
        htTop_pos hf_reg_meas hbdd
  have hf_reg_int : MeasureTheory.Integrable f_reg (gaussianPi n) := by
    exact integrable_of_measurable_abs_le_one (n := n) f_reg hf_reg_meas hf_reg_range
  have hfTop_mean : gaussianMean n fTop = μ := by
    have ht0 : (0 : ℝ) ≤ tTop := htTop_pos.le
    have hmean_pres :
        gaussianMean n fTop = gaussianMean n f_reg := by
      simpa [hfTop_def] using
        (ornsteinUhlenbeck'_preserves_mean (n := n) (f := f_reg) hf_reg_int (t := tTop) ht0)
    simpa [hmean_pres] using hf_reg_mean
  have hμTop : 0 < gaussianMean n fTop ∧ gaussianMean n fTop < 1 := by
    simpa [hfTop_mean] using hμ
  have h_borell :=
    noiseStability_truncated_le_borellJ (n := n) (f := fTop)
      (δ := ε) hε hε_half hfTop_range
      hfTop_meas hfTop_contDiff hfTop_cont
      hfTop_grad_growth hfTop_hess_growth hfTop_third_growth
      ρ hρ hμTop
  have hR :
      R_t tTop f_reg f_reg ρ = gaussianNoiseStabilityJ' n ρ fTop fTop := by
    simp [R_t, R_t', fTop, hfTop_def]
  have hmean_rw :
      borellJ (gaussianMean n fTop) (gaussianMean n fTop) ρ = borellJ μ μ ρ := by
    simp [hfTop_mean]
  simpa [hR, hmean_rw] using h_borell

lemma R_t_increment_scaled_of_regularized_near_opt
    {μ : ℝ}
    (ρ δ η ε tBase tTop : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hδ : 0 < δ) (hη : 0 < η)
    (hε : 0 < ε) (hε_half : ε ≤ (1 / 2 : ℝ))
    (htBase : 0 < tBase) (htBase_lt : tBase < tTop)
    (f_reg : (Fin n → ℝ) → ℝ)
    (hf_reg_meas : Measurable f_reg)
    (hf_reg_range : ∀ x, 0 ≤ f_reg x ∧ f_reg x ≤ 1)
    (hf_reg_interior : ∀ x, ε ≤ f_reg x ∧ f_reg x ≤ 1 - ε)
    (hf_reg_smooth : ContDiff ℝ 3 f_reg)
    (hf_reg_grad :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f_reg y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_reg_hess :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j y, ‖gradient' (gradient' f_reg · i) y j‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_reg_third :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j k y, ‖gradient' (gradient' (gradient' f_reg · i) · j) y k‖ ≤
          C * (1 + ‖y‖ ^ m))
    (hf_reg_int : MeasureTheory.Integrable f_reg (gaussianPi n))
    (h_cont_Ici : ContinuousOn (fun s => R_t s f_reg f_reg ρ) (Set.Ici (0 : ℝ)))
    (h_diff_Ioi : DifferentiableOn ℝ (fun s => R_t s f_reg f_reg ρ) (Set.Ioi (0 : ℝ)))
    (h_near_opt_reg :
      gaussianNoiseStabilityJ' n ρ f_reg f_reg ≥ borellJ μ μ ρ - (δ + η))
    (hRTop_le : R_t tTop f_reg f_reg ρ ≤ borellJ μ μ ρ) :
    let Δ : ℝ := (δ + η) / (tTop - tBase)
    0 < Δ ∧
      R_t tTop f_reg f_reg ρ - R_t tBase f_reg f_reg ρ ≤ Δ * (tTop - tBase) := by
  let Δ : ℝ := (δ + η) / (tTop - tBase)
  have hR0_ge :
      borellJ μ μ ρ - (δ + η) ≤ R_t 0 f_reg f_reg ρ := by
    have hR0 :
        R_t 0 f_reg f_reg ρ = gaussianNoiseStabilityJ' n ρ f_reg f_reg :=
      R_t_at_zero (n := n) f_reg f_reg ρ hf_reg_int hf_reg_int
    simpa [hR0] using h_near_opt_reg
  have hmonoR0Base : R_t 0 f_reg f_reg ρ ≤ R_t tBase f_reg f_reg ρ := by
    have hmono :=
      R_t_monotone (n := n) (f := f_reg) (g := f_reg) (ρ := ρ) hρ
        (hf := hf_reg_range) (hg := hf_reg_range)
        (εf := ε) (hεf := hε)
        (hεf_half := hε_half)
        (hf_uniform_interior := hf_reg_interior)
        (εg := ε) (hεg := hε)
        (hεg_half := hε_half)
        (hg_uniform_interior := hf_reg_interior)
        (hf_meas := hf_reg_meas) (hg_meas := hf_reg_meas)
        (hf_smooth := hf_reg_smooth) (hg_smooth := hf_reg_smooth)
        (hf_grad_growth := hf_reg_grad) (hg_grad_growth := hf_reg_grad)
        (hf_hess_growth := hf_reg_hess) (hg_hess_growth := hf_reg_hess)
        (hf_third_growth := hf_reg_third) (hg_third_growth := hf_reg_third)
        (h_cont := h_cont_Ici) (h_diff := h_diff_Ioi)
    have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := by simp
    have ht : tBase ∈ Set.Ici (0 : ℝ) := by simp [htBase.le]
    exact hmono h0 ht htBase.le
  have hinc_tt : R_t tTop f_reg f_reg ρ - R_t tBase f_reg f_reg ρ ≤ δ + η := by
    have h1 : R_t tTop f_reg f_reg ρ - R_t tBase f_reg f_reg ρ ≤
        R_t tTop f_reg f_reg ρ - R_t 0 f_reg f_reg ρ := by
      exact sub_le_sub_left hmonoR0Base _
    have h2 : R_t tTop f_reg f_reg ρ - R_t 0 f_reg f_reg ρ ≤
        borellJ μ μ ρ - R_t 0 f_reg f_reg ρ := by
      exact sub_le_sub_right hRTop_le _
    have h3 : borellJ μ μ ρ - R_t 0 f_reg f_reg ρ ≤ δ + η := by
      exact sub_le_swap hR0_ge
    exact le_trans h1 (le_trans h2 h3)
  have hΔ_pos : 0 < Δ := by
    have hnum : 0 < δ + η := add_pos hδ hη
    have hden : 0 < tTop - tBase := sub_pos.2 htBase_lt
    exact div_pos hnum hden
  have hinc_scaled :
      R_t tTop f_reg f_reg ρ - R_t tBase f_reg f_reg ρ ≤ Δ * (tTop - tBase) := by
    have hden : tTop - tBase ≠ 0 := ne_of_gt (sub_pos.2 htBase_lt)
    have hΔ_eval : Δ * (tTop - tBase) = (δ + η) := by
      dsimp [Δ]
      field_simp [hden]
    simpa [hΔ_eval] using hinc_tt
  exact ⟨hΔ_pos, hinc_scaled⟩

lemma section6_l2_reg_cdfAffine_bound_of_moment_aux
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ (1 / 2 : ℝ))
    (t₀ : ℝ) (ht0pos : 0 < t₀)
    (r δ' : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (f_reg : (Fin n → ℝ) → ℝ)
    (hf_reg_meas : Measurable f_reg)
    (hf_reg_range : ∀ x, 0 ≤ f_reg x ∧ f_reg x ≤ 1)
    (hf_reg_interior : ∀ x, ε ≤ f_reg x ∧ f_reg x ≤ 1 - ε)
    (hf_reg_smooth : ContDiff ℝ 3 f_reg)
    (hf_reg_grad :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f_reg y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (h_moment :
      gaussianExpectation (n := n) ρ (fun x y =>
        (∑ i : Fin n, (gradient' (v_t t₀ f_reg) x i - gradient' (v_t t₀ f_reg) y i) ^ 2) ^ r) ≤ δ') :
    gaussianL2Distance' n
        (ornsteinUhlenbeck' n t₀ f_reg)
        (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t₀ f_reg) x)) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.sqrt (1 / (4 * (1 - ρ))) *
          Real.sqrt ((((2 * k_t t₀) ^ 2) ^ (1 - r)) * δ')) := by
  have hf_smooth2 : ContDiff ℝ 2 f_reg := hf_reg_smooth.of_le (by norm_num)
  obtain ⟨_, _, hf_strict01⟩ :=
    regularized_range_strict_data ε hε f_reg hf_reg_smooth.continuous hf_reg_interior
  have hf_reg_uniform : ∀ x, ε ≤ f_reg x ∧ f_reg x ≤ 1 - ε := hf_reg_interior
  have hPt_interior : ∀ x, ornsteinUhlenbeck' n t₀ f_reg x ∈ Set.Ioo (0 : ℝ) 1 :=
    ornsteinUhlenbeck'_interior_of_uniform_interior (n := n) (f := f_reg) (t := t₀)
      (hf_meas := hf_reg_meas) (hf_range := hf_reg_range) (hf_uniform_interior := hf_strict01)
  have hvtData : VtHermiteAffineData n t₀ f_reg :=
    vtHermiteAffineData_of_uniformInterior_of_pos (n := n)
      (t := t₀) (ht := ht0pos) (f := f_reg)
      (hf_meas := hf_reg_meas) (hf_smooth := hf_smooth2) (hf_grad_growth := hf_reg_grad)
      (hf_range := hf_reg_range) (ε := ε) (hε := hε) (hε_half := hε_half)
      (hf_uniform_interior := hf_reg_uniform)
  have hclose :=
    section6_cdfAffine_l2_of_derivative_chain (n := n)
      (f := f_reg) (hf_meas := hf_reg_meas) (hf_range := hf_reg_range)
      (ρ := ρ) (hρ := hρ) (t := t₀) (ht := ht0pos) (hPt_interior := hPt_interior)
      (hf_smooth := hf_smooth2) (hf_grad_growth := hf_reg_grad) (hf_strict := hf_strict01)
      (r := r) (C := (1 : ℝ)) (δ := δ') (hr0 := hr0) (hr1 := hr1)
      (h_grad_r := by simpa [one_mul] using h_moment)
      (hvtData := hvtData)
  simpa [one_mul] using hclose

/-- Time choice for a regularized set indicator of Gaussian mean `μ ∈ (0,1)`. Let `f_reg` be a
`C³` function with values in `[ε, 1-ε]`, polynomially growing derivatives, mean `μ`, within
`ηreg` of the indicator of `A` (with `γ(A) = μ`, `ηreg < 2μ(1-μ)`) in `L¹`, and noise-stability
deficit at most `δ + η` at correlation `ρ`. Then there are a time `t₀` strictly between the base
time `section6_paperBaseTime ρ` and the top time `section6_paperTopTime α ρ`, and a moment bound
`δ' ≤ section6_paperMomentDeltaPrimeKmin_of_mean ...`, such that `P_{t₀} f_reg` takes values in
`(0,1)` and is within `(2π)^{-1/2} · sqrt(1/(4(1-ρ))) · sqrt(((2 k_{t₀})²)^{1-r} δ')` in `L²` of
`Φ` composed with the affine function given by the expected gradient of `v_{t₀} f_reg`. -/
theorem section6_time_choice_l2_model_of_regularized_set_half
    (μ : ℝ) (hμIoo : 0 < μ ∧ μ < 1)
    (α : ℝ) (hα : 0 < α)
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A)
    (hμA : gaussianMeasure' n A = μ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ η ηreg ε : ℝ) (hδ : 0 < δ) (hη : 0 < η)
    (hηreg_lt : ηreg < 2 * μ * (1 - μ))
    (hε : 0 < ε) (hε_half : ε ≤ (1 / 2 : ℝ))
    (f_reg : (Fin n → ℝ) → ℝ)
    (hf_reg_meas : Measurable f_reg)
    (hf_reg_range : ∀ x, 0 ≤ f_reg x ∧ f_reg x ≤ 1)
    (hf_reg_interior : ∀ x, ε ≤ f_reg x ∧ f_reg x ≤ 1 - ε)
    (hf_reg_mean : gaussianMean n f_reg = μ)
    (hf_reg_smooth : ContDiff ℝ 3 f_reg)
    (hf_reg_grad :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f_reg y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_reg_hess :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j y, ‖gradient' (gradient' f_reg · i) y j‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_reg_third :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j k y, ‖gradient' (gradient' (gradient' f_reg · i) · j) y k‖ ≤
          C * (1 + ‖y‖ ^ m))
    (hL1_reg : gaussianL1Distance' n f_reg (gaussianIndicator (n := n) A) ≤ ηreg)
    (h_near_opt_reg :
      gaussianNoiseStabilityJ' n ρ f_reg f_reg ≥ borellJ μ μ ρ - (δ + η)) :
    ∃ t₀ δ',
      section6_paperBaseTime ρ < t₀ ∧
      t₀ < section6_paperTopTime α ρ ∧
      (∀ x, ornsteinUhlenbeck' n t₀ f_reg x ∈ Set.Ioo (0 : ℝ) 1) ∧
      δ' ≤ section6_paperMomentDeltaPrimeKmin_of_mean
        ρ (section6_paperR ρ) (section6_paperBaseTime ρ) μ ηreg (section6_paperDelta α ρ δ η) ∧
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t₀ f_reg)
          (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t₀ f_reg) x)) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.sqrt (1 / (4 * (1 - ρ))) *
            Real.sqrt ((((2 * k_t t₀) ^ 2) ^ (1 - section6_paperR ρ)) * δ')) := by
  let tBase : ℝ := section6_paperBaseTime ρ
  let tTop : ℝ := section6_paperTopTime α ρ
  let β : ℝ := section6_paperBeta ρ
  let r : ℝ := section6_paperR ρ
  let Δ : ℝ := section6_paperDelta α ρ δ η
  have htBase : 0 < tBase := by
    simpa [tBase, section6_paperBaseTime] using neg_log_pos_of_zero_lt_lt_one hρ.1 hρ.2
  have htBase_lt : tBase < tTop := by
    simpa [tTop, tBase, section6_paperTopTime, section6_paperBaseTime] using
      lt_mul_one_add_of_pos htBase hα
  have hβ_pos : 0 < β := by
    have hkpos : 0 < k_t tBase := k_t_pos tBase htBase
    have : 0 < (6 * (k_t tBase) ^ 2 : ℝ) := by positivity
    simpa [β, section6_paperBeta, tBase] using one_div_pos.2 this
  have hr0 : 0 < r := by
    have hden : 0 < 1 + β := by positivity
    simpa [r, section6_paperR] using div_pos hβ_pos hden
  have hr1 : r < 1 := by
    have hden : 0 < 1 + β := by positivity
    have hlt : β < 1 + β := by linarith [hβ_pos]
    have : β / (1 + β) < 1 := (div_lt_one hden).2 hlt
    simpa [r, section6_paperR] using this
  have hβ_id : r / (1 - r) = β := by
    have hβ_ne : (1 + β : ℝ) ≠ 0 := by positivity
    change (β / (1 + β)) / (1 - β / (1 + β)) = β
    field_simp [hβ_ne]
    ring_nf
  have hβBase : 6 * (r / (1 - r)) * (k_t tBase) ^ 2 ≤ 1 := by
    have hρ1 : ρ < 1 := hρ.2
    have hβ_formula : β = (1 - ρ ^ 2) / (6 * ρ ^ 2) := by
      simpa [β] using
        BorellTexUniform.section6_paperBeta_baseTime_eq (hρ := hρ.1) (hρ1 := hρ1)
    have hk_formula : k_t tBase = ρ / Real.sqrt (1 - ρ ^ 2) := by
      simpa [tBase] using BorellTexUniform.k_t_baseTime_eq_div_sqrt_one_sub_sq (ρ := ρ) hρ.1 hρ1
    have h1mρ2_pos : 0 < 1 - ρ ^ 2 := by nlinarith
    have h1mρ2_nonneg : 0 ≤ 1 - ρ ^ 2 := le_of_lt h1mρ2_pos
    have hρ_ne : (ρ : ℝ) ≠ 0 := ne_of_gt hρ.1
    have hsq_ne : (Real.sqrt (1 - ρ ^ 2) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h1mρ2_pos)
    have hEq : (6 : ℝ) * β * (k_t tBase) ^ 2 = 1 := by
      rw [hβ_formula, hk_formula]
      field_simp [hρ_ne, hsq_ne]
      rw [Real.sq_sqrt h1mρ2_nonneg]
    have : (6 : ℝ) * (r / (1 - r)) * (k_t tBase) ^ 2 = 1 := by
      simpa [hβ_id, mul_assoc, mul_left_comm, mul_comm] using hEq
    exact le_of_eq this
  have hVar_reg : 0 < gaussianVariance' n f_reg := by
    have hsquare :
        (2 * μ * (1 - μ) - ηreg) ^ 2 ≤ gaussianVariance' n f_reg := by
      exact gaussianVariance'_lower_bound_sq_of_l1_close_indicator_of_mean
        (n := n) (A := A) hA hμIoo.1.le hμIoo.2.le hμA
        (g := f_reg) hf_reg_meas hf_reg_range hf_reg_mean
        (η := ηreg) hηreg_lt.le hL1_reg
    have hgap_pos : 0 < 2 * μ * (1 - μ) - ηreg := by
      nlinarith
    exact lt_of_lt_of_le (sq_pos_of_pos hgap_pos) hsquare
  have hf_cont_reg : Continuous f_reg := hf_reg_smooth.continuous
  have h_cont_Ici : ContinuousOn (fun s => R_t s f_reg f_reg ρ) (Set.Ici (0 : ℝ)) := by
    exact R_t_continuousOn_Ici f_reg f_reg ρ hρ hf_reg_range hf_reg_range
      ε hε hf_reg_interior ε hε hf_reg_interior
      hf_reg_meas hf_reg_meas hf_cont_reg hf_cont_reg hf_reg_smooth hf_reg_smooth
      hf_reg_grad hf_reg_grad
  have h_diff_Ioi : DifferentiableOn ℝ (fun s => R_t s f_reg f_reg ρ) (Set.Ioi (0 : ℝ)) := by
    exact R_t_differentiableOn_Ioi f_reg f_reg ρ hρ hf_reg_range hf_reg_range
      ε hε hf_reg_interior ε hε hf_reg_interior
      hf_reg_meas hf_reg_meas hf_reg_smooth hf_reg_smooth hf_reg_grad hf_reg_grad
  have h_cont_tt : ContinuousOn (fun s => R_t s f_reg f_reg ρ) (Set.Icc tBase tTop) :=
    h_cont_Ici.mono (by intro t ht; exact le_trans htBase.le ht.1)
  have h_diff_tt : DifferentiableOn ℝ (fun s => R_t s f_reg f_reg ρ) (Set.Ioo tBase tTop) :=
    h_diff_Ioi.mono (by intro t ht; exact lt_trans htBase ht.1)
  have hf_reg_int : MeasureTheory.Integrable f_reg (gaussianPi n) := by
    exact integrable_of_measurable_abs_le_one (n := n) f_reg hf_reg_meas hf_reg_range
  have hRTop_le :
      R_t tTop f_reg f_reg ρ ≤ borellJ μ μ ρ := by
    exact R_t_top_le_borellJ_of_regularized
      (n := n) (μ := μ) ρ tTop ε hρ hμIoo hε hε_half (lt_trans htBase htBase_lt)
      f_reg hf_reg_meas hf_reg_range hf_reg_interior hf_reg_mean
  have hΔ_pack :=
    R_t_increment_scaled_of_regularized_near_opt
      (n := n) (μ := μ) ρ δ η ε tBase tTop hρ hδ hη hε hε_half htBase htBase_lt
      f_reg hf_reg_meas hf_reg_range hf_reg_interior hf_reg_smooth
      hf_reg_grad hf_reg_hess hf_reg_third hf_reg_int
      h_cont_Ici h_diff_Ioi h_near_opt_reg hRTop_le
  have hΔ_pos : 0 < Δ := by
    simpa [Δ, section6_paperDelta, tTop, tBase] using hΔ_pack.1
  have hinc_scaled :
      R_t tTop f_reg f_reg ρ - R_t tBase f_reg f_reg ρ ≤ Δ * (tTop - tBase) := by
    simpa [Δ, section6_paperDelta, tTop, tBase] using hΔ_pack.2
  obtain ⟨t₀, ht₀, h_moment⟩ :=
    section6_exists_time_moment_le_paperMoment_simplified_of_inc_le_interval_of_left_numeric (n := n)
      (f := f_reg) (hf_meas := hf_reg_meas) (hf_smooth := hf_reg_smooth)
      (hf_grad_growth := hf_reg_grad) (hf_hess_growth := hf_reg_hess) (hf_third_growth := hf_reg_third)
      (hf_range := hf_reg_range) (_h_mean := hf_reg_mean)
      (ρ := ρ) (hρ := hρ)
      (a := tBase) (b := tTop) (Δ := Δ) (hab := htBase_lt) (ha0 := htBase)
      (h_cont := h_cont_tt) (h_diff := h_diff_tt) (hinc := hinc_scaled)
      (ε := ε) (hε := hε) (hε_half := hε_half) (hf_uniform_interior := hf_reg_interior)
      (r := r) (hr0 := hr0) (hr1 := hr1) (hVar := hVar_reg)
      (hβa := by simpa [tBase] using hβBase)
  obtain ⟨_, _, hf_reg_strict01⟩ :=
    regularized_range_strict_data ε hε f_reg hf_reg_smooth.continuous hf_reg_interior
  have hPt_interior : ∀ x, ornsteinUhlenbeck' n t₀ f_reg x ∈ Set.Ioo (0 : ℝ) 1 :=
    ornsteinUhlenbeck'_interior_of_uniform_interior (n := n) (f := f_reg) (t := t₀)
      (hf_meas := hf_reg_meas) (hf_range := hf_reg_range) (hf_uniform_interior := hf_reg_strict01)
  let δ' : ℝ := (Δ / section6_K_paperMoment_simplified (n := n) ρ f_reg t₀ r) ^ r
  have hδ'_explicit :
      δ' ≤ section6_paperMomentDeltaPrimeKmin_of_mean ρ r tBase μ ηreg Δ := by
    dsimp [δ']
    exact section6_deltaPrime_le_of_indicator_close_mean_sq
      (n := n) (ρ := ρ) (r := r) (tLeft := tBase) (t := t₀) (η := ηreg) (Δ := Δ) (μ := μ)
      (A := A) (g := f_reg)
      hρ hr0 hr1 htBase ht₀.1 hβBase hA hμA
      hf_reg_meas hf_reg_range hf_reg_mean hμIoo.1 hμIoo.2 hηreg_lt hL1_reg hΔ_pos.le
  have hL2_reg_cdf :
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t₀ f_reg)
          (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t₀ f_reg) x)) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.sqrt (1 / (4 * (1 - ρ))) *
            Real.sqrt ((((2 * k_t t₀) ^ 2) ^ (1 - r)) * δ')) := by
    exact section6_l2_reg_cdfAffine_bound_of_moment_aux
      (n := n) (ρ := ρ) hρ (ε := ε) hε hε_half
      (t₀ := t₀) (lt_trans htBase ht₀.1) (r := r) (δ' := δ') hr0 hr1
      (f_reg := f_reg) hf_reg_meas hf_reg_range hf_reg_interior hf_reg_smooth hf_reg_grad
      h_moment
  refine ⟨t₀, δ', ?_, ?_, hPt_interior, hδ'_explicit, ?_⟩
  · simpa [tBase, section6_paperBaseTime] using ht₀.1
  · simpa [tTop, section6_paperTopTime, tBase, section6_paperBaseTime] using ht₀.2
  · simpa [r, section6_paperR, section6_paperBeta] using hL2_reg_cdf

/-- The same statement as `section6_time_choice_l2_model_of_regularized_set_half`. -/
theorem section6_time_choice_l2_model_of_regularized_set_of_mean
    (μ : ℝ) (hμIoo : 0 < μ ∧ μ < 1)
    (α : ℝ) (hα : 0 < α)
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A)
    (hμA : gaussianMeasure' n A = μ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ η ηreg ε : ℝ) (hδ : 0 < δ) (hη : 0 < η)
    (hηreg_lt : ηreg < 2 * μ * (1 - μ))
    (hε : 0 < ε) (hε_half : ε ≤ (1 / 2 : ℝ))
    (f_reg : (Fin n → ℝ) → ℝ)
    (hf_reg_meas : Measurable f_reg)
    (hf_reg_range : ∀ x, 0 ≤ f_reg x ∧ f_reg x ≤ 1)
    (hf_reg_interior : ∀ x, ε ≤ f_reg x ∧ f_reg x ≤ 1 - ε)
    (hf_reg_mean : gaussianMean n f_reg = μ)
    (hf_reg_smooth : ContDiff ℝ 3 f_reg)
    (hf_reg_grad :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f_reg y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_reg_hess :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j y, ‖gradient' (gradient' f_reg · i) y j‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_reg_third :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j k y, ‖gradient' (gradient' (gradient' f_reg · i) · j) y k‖ ≤
          C * (1 + ‖y‖ ^ m))
    (hL1_reg : gaussianL1Distance' n f_reg (gaussianIndicator (n := n) A) ≤ ηreg)
    (h_near_opt_reg :
      gaussianNoiseStabilityJ' n ρ f_reg f_reg ≥ borellJ μ μ ρ - (δ + η)) :
    ∃ t₀ δ',
      section6_paperBaseTime ρ < t₀ ∧
      t₀ < section6_paperTopTime α ρ ∧
      (∀ x, ornsteinUhlenbeck' n t₀ f_reg x ∈ Set.Ioo (0 : ℝ) 1) ∧
      δ' ≤ section6_paperMomentDeltaPrimeKmin_of_mean
        ρ (section6_paperR ρ) (section6_paperBaseTime ρ) μ ηreg (section6_paperDelta α ρ δ η) ∧
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t₀ f_reg)
          (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t₀ f_reg) x)) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.sqrt (1 / (4 * (1 - ρ))) *
            Real.sqrt ((((2 * k_t t₀) ^ 2) ^ (1 - section6_paperR ρ)) * δ')) := by
  exact section6_time_choice_l2_model_of_regularized_set_half
    (n := n) μ hμIoo α hα A hA hμA ρ hρ δ η ηreg ε hδ hη hηreg_lt
    hε hε_half f_reg hf_reg_meas hf_reg_range hf_reg_interior hf_reg_mean
    hf_reg_smooth hf_reg_grad hf_reg_hess hf_reg_third hL1_reg h_near_opt_reg

/-- Time choice when the mean `μReg` of `f_reg` differs from the measure `μA` of `A`: under
`ηreg < μA(1-μReg) + (1-μA)μReg` and a deficit bound relative to `J(μReg, μReg; ρ)`, there are
`t₀` in the window `(section6_paperBaseTime ρ, section6_paperTopTime α ρ)` and `δ'` with the `L²`
bound of `section6_time_choice_l2_model_of_regularized_set_half`. Unlike that theorem, this one
states no upper bound on `δ'`. -/
theorem section6_time_choice_l2_model_of_regularized_set_shifted_mean
    (μA μReg : ℝ) (hμAIoo : 0 < μA ∧ μA < 1) (hμRegIoo : 0 < μReg ∧ μReg < 1)
    (α : ℝ) (hα : 0 < α)
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A)
    (hμA : gaussianMeasure' n A = μA)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ η ηreg ε : ℝ) (hδ : 0 < δ) (hη : 0 < η)
    (hηreg_lt : ηreg < μA * (1 - μReg) + (1 - μA) * μReg)
    (hε : 0 < ε) (hε_half : ε ≤ (1 / 2 : ℝ))
    (f_reg : (Fin n → ℝ) → ℝ)
    (hf_reg_meas : Measurable f_reg)
    (hf_reg_range : ∀ x, 0 ≤ f_reg x ∧ f_reg x ≤ 1)
    (hf_reg_interior : ∀ x, ε ≤ f_reg x ∧ f_reg x ≤ 1 - ε)
    (hf_reg_mean : gaussianMean n f_reg = μReg)
    (hf_reg_smooth : ContDiff ℝ 3 f_reg)
    (hf_reg_grad :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f_reg y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_reg_hess :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j y, ‖gradient' (gradient' f_reg · i) y j‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_reg_third :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j k y, ‖gradient' (gradient' (gradient' f_reg · i) · j) y k‖ ≤
          C * (1 + ‖y‖ ^ m))
    (hL1_reg : gaussianL1Distance' n f_reg (gaussianIndicator (n := n) A) ≤ ηreg)
    (h_near_opt_reg :
      gaussianNoiseStabilityJ' n ρ f_reg f_reg ≥ borellJ μReg μReg ρ - (δ + η)) :
    ∃ t₀ δ',
      section6_paperBaseTime ρ < t₀ ∧
      t₀ < section6_paperTopTime α ρ ∧
      (∀ x, ornsteinUhlenbeck' n t₀ f_reg x ∈ Set.Ioo (0 : ℝ) 1) ∧
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t₀ f_reg)
          (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t₀ f_reg) x)) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.sqrt (1 / (4 * (1 - ρ))) *
            Real.sqrt ((((2 * k_t t₀) ^ 2) ^ (1 - section6_paperR ρ)) * δ')) := by
  let tBase : ℝ := section6_paperBaseTime ρ
  let tTop : ℝ := section6_paperTopTime α ρ
  let β : ℝ := section6_paperBeta ρ
  let r : ℝ := section6_paperR ρ
  let Δ : ℝ := section6_paperDelta α ρ δ η
  have htBase : 0 < tBase := by
    simpa [tBase, section6_paperBaseTime] using neg_log_pos_of_zero_lt_lt_one hρ.1 hρ.2
  have htBase_lt : tBase < tTop := by
    simpa [tTop, tBase, section6_paperTopTime, section6_paperBaseTime] using
      lt_mul_one_add_of_pos htBase hα
  have hβ_pos : 0 < β := by
    have hkpos : 0 < k_t tBase := k_t_pos tBase htBase
    have : 0 < (6 * (k_t tBase) ^ 2 : ℝ) := by positivity
    simpa [β, section6_paperBeta, tBase] using one_div_pos.2 this
  have hr0 : 0 < r := by
    have hden : 0 < 1 + β := by positivity
    simpa [r, section6_paperR] using div_pos hβ_pos hden
  have hr1 : r < 1 := by
    have hden : 0 < 1 + β := by positivity
    have hlt : β < 1 + β := by linarith [hβ_pos]
    have : β / (1 + β) < 1 := (div_lt_one hden).2 hlt
    simpa [r, section6_paperR] using this
  have hβ_id : r / (1 - r) = β := by
    have hβ_ne : (1 + β : ℝ) ≠ 0 := by positivity
    change (β / (1 + β)) / (1 - β / (1 + β)) = β
    field_simp [hβ_ne]
    ring_nf
  have hβBase : 6 * (r / (1 - r)) * (k_t tBase) ^ 2 ≤ 1 := by
    have hρ1 : ρ < 1 := hρ.2
    have hβ_formula : β = (1 - ρ ^ 2) / (6 * ρ ^ 2) := by
      simpa [β] using
        BorellTexUniform.section6_paperBeta_baseTime_eq (hρ := hρ.1) (hρ1 := hρ1)
    have hk_formula : k_t tBase = ρ / Real.sqrt (1 - ρ ^ 2) := by
      simpa [tBase] using BorellTexUniform.k_t_baseTime_eq_div_sqrt_one_sub_sq (ρ := ρ) hρ.1 hρ1
    have h1mρ2_pos : 0 < 1 - ρ ^ 2 := by nlinarith
    have h1mρ2_nonneg : 0 ≤ 1 - ρ ^ 2 := le_of_lt h1mρ2_pos
    have hρ_ne : (ρ : ℝ) ≠ 0 := ne_of_gt hρ.1
    have hsq_ne : (Real.sqrt (1 - ρ ^ 2) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h1mρ2_pos)
    have hEq : (6 : ℝ) * β * (k_t tBase) ^ 2 = 1 := by
      rw [hβ_formula, hk_formula]
      field_simp [hρ_ne, hsq_ne]
      rw [Real.sq_sqrt h1mρ2_nonneg]
    have : (6 : ℝ) * (r / (1 - r)) * (k_t tBase) ^ 2 = 1 := by
      simpa [hβ_id, mul_assoc, mul_left_comm, mul_comm] using hEq
    exact le_of_eq this
  have hVar_reg : 0 < gaussianVariance' n f_reg := by
    have hsquare :
        (μA * (1 - μReg) + (1 - μA) * μReg - ηreg) ^ 2 ≤ gaussianVariance' n f_reg := by
      exact gaussianVariance'_lower_bound_sq_of_l1_close_indicator_of_shifted_mean
        (n := n) (A := A) hA hμA
        (g := f_reg) hf_reg_meas hf_reg_range hf_reg_mean
        hμRegIoo.1.le hμRegIoo.2.le
        (η := ηreg) hηreg_lt.le hL1_reg
    have hgap_pos : 0 < μA * (1 - μReg) + (1 - μA) * μReg - ηreg := by
      nlinarith
    exact lt_of_lt_of_le (sq_pos_of_pos hgap_pos) hsquare
  have hf_cont_reg : Continuous f_reg := hf_reg_smooth.continuous
  have h_cont_Ici : ContinuousOn (fun s => R_t s f_reg f_reg ρ) (Set.Ici (0 : ℝ)) := by
    exact R_t_continuousOn_Ici f_reg f_reg ρ hρ hf_reg_range hf_reg_range
      ε hε hf_reg_interior ε hε hf_reg_interior
      hf_reg_meas hf_reg_meas hf_cont_reg hf_cont_reg hf_reg_smooth hf_reg_smooth
      hf_reg_grad hf_reg_grad
  have h_diff_Ioi : DifferentiableOn ℝ (fun s => R_t s f_reg f_reg ρ) (Set.Ioi (0 : ℝ)) := by
    exact R_t_differentiableOn_Ioi f_reg f_reg ρ hρ hf_reg_range hf_reg_range
      ε hε hf_reg_interior ε hε hf_reg_interior
      hf_reg_meas hf_reg_meas hf_reg_smooth hf_reg_smooth hf_reg_grad hf_reg_grad
  have h_cont_tt : ContinuousOn (fun s => R_t s f_reg f_reg ρ) (Set.Icc tBase tTop) :=
    h_cont_Ici.mono (by intro t ht; exact le_trans htBase.le ht.1)
  have h_diff_tt : DifferentiableOn ℝ (fun s => R_t s f_reg f_reg ρ) (Set.Ioo tBase tTop) :=
    h_diff_Ioi.mono (by intro t ht; exact lt_trans htBase ht.1)
  have hf_reg_int : MeasureTheory.Integrable f_reg (gaussianPi n) := by
    exact integrable_of_measurable_abs_le_one (n := n) f_reg hf_reg_meas hf_reg_range
  have hRTop_le :
      R_t tTop f_reg f_reg ρ ≤ borellJ μReg μReg ρ := by
    exact R_t_top_le_borellJ_of_regularized
      (n := n) (μ := μReg) ρ tTop ε hρ hμRegIoo hε hε_half (lt_trans htBase htBase_lt)
      f_reg hf_reg_meas hf_reg_range hf_reg_interior hf_reg_mean
  have hΔ_pack :=
    R_t_increment_scaled_of_regularized_near_opt
      (n := n) (μ := μReg) ρ δ η ε tBase tTop hρ hδ hη hε hε_half htBase htBase_lt
      f_reg hf_reg_meas hf_reg_range hf_reg_interior hf_reg_smooth
      hf_reg_grad hf_reg_hess hf_reg_third hf_reg_int
      h_cont_Ici h_diff_Ioi h_near_opt_reg hRTop_le
  have hΔ_pos : 0 < Δ := by
    simpa [Δ, section6_paperDelta, tTop, tBase] using hΔ_pack.1
  have hinc_scaled :
      R_t tTop f_reg f_reg ρ - R_t tBase f_reg f_reg ρ ≤ Δ * (tTop - tBase) := by
    simpa [Δ, section6_paperDelta, tTop, tBase] using hΔ_pack.2
  obtain ⟨t₀, ht₀, h_moment⟩ :=
    section6_exists_time_moment_le_paperMoment_simplified_of_inc_le_interval_of_left_numeric (n := n)
      (f := f_reg) (hf_meas := hf_reg_meas) (hf_smooth := hf_reg_smooth)
      (hf_grad_growth := hf_reg_grad) (hf_hess_growth := hf_reg_hess) (hf_third_growth := hf_reg_third)
      (hf_range := hf_reg_range) (_h_mean := hf_reg_mean)
      (ρ := ρ) (hρ := hρ)
      (a := tBase) (b := tTop) (Δ := Δ) (hab := htBase_lt) (ha0 := htBase)
      (h_cont := h_cont_tt) (h_diff := h_diff_tt) (hinc := hinc_scaled)
      (ε := ε) (hε := hε) (hε_half := hε_half) (hf_uniform_interior := hf_reg_interior)
      (r := r) (hr0 := hr0) (hr1 := hr1) (hVar := hVar_reg)
      (hβa := by simpa [tBase] using hβBase)
  obtain ⟨_, _, hf_reg_strict01⟩ :=
    regularized_range_strict_data ε hε f_reg hf_reg_smooth.continuous hf_reg_interior
  have hPt_interior : ∀ x, ornsteinUhlenbeck' n t₀ f_reg x ∈ Set.Ioo (0 : ℝ) 1 :=
    ornsteinUhlenbeck'_interior_of_uniform_interior (n := n) (f := f_reg) (t := t₀)
      (hf_meas := hf_reg_meas) (hf_range := hf_reg_range) (hf_uniform_interior := hf_reg_strict01)
  let δ' : ℝ := (Δ / section6_K_paperMoment_simplified (n := n) ρ f_reg t₀ r) ^ r
  have hL2_reg_cdf :
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t₀ f_reg)
          (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t₀ f_reg) x)) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.sqrt (1 / (4 * (1 - ρ))) *
            Real.sqrt ((((2 * k_t t₀) ^ 2) ^ (1 - r)) * δ')) := by
    exact section6_l2_reg_cdfAffine_bound_of_moment_aux
      (n := n) (ρ := ρ) hρ (ε := ε) hε hε_half
      (t₀ := t₀) (lt_trans htBase ht₀.1) (r := r) (δ' := δ') hr0 hr1
      (f_reg := f_reg) hf_reg_meas hf_reg_range hf_reg_interior hf_reg_smooth hf_reg_grad
      h_moment
  refine ⟨t₀, δ', ?_, ?_, hPt_interior, ?_⟩
  · simpa [tBase, section6_paperBaseTime] using ht₀.1
  · simpa [tTop, section6_paperTopTime, tBase, section6_paperBaseTime] using ht₀.2
  · simpa [r, section6_paperR, section6_paperBeta] using hL2_reg_cdf

/-- Time choice for a regularized set indicator of mean `1/2`, with `ηreg < 1/2`: the conclusion of
`section6_time_choice_l2_model_of_regularized_set_half`, with the moment bound in the form
`δ' ≤ (Δ / K)^r`, where `Δ = section6_paperDelta α ρ δ η` and
`K = section6_K_paperMoment_simplified_lower ρ r tBase ((1/2 - ηreg)²)`. -/
theorem section6_time_choice_l2_model_of_regularized_set
    (α : ℝ) (hα : 0 < α)
    (A : Set (Fin n → ℝ)) (hA : MeasurableSet A)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (δ η ηreg ε : ℝ) (hδ : 0 < δ) (hη : 0 < η) (hηreg_lt_half : ηreg < (1 / 2 : ℝ))
    (hε : 0 < ε) (hε_half : ε ≤ (1 / 2 : ℝ))
    (f_reg : (Fin n → ℝ) → ℝ)
    (hf_reg_meas : Measurable f_reg)
    (hf_reg_range : ∀ x, 0 ≤ f_reg x ∧ f_reg x ≤ 1)
    (hf_reg_interior : ∀ x, ε ≤ f_reg x ∧ f_reg x ≤ 1 - ε)
    (hf_reg_mean : gaussianMean n f_reg = (1 / 2 : ℝ))
    (hf_reg_smooth : ContDiff ℝ 3 f_reg)
    (hf_reg_grad :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f_reg y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_reg_hess :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j y, ‖gradient' (gradient' f_reg · i) y j‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_reg_third :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j k y, ‖gradient' (gradient' (gradient' f_reg · i) · j) y k‖ ≤
          C * (1 + ‖y‖ ^ m))
    (hL1_reg : gaussianL1Distance' n f_reg (gaussianIndicator (n := n) A) ≤ ηreg)
    (h_near_opt_reg :
      gaussianNoiseStabilityJ' n ρ f_reg f_reg ≥ borellJ (1 / 2) (1 / 2) ρ - (δ + η)) :
    ∃ t₀ δ',
      section6_paperBaseTime ρ < t₀ ∧
      t₀ < section6_paperTopTime α ρ ∧
      (∀ x, ornsteinUhlenbeck' n t₀ f_reg x ∈ Set.Ioo (0 : ℝ) 1) ∧
      δ' ≤
        (section6_paperDelta α ρ δ η /
          section6_K_paperMoment_simplified_lower ρ (section6_paperR ρ)
            (section6_paperBaseTime ρ) (((1 / 2 : ℝ) - ηreg) ^ 2)) ^ (section6_paperR ρ) ∧
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t₀ f_reg)
          (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t₀ f_reg) x)) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.sqrt (1 / (4 * (1 - ρ))) *
            Real.sqrt ((((2 * k_t t₀) ^ 2) ^ (1 - section6_paperR ρ)) * δ')) := by
  let tBase : ℝ := section6_paperBaseTime ρ
  let tTop : ℝ := section6_paperTopTime α ρ
  let β : ℝ := section6_paperBeta ρ
  let r : ℝ := section6_paperR ρ
  let Δ : ℝ := section6_paperDelta α ρ δ η
  have htBase : 0 < tBase := by
    simpa [tBase, section6_paperBaseTime] using neg_log_pos_of_zero_lt_lt_one hρ.1 hρ.2
  have htBase_lt : tBase < tTop := by
    simpa [tTop, tBase, section6_paperTopTime, section6_paperBaseTime] using
      lt_mul_one_add_of_pos htBase hα
  have hβ_pos : 0 < β := by
    have hkpos : 0 < k_t tBase := k_t_pos tBase htBase
    have : 0 < (6 * (k_t tBase) ^ 2 : ℝ) := by positivity
    simpa [β, section6_paperBeta, tBase] using one_div_pos.2 this
  have hr0 : 0 < r := by
    have hden : 0 < 1 + β := by positivity
    simpa [r, section6_paperR] using div_pos hβ_pos hden
  have hr1 : r < 1 := by
    have hden : 0 < 1 + β := by positivity
    have hlt : β < 1 + β := by linarith [hβ_pos]
    have : β / (1 + β) < 1 := (div_lt_one hden).2 hlt
    simpa [r, section6_paperR] using this
  have hβ_id : r / (1 - r) = β := by
    have hβ_ne : (1 + β : ℝ) ≠ 0 := by positivity
    change (β / (1 + β)) / (1 - β / (1 + β)) = β
    field_simp [hβ_ne]
    ring_nf
  have hβBase : 6 * (r / (1 - r)) * (k_t tBase) ^ 2 ≤ 1 := by
    have hρ1 : ρ < 1 := hρ.2
    have hβ_formula : β = (1 - ρ ^ 2) / (6 * ρ ^ 2) := by
      simpa [β] using
        BorellTexUniform.section6_paperBeta_baseTime_eq (hρ := hρ.1) (hρ1 := hρ1)
    have hk_formula : k_t tBase = ρ / Real.sqrt (1 - ρ ^ 2) := by
      simpa [tBase] using BorellTexUniform.k_t_baseTime_eq_div_sqrt_one_sub_sq (ρ := ρ) hρ.1 hρ1
    have h1mρ2_pos : 0 < 1 - ρ ^ 2 := by nlinarith
    have h1mρ2_nonneg : 0 ≤ 1 - ρ ^ 2 := le_of_lt h1mρ2_pos
    have hρ_ne : (ρ : ℝ) ≠ 0 := ne_of_gt hρ.1
    have hsq_ne : (Real.sqrt (1 - ρ ^ 2) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 h1mρ2_pos)
    have hEq : (6 : ℝ) * β * (k_t tBase) ^ 2 = 1 := by
      rw [hβ_formula, hk_formula]
      field_simp [hρ_ne, hsq_ne]
      rw [Real.sq_sqrt h1mρ2_nonneg]
    have : (6 : ℝ) * (r / (1 - r)) * (k_t tBase) ^ 2 = 1 := by
      simpa [hβ_id, mul_assoc, mul_left_comm, mul_comm] using hEq
    exact le_of_eq this
  have hVar_reg : 0 < gaussianVariance' n f_reg := by
    have hsquare :
        ((1 / 2 : ℝ) - ηreg) ^ 2 ≤ gaussianVariance' n f_reg := by
      exact gaussianVariance'_lower_bound_sq_of_l1_close_indicator_meanHalf (n := n)
        (A := A) hA (g := f_reg) hf_reg_meas hf_reg_range hf_reg_mean
        (η := ηreg) hηreg_lt_half.le hL1_reg
    have hleft_pos : 0 < (1 / 2 : ℝ) - ηreg := half_sub_pos_of_lt_half hηreg_lt_half
    exact lt_of_lt_of_le (sq_pos_of_pos hleft_pos) hsquare
  have hf_cont_reg : Continuous f_reg := hf_reg_smooth.continuous
  have h_cont_Ici : ContinuousOn (fun s => R_t s f_reg f_reg ρ) (Set.Ici (0 : ℝ)) := by
    exact R_t_continuousOn_Ici f_reg f_reg ρ hρ hf_reg_range hf_reg_range
      ε hε hf_reg_interior ε hε hf_reg_interior
      hf_reg_meas hf_reg_meas hf_cont_reg hf_cont_reg hf_reg_smooth hf_reg_smooth
      hf_reg_grad hf_reg_grad
  have h_diff_Ioi : DifferentiableOn ℝ (fun s => R_t s f_reg f_reg ρ) (Set.Ioi (0 : ℝ)) := by
    exact R_t_differentiableOn_Ioi f_reg f_reg ρ hρ hf_reg_range hf_reg_range
      ε hε hf_reg_interior ε hε hf_reg_interior
      hf_reg_meas hf_reg_meas hf_reg_smooth hf_reg_smooth hf_reg_grad hf_reg_grad
  have h_cont_tt : ContinuousOn (fun s => R_t s f_reg f_reg ρ) (Set.Icc tBase tTop) :=
    h_cont_Ici.mono (by intro t ht; exact le_trans htBase.le ht.1)
  have h_diff_tt : DifferentiableOn ℝ (fun s => R_t s f_reg f_reg ρ) (Set.Ioo tBase tTop) :=
    h_diff_Ioi.mono (by intro t ht; exact lt_trans htBase ht.1)
  have hf_reg_int : MeasureTheory.Integrable f_reg (gaussianPi n) := by
    exact integrable_of_measurable_abs_le_one (n := n) f_reg hf_reg_meas hf_reg_range
  have hRTop_le :
      R_t tTop f_reg f_reg ρ ≤ borellJ (1 / 2) (1 / 2) ρ := by
    exact R_t_top_le_borellJ_of_regularized
      (n := n) (μ := (1 / 2 : ℝ)) ρ tTop ε hρ (by norm_num) hε hε_half (lt_trans htBase htBase_lt)
      f_reg hf_reg_meas hf_reg_range hf_reg_interior hf_reg_mean
  have hΔ_pack :=
    R_t_increment_scaled_of_regularized_near_opt
      (n := n) (μ := (1 / 2 : ℝ)) ρ δ η ε tBase tTop hρ hδ hη hε hε_half htBase htBase_lt
      f_reg hf_reg_meas hf_reg_range hf_reg_interior hf_reg_smooth
      hf_reg_grad hf_reg_hess hf_reg_third hf_reg_int
      h_cont_Ici h_diff_Ioi h_near_opt_reg hRTop_le
  have hΔ_pos : 0 < Δ := by
    simpa [Δ, section6_paperDelta, tTop, tBase] using hΔ_pack.1
  have hinc_scaled :
      R_t tTop f_reg f_reg ρ - R_t tBase f_reg f_reg ρ ≤ Δ * (tTop - tBase) := by
    simpa [Δ, section6_paperDelta, tTop, tBase] using hΔ_pack.2
  obtain ⟨t₀, ht₀, h_moment⟩ :=
    section6_exists_time_moment_le_paperMoment_simplified_of_inc_le_interval_of_left_numeric (n := n)
      (f := f_reg) (hf_meas := hf_reg_meas) (hf_smooth := hf_reg_smooth)
      (hf_grad_growth := hf_reg_grad) (hf_hess_growth := hf_reg_hess) (hf_third_growth := hf_reg_third)
      (hf_range := hf_reg_range) (_h_mean := hf_reg_mean)
      (ρ := ρ) (hρ := hρ)
      (a := tBase) (b := tTop) (Δ := Δ) (hab := htBase_lt) (ha0 := htBase)
      (h_cont := h_cont_tt) (h_diff := h_diff_tt) (hinc := hinc_scaled)
      (ε := ε) (hε := hε) (hε_half := hε_half) (hf_uniform_interior := hf_reg_interior)
      (r := r) (hr0 := hr0) (hr1 := hr1) (hVar := hVar_reg)
      (hβa := by simpa [tBase] using hβBase)
  obtain ⟨_, _, hf_reg_strict01⟩ :=
    regularized_range_strict_data ε hε f_reg hf_reg_smooth.continuous hf_reg_interior
  have hPt_interior : ∀ x, ornsteinUhlenbeck' n t₀ f_reg x ∈ Set.Ioo (0 : ℝ) 1 :=
    ornsteinUhlenbeck'_interior_of_uniform_interior (n := n) (f := f_reg) (t := t₀)
      (hf_meas := hf_reg_meas) (hf_range := hf_reg_range) (hf_uniform_interior := hf_reg_strict01)
  let δ' : ℝ := (Δ / section6_K_paperMoment_simplified (n := n) ρ f_reg t₀ r) ^ r
  have hδ'_explicit :
      δ' ≤
        (Δ / section6_K_paperMoment_simplified_lower ρ r tBase (((1 / 2 : ℝ) - ηreg) ^ 2)) ^ r := by
    dsimp [δ']
    exact section6_deltaPrime_le_of_indicator_close_meanHalf_sq
      (n := n) (ρ := ρ) (r := r) (tLeft := tBase) (t := t₀) (η := ηreg)
      (Δ := Δ) (A := A) (g := f_reg)
      hρ hr0 hr1 htBase ht₀.1 hβBase hA hf_reg_meas hf_reg_range hf_reg_mean
      hηreg_lt_half hL1_reg hΔ_pos.le
  have hL2_reg_cdf :
      gaussianL2Distance' n
          (ornsteinUhlenbeck' n t₀ f_reg)
          (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t₀ f_reg) x)) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.sqrt (1 / (4 * (1 - ρ))) *
            Real.sqrt ((((2 * k_t t₀) ^ 2) ^ (1 - r)) * δ')) := by
    exact section6_l2_reg_cdfAffine_bound_of_moment_aux
      (n := n) (ρ := ρ) hρ (ε := ε) hε hε_half
      (t₀ := t₀) (lt_trans htBase ht₀.1) (r := r) (δ' := δ') hr0 hr1
      (f_reg := f_reg) hf_reg_meas hf_reg_range hf_reg_interior hf_reg_smooth hf_reg_grad
      h_moment
  refine ⟨t₀, δ', ?_, ?_, hPt_interior, ?_, ?_⟩
  · simpa [tBase, section6_paperBaseTime] using ht₀.1
  · simpa [tTop, section6_paperTopTime, tBase, section6_paperBaseTime] using ht₀.2
  · simpa [Δ, r, section6_paperDelta, section6_paperR, tTop, tBase,
      section6_paperTopTime, section6_paperBaseTime, section6_paperBeta] using hδ'_explicit
  · simpa [r, section6_paperR, section6_paperBeta] using hL2_reg_cdf

/-- The closeness bound
`sqrt ηreg + (2π)^{-1/2} · sqrt(1/(4(1-ρ))) · sqrt(((2 k_{t₀})²)^{1-r} δ')`, written out; it
equals `section6_paperMomentEclose` (`section6PaperEcloseExpr_eq_paperMomentEclose`). -/
abbrev section6PaperEcloseExpr
    (ηreg ρ t₀ r δ' : ℝ) : ℝ :=
  Real.sqrt ηreg +
    (Real.sqrt (2 * Real.pi))⁻¹ *
      (Real.sqrt (1 / (4 * (1 - ρ))) *
        Real.sqrt ((((2 * k_t t₀) ^ 2) ^ (1 - r)) * δ'))

lemma section6PaperEcloseExpr_nonneg
    (ηreg ρ t₀ r δ' : ℝ) :
    0 ≤ section6PaperEcloseExpr ηreg ρ t₀ r δ' := by
  dsimp [section6PaperEcloseExpr]
  refine add_nonneg (Real.sqrt_nonneg _) ?_
  refine mul_nonneg ?_ ?_
  · exact inv_nonneg.2 (Real.sqrt_nonneg _)
  · exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

lemma section6PaperEcloseExpr_eq_paperMomentEclose
    (ηreg ρ t₀ r δ' : ℝ) :
    section6PaperEcloseExpr ηreg ρ t₀ r δ' =
      section6_paperMomentEclose ηreg ρ t₀ r δ' := by
  simp [section6PaperEcloseExpr, section6_paperMomentEclose]

lemma ornsteinUhlenbeck'_const
    (t c : ℝ) :
    ornsteinUhlenbeck' n t (fun _ : Fin n → ℝ => c) =
      fun _ : Fin n → ℝ => c := by
  funext x
  unfold ornsteinUhlenbeck' gaussianNoiseOp
  have :
      MeasureTheory.IsProbabilityMeasure
        (MeasureTheory.Measure.pi fun _ : Fin n =>
          ProbabilityTheory.gaussianReal 0 1) := by
    infer_instance
  simp [MeasureTheory.integral_const]

lemma l2Dist_const_const_eq_abs
    (c d : ℝ) :
    l2Dist (n := n) (fun _ : Fin n → ℝ => c) (fun _ => d) = |c - d| := by
  unfold l2Dist gaussianL2Distance'
  have : MeasureTheory.IsProbabilityMeasure (gaussianPi n) := by infer_instance
  simp only [MeasureTheory.integral_const, MeasureTheory.probReal_univ, smul_eq_mul, one_mul,
    sqrt_sq_eq_abs]

lemma close_const_t0_of_l2_close_const_model_of_mean
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    {μ : ℝ}
    (hμA : gaussianMeasure' n A = μ)
    (t₀ Eclose c : ℝ)
    (ht0 : 0 ≤ t₀)
    (gAff : (Fin n → ℝ) → ℝ)
    (hgAff_const : gAff = fun _ : Fin n → ℝ => c)
    (hgAff01 : ∀ x, 0 ≤ gAff x ∧ gAff x ≤ 1)
    (hgAff_meas : Measurable gAff)
    (hclose :
      l2Dist (n := n)
        (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
        gAff ≤ Eclose) :
    l2Dist (n := n)
      (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
      (fun _ => μ) ≤ 2 * Eclose := by
  have hmean_PtA :
      gaussianMean n (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A)) = μ := by
    calc
      gaussianMean n (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A)) =
          gaussianMean n (gaussianIndicator (n := n) A) := by
        exact ornsteinUhlenbeck'_preserves_mean
          (gaussianIndicator (n := n) A)
          (integrable_gaussianIndicator (n := n) A hA) t₀ ht0
      _ = μ := by
        simpa using gaussianMean_gaussianIndicator (n := n) (A := A) hA |>.trans hμA
  have hmean_gAff : gaussianMean n gAff = c := by
    rw [hgAff_const]
    change (∫ _x : Fin n → ℝ, c ∂ gaussianPi n) = c
    simp [gaussianPi]
  have hmean_diff :
      |μ - c| ≤
        l2Dist (n := n) (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A)) gAff := by
    have h :=
      abs_gaussianMean_sub_le_gaussianL2Distance'_of_range01 (n := n)
        (f := ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
        (g := gAff)
        (hf_range := range01_ornsteinUhlenbeck'_gaussianIndicator (n := n) (A := A) t₀)
        (hg_range := hgAff01)
        (hf_meas := measurable_ornsteinUhlenbeck' (n := n) (t := t₀)
          (f := gaussianIndicator (n := n) A)
          (measurable_gaussianIndicator (n := n) A hA))
        (hg_meas := hgAff_meas)
    have h' :
        |gaussianMean n (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A)) -
            gaussianMean n gAff| ≤
          l2Dist (n := n) (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A)) gAff := by
      simpa [l2Dist] using h
    simpa [hmean_PtA, hmean_gAff, abs_sub_comm] using h'
  have hconst_mu :
      l2Dist (n := n) gAff (fun _ => μ) ≤ Eclose := by
    have habs : |c - μ| ≤ Eclose := by
      have hle := le_trans (by simpa [abs_sub_comm] using hmean_diff) hclose
      simpa [l2Dist, abs_sub_comm] using hle
    simpa [hgAff_const, l2Dist_const_const_eq_abs, abs_sub_comm] using habs
  have htri :=
    gaussianL2Distance'_triangle_of_range01 (n := n)
      (f := ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
      (g := gAff)
      (h := fun _ : Fin n → ℝ => μ)
      (ornsteinUhlenbeck'_gaussianIndicator_integrable (n := n) A hA t₀)
      (by
        refine MeasureTheory.Integrable.of_bound hgAff_meas.aestronglyMeasurable 1 ?_
        filter_upwards with x
        have hx := hgAff01 x
        simpa [Real.norm_eq_abs] using abs_le_one_of_zero_le_le_one hx.1 hx.2)
      (by
        refine MeasureTheory.Integrable.of_bound measurable_const.aestronglyMeasurable (max |μ| 1) ?_
        filter_upwards with x
        have hmax : |μ| ≤ max |μ| 1 := le_max_left _ _
        simp [Real.norm_eq_abs])
      (range01_ornsteinUhlenbeck'_gaussianIndicator (n := n) (A := A) t₀)
      hgAff01
      (fun x => by
        constructor
        · exact le_trans (gaussianMeasure'_nonneg (n := n) A) (by simp [hμA])
        · exact le_trans (by simp [hμA]) (gaussianMeasure'_le_one (n := n) A))
  have hle_tri :
      l2Dist (n := n)
          (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
          (fun _ => μ) ≤
        l2Dist (n := n) (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A)) gAff +
          l2Dist (n := n) gAff (fun _ => μ) := by
    simpa [l2Dist] using htri
  refine le_trans hle_tri ?_
  have hab_le :
      l2Dist (n := n) (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A)) gAff +
          l2Dist (n := n) gAff (fun _ => μ) ≤
        Eclose + Eclose := by
    exact add_le_add hclose hconst_mu
  have hsum : Eclose + Eclose = 2 * Eclose := by ring
  simpa [hsum] using hab_le

lemma close_const_base_of_close_t0_of_mean
    (f : (Fin n → ℝ) → ℝ)
    (μ tBase t₀ α E : ℝ)
    (hf_meas : Measurable f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hμ01 : 0 ≤ μ ∧ μ ≤ 1)
    (htBase : 0 < tBase) (ht0 : 0 < t₀) (htBt0 : tBase < t₀)
    (hα : 0 < α)
    (ht0_le : t₀ ≤ (1 + α) * tBase)
    (hclose :
      l2Dist (n := n) (ornsteinUhlenbeck' n t₀ f) (fun _ => μ) ≤ E) :
    l2Dist (n := n) (ornsteinUhlenbeck' n tBase f) (fun _ => μ) ≤
      E ^ (1 / (1 + α)) := by
  have hpp0 :
      l2Dist (n := n)
          (ornsteinUhlenbeck' n tBase f)
          (ornsteinUhlenbeck' n (tBase + 0) (fun _ : Fin n → ℝ => μ)) ≤
        (l2Dist (n := n)
            (ornsteinUhlenbeck' n t₀ f)
            (ornsteinUhlenbeck' n (t₀ + 0) (fun _ : Fin n → ℝ => μ))) ^
          (1 / (1 + α)) := by
    simpa [l2Dist] using
      (BorellTex.l2Dist_partial_pullback_shift_of_range01 (n := n)
        (f := f) (g := fun _ : Fin n → ℝ => μ)
        (hf_meas := hf_meas) (hg_meas := measurable_const)
        (hf01 := hf01) (hg01 := fun x => hμ01)
        (hs := (show (0 : ℝ) ≤ 0 by exact le_rfl))
        (htBase := htBase) (ht0 := ht0) (htBt0 := htBt0)
        (hα := hα) (ht0_le := ht0_le))
  have hpp :
      l2Dist (n := n)
          (ornsteinUhlenbeck' n tBase f)
          (fun _ : Fin n → ℝ => μ) ≤
        (l2Dist (n := n) (ornsteinUhlenbeck' n t₀ f) (fun _ : Fin n → ℝ => μ)) ^
          (1 / (1 + α)) := by
    simpa [add_zero, ornsteinUhlenbeck'_const] using hpp0
  have hpow_nonneg : 0 ≤ (1 / (1 + α) : ℝ) :=
    one_div_one_add_nonneg_of_pos hα
  have hbound_pow :
      (l2Dist (n := n) (ornsteinUhlenbeck' n t₀ f) (fun _ : Fin n → ℝ => μ)) ^
          (1 / (1 + α)) ≤
        E ^ (1 / (1 + α)) := by
    refine Real.rpow_le_rpow ?_ hclose hpow_nonneg
    exact gaussianL2Distance'_nonneg n _ _
  exact le_trans hpp hbound_pow

lemma close_const_half_t0_of_l2_close_const_model
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hμA : gaussianMeasure' n A = (1 / 2 : ℝ))
    (t₀ Eclose c : ℝ)
    (ht0 : 0 ≤ t₀)
    (gAff : (Fin n → ℝ) → ℝ)
    (hgAff_const : gAff = fun _ : Fin n → ℝ => c)
    (hgAff01 : ∀ x, 0 ≤ gAff x ∧ gAff x ≤ 1)
    (hgAff_meas : Measurable gAff)
    (hclose :
      l2Dist (n := n)
        (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
        gAff ≤ Eclose) :
    l2Dist (n := n)
      (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
      (fun _ => (1 / 2 : ℝ)) ≤ 2 * Eclose := by
  have hmean_PtA :
      gaussianMean n (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A)) = (1 / 2 : ℝ) := by
    calc
      gaussianMean n (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A)) =
          gaussianMean n (gaussianIndicator (n := n) A) := by
        exact ornsteinUhlenbeck'_preserves_mean
          (gaussianIndicator (n := n) A)
          (integrable_gaussianIndicator (n := n) A hA) t₀ ht0
      _ = (1 / 2 : ℝ) := by
        simpa using gaussianMean_gaussianIndicator (n := n) (A := A) hA |>.trans hμA
  have hmean_gAff : gaussianMean n gAff = c := by
    rw [hgAff_const]
    change (∫ _x : Fin n → ℝ, c ∂ gaussianPi n) = c
    simp [gaussianPi]
  have hmean_diff :
      |(1 / 2 : ℝ) - c| ≤
        l2Dist (n := n) (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A)) gAff := by
    have h :=
      abs_gaussianMean_sub_le_gaussianL2Distance'_of_range01 (n := n)
        (f := ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
        (g := gAff)
        (hf_range := range01_ornsteinUhlenbeck'_gaussianIndicator (n := n) (A := A) t₀)
        (hg_range := hgAff01)
        (hf_meas := measurable_ornsteinUhlenbeck' (n := n) (t := t₀)
          (f := gaussianIndicator (n := n) A)
          (measurable_gaussianIndicator (n := n) A hA))
        (hg_meas := hgAff_meas)
    have h' :
        |gaussianMean n (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A)) -
            gaussianMean n gAff| ≤
          l2Dist (n := n) (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A)) gAff := by
      simpa [l2Dist] using h
    simpa [hmean_PtA, hmean_gAff, abs_sub_comm] using h'
  have hconst_half :
      l2Dist (n := n) gAff (fun _ => (1 / 2 : ℝ)) ≤ Eclose := by
    have habs : |c - (1 / 2 : ℝ)| ≤ Eclose := by
      have hle := le_trans (by simpa [abs_sub_comm] using hmean_diff) hclose
      simpa [l2Dist, abs_sub_comm] using hle
    simpa [hgAff_const, l2Dist_const_const_eq_abs, abs_sub_comm] using habs
  have htri :=
    gaussianL2Distance'_triangle_of_range01 (n := n)
      (f := ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
      (g := gAff)
      (h := fun _ : Fin n → ℝ => (1 / 2 : ℝ))
      (ornsteinUhlenbeck'_gaussianIndicator_integrable (n := n) A hA t₀)
      (by
        refine MeasureTheory.Integrable.of_bound hgAff_meas.aestronglyMeasurable 1 ?_
        filter_upwards with x
        have hx := hgAff01 x
        simpa [Real.norm_eq_abs] using abs_le_one_of_zero_le_le_one hx.1 hx.2)
      (by
        refine MeasureTheory.Integrable.of_bound measurable_const.aestronglyMeasurable 1 ?_
        filter_upwards with x
        have : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
        simpa [Real.norm_eq_abs] using this)
      (range01_ornsteinUhlenbeck'_gaussianIndicator (n := n) (A := A) t₀)
      hgAff01
      (fun x => by constructor <;> norm_num)
  have hle_tri :
      l2Dist (n := n)
          (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
          (fun _ => (1 / 2 : ℝ)) ≤
        l2Dist (n := n) (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A)) gAff +
          l2Dist (n := n) gAff (fun _ => (1 / 2 : ℝ)) := by
    simpa [l2Dist] using htri
  refine le_trans hle_tri ?_
  have hab_le :
      l2Dist (n := n) (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A)) gAff +
          l2Dist (n := n) gAff (fun _ => (1 / 2 : ℝ)) ≤
        Eclose + Eclose := by
    exact add_le_add hclose hconst_half
  have hsum : Eclose + Eclose = 2 * Eclose := by ring
  simpa [hsum] using hab_le

lemma close_const_half_base_of_close_t0
    (f : (Fin n → ℝ) → ℝ)
    (tBase t₀ α E : ℝ)
    (hf_meas : Measurable f)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (htBase : 0 < tBase) (ht0 : 0 < t₀) (htBt0 : tBase < t₀)
    (hα : 0 < α)
    (ht0_le : t₀ ≤ (1 + α) * tBase)
    (hclose :
      l2Dist (n := n) (ornsteinUhlenbeck' n t₀ f) (fun _ => (1 / 2 : ℝ)) ≤ E) :
    l2Dist (n := n) (ornsteinUhlenbeck' n tBase f) (fun _ => (1 / 2 : ℝ)) ≤
      E ^ (1 / (1 + α)) := by
  have hpp0 :
      l2Dist (n := n)
          (ornsteinUhlenbeck' n tBase f)
          (ornsteinUhlenbeck' n (tBase + 0) (fun _ : Fin n → ℝ => (1 / 2 : ℝ))) ≤
        (l2Dist (n := n)
            (ornsteinUhlenbeck' n t₀ f)
            (ornsteinUhlenbeck' n (t₀ + 0) (fun _ : Fin n → ℝ => (1 / 2 : ℝ)))) ^
          (1 / (1 + α)) := by
    simpa [l2Dist] using
      (BorellTex.l2Dist_partial_pullback_shift_of_range01 (n := n)
        (f := f) (g := fun _ : Fin n → ℝ => (1 / 2 : ℝ))
        (hf_meas := hf_meas) (hg_meas := measurable_const)
        (hf01 := hf01) (hg01 := fun x => by constructor <;> norm_num)
        (hs := (show (0 : ℝ) ≤ 0 by exact le_rfl))
        (htBase := htBase) (ht0 := ht0) (htBt0 := htBt0)
        (hα := hα) (ht0_le := ht0_le))
  have hpp :
      l2Dist (n := n)
          (ornsteinUhlenbeck' n tBase f)
          (fun _ : Fin n → ℝ => (1 / 2 : ℝ)) ≤
        (l2Dist (n := n) (ornsteinUhlenbeck' n t₀ f) (fun _ : Fin n → ℝ => (1 / 2 : ℝ))) ^
          (1 / (1 + α)) := by
    simpa [add_zero, ornsteinUhlenbeck'_const] using hpp0
  have hpow_nonneg : 0 ≤ (1 / (1 + α) : ℝ) :=
    one_div_one_add_nonneg_of_pos hα
  have hbound_pow :
      (l2Dist (n := n) (ornsteinUhlenbeck' n t₀ f) (fun _ : Fin n → ℝ => (1 / 2 : ℝ))) ^
          (1 / (1 + α)) ≤
        E ^ (1 / (1 + α)) := by
    refine Real.rpow_le_rpow ?_ hclose hpow_nonneg
    exact gaussianL2Distance'_nonneg n _ _
  exact le_trans hpp hbound_pow

lemma section6_l2_reg_cdfAffine_bound_of_moment
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ (1 / 2 : ℝ))
    (t₀ : ℝ) (ht0pos : 0 < t₀)
    (r δ' : ℝ) (hr0 : 0 < r) (hr1 : r < 1)
    (f_reg : (Fin n → ℝ) → ℝ)
    (hf_reg_meas : Measurable f_reg)
    (hf_reg_range : ∀ x, 0 ≤ f_reg x ∧ f_reg x ≤ 1)
    (hf_reg_interior : ∀ x, ε ≤ f_reg x ∧ f_reg x ≤ 1 - ε)
    (hf_reg_smooth : ContDiff ℝ 3 f_reg)
    (hf_reg_grad :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f_reg y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (h_moment :
      gaussianExpectation (n := n) ρ (fun x y =>
        (∑ i : Fin n, (gradient' (v_t t₀ f_reg) x i - gradient' (v_t t₀ f_reg) y i) ^ 2) ^ r) ≤ δ') :
    gaussianL2Distance' n
        (ornsteinUhlenbeck' n t₀ f_reg)
        (fun x => stdNormalCDF (affineOfExpectedGradient (n := n) (v_t t₀ f_reg) x)) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.sqrt (1 / (4 * (1 - ρ))) *
          Real.sqrt ((((2 * k_t t₀) ^ 2) ^ (1 - r)) * δ')) := by
  exact section6_l2_reg_cdfAffine_bound_of_moment_aux
    (n := n) ρ hρ ε hε hε_half t₀ ht0pos r δ' hr0 hr1
    f_reg hf_reg_meas hf_reg_range hf_reg_interior hf_reg_smooth hf_reg_grad h_moment

lemma closeTR_le_sameTimeWitnessKminMixed_paper_of_close_base
    (A B : Set (Fin n → ℝ))
    (tBase s α Cmm η ηreg ρ t₀ r δ Δ δ' δPrimeKmin Eclose : ℝ)
    (hα : 0 < α)
    (hδPrimeKmin : δ' ≤ δPrimeKmin)
    (hEclose_def : Eclose = section6_paperMomentEclose ηreg ρ t₀ r δ')
    (hEclose_nonneg : 0 ≤ Eclose)
    (hCmm_nonneg : 0 ≤ (1 + Cmm))
    (hRHS :
      ((1 + Cmm) * section6_paperMomentEclose ηreg ρ t₀ r δPrimeKmin) ^ ((1 + α)⁻¹ : ℝ) =
        (1 + Cmm) ^ ((1 + α)⁻¹ : ℝ) *
          section6_paperMomentCloseTRKmin_paper ηreg ρ tBase t₀ r α Δ)
    (hwit :
      section6_paperMomentCloseTRKmin_paper ηreg ρ tBase t₀ r α Δ =
        section6_paperSameTimeWitnessKminMixed_paper η ρ t₀ α δ)
    (hclose_base :
      l2Dist (ornsteinUhlenbeck' n tBase (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (tBase + s) (gaussianIndicator (n := n) B)) ≤
          ((1 + Cmm) * Eclose) ^ (1 / (1 + α)))
    (hbase :
      (1 + Cmm) =
        (1 + max
              ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                (1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + s))))) 8)) :
    l2Dist (ornsteinUhlenbeck' n tBase (gaussianIndicator (n := n) A))
      (ornsteinUhlenbeck' n (tBase + s) (gaussianIndicator (n := n) B)) ≤
        (1 + max
              ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                (1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + s))))) 8) ^ (1 / (1 + α)) *
          section6_paperSameTimeWitnessKminMixed_paper η ρ t₀ α δ := by
  have hEclose_le :
      section6_paperMomentEclose ηreg ρ t₀ r δ' ≤
        section6_paperMomentEclose ηreg ρ t₀ r δPrimeKmin :=
    section6_paperMomentEclose_le_of_deltaPrime_le hδPrimeKmin
  have hEclose_le' :
      Eclose ≤ section6_paperMomentEclose ηreg ρ t₀ r δPrimeKmin := by
    simpa [hEclose_def] using hEclose_le
  have hEcloseKmin_nonneg :
      0 ≤ section6_paperMomentEclose ηreg ρ t₀ r δPrimeKmin :=
    section6_paperMomentEclose_nonneg (η := ηreg) (ρ := ρ) (t := t₀) (r := r)
      (δPrime := δPrimeKmin)
  have hscale_le :
      (1 + Cmm) * Eclose ≤
        (1 + Cmm) * section6_paperMomentEclose ηreg ρ t₀ r δPrimeKmin :=
    mul_le_mul_of_nonneg_left hEclose_le' hCmm_nonneg
  have hexp_nonneg : (0 : ℝ) ≤ (1 / (1 + α) : ℝ) :=
    one_div_one_add_nonneg_of_pos hα
  have hpow_le :
      ((1 + Cmm) * Eclose) ^ (1 / (1 + α)) ≤
        ((1 + Cmm) * section6_paperMomentEclose ηreg ρ t₀ r δPrimeKmin) ^ (1 / (1 + α)) := by
    have hnonneg : 0 ≤ (1 + Cmm) * Eclose := mul_nonneg hCmm_nonneg hEclose_nonneg
    exact Real.rpow_le_rpow hnonneg hscale_le hexp_nonneg
  have hclose_base_le :
      l2Dist (ornsteinUhlenbeck' n tBase (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (tBase + s) (gaussianIndicator (n := n) B)) ≤
          ((1 + Cmm) * section6_paperMomentEclose ηreg ρ t₀ r δPrimeKmin) ^ (1 / (1 + α)) := by
    exact le_trans hclose_base hpow_le
  have hclose_base_le' :
      l2Dist (ornsteinUhlenbeck' n tBase (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (tBase + s) (gaussianIndicator (n := n) B)) ≤
        (1 + Cmm) ^ ((1 + α)⁻¹ : ℝ) *
          section6_paperMomentCloseTRKmin_paper ηreg ρ tBase t₀ r α Δ := by
    simpa [hRHS] using hclose_base_le
  simpa [hbase, hwit]
    using hclose_base_le'

lemma section6_paperMomentCloseTRKmin_paper_mul_rpow
    (C ηreg ρ tBase t₀ r α Δ : ℝ)
    (hC_nonneg : 0 ≤ C) :
    (C * section6_paperMomentEclose ηreg ρ t₀ r
        (section6_paperMomentDeltaPrimeKmin ρ r tBase ηreg Δ)) ^ (1 / (1 + α)) =
      C ^ (1 / (1 + α)) *
        section6_paperMomentCloseTRKmin_paper ηreg ρ tBase t₀ r α Δ := by
  unfold section6_paperMomentCloseTRKmin_paper section6_paperMomentCloseTR_paper
  simpa using
    (Real.mul_rpow
      (x := C)
      (y := section6_paperMomentEclose ηreg ρ t₀ r
        (section6_paperMomentDeltaPrimeKmin ρ r tBase ηreg Δ))
      (z := (1 / (1 + α)))
      hC_nonneg
      (section6_paperMomentEclose_nonneg (η := ηreg) (ρ := ρ) (t := t₀) (r := r)
        (δPrime := section6_paperMomentDeltaPrimeKmin ρ r tBase ηreg Δ)))

lemma closeTR_le_sameTimeWitnessKminMixed_paper_of_close_base'
    (A B : Set (Fin n → ℝ))
    (tBase s α Cmm η ηreg ρ t₀ r δ Δ δ' Eclose : ℝ)
    (hα : 0 < α)
    (hδPrimeKmin : δ' ≤ section6_paperMomentDeltaPrimeKmin ρ r tBase ηreg Δ)
    (hEclose_def : Eclose = section6_paperMomentEclose ηreg ρ t₀ r δ')
    (hEclose_nonneg : 0 ≤ Eclose)
    (hCmm_nonneg : 0 ≤ (1 + Cmm))
    (hwit :
      section6_paperMomentCloseTRKmin_paper ηreg ρ tBase t₀ r α Δ =
        section6_paperSameTimeWitnessKminMixed_paper η ρ t₀ α δ)
    (hclose_base :
      l2Dist (ornsteinUhlenbeck' n tBase (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (tBase + s) (gaussianIndicator (n := n) B)) ≤
          ((1 + Cmm) * Eclose) ^ (1 / (1 + α)))
    (hbase :
      (1 + Cmm) =
        (1 + max
              ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                (1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + s))))) 8)) :
    l2Dist (ornsteinUhlenbeck' n tBase (gaussianIndicator (n := n) A))
      (ornsteinUhlenbeck' n (tBase + s) (gaussianIndicator (n := n) B)) ≤
        (1 + max
              ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                (1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + s))))) 8) ^ (1 / (1 + α)) *
          section6_paperSameTimeWitnessKminMixed_paper η ρ t₀ α δ := by
  have hRHS :
      ((1 + Cmm) * section6_paperMomentEclose ηreg ρ t₀ r
        (section6_paperMomentDeltaPrimeKmin ρ r tBase ηreg Δ)) ^ ((1 + α)⁻¹ : ℝ) =
        (1 + Cmm) ^ ((1 + α)⁻¹ : ℝ) *
          section6_paperMomentCloseTRKmin_paper ηreg ρ tBase t₀ r α Δ := by
    simpa using section6_paperMomentCloseTRKmin_paper_mul_rpow
      (C := 1 + Cmm) (ηreg := ηreg) (ρ := ρ) (tBase := tBase) (t₀ := t₀)
      (r := r) (α := α) (Δ := Δ) hCmm_nonneg
  simpa using closeTR_le_sameTimeWitnessKminMixed_paper_of_close_base
    (n := n) (A := A) (B := B)
    (tBase := tBase) (s := s) (α := α) (Cmm := Cmm)
    (η := η) (ηreg := ηreg) (ρ := ρ) (t₀ := t₀) (r := r)
    (δ := δ) (Δ := Δ) (δ' := δ')
    (δPrimeKmin := section6_paperMomentDeltaPrimeKmin ρ r tBase ηreg Δ) (Eclose := Eclose)
    hα hδPrimeKmin hEclose_def hEclose_nonneg hCmm_nonneg hRHS hwit hclose_base hbase

lemma closeTR_le_explicit_sameTimeWitnessKminMixed
    (A B : Set (Fin n → ℝ))
    (tBase t₀ s α η ηreg ρ r δ Δ δ' Eclose cOU Cmm : ℝ)
    (hα : 0 < α)
    (hδPrimeKmin : δ' ≤ section6_paperMomentDeltaPrimeKmin ρ r tBase ηreg Δ)
    (hEclose_def : Eclose = section6_paperMomentEclose ηreg ρ t₀ r δ')
    (hEclose_nonneg : 0 ≤ Eclose)
    (hηreg : ηreg = min η (1 / 4 : ℝ))
    (hpaperBase : section6_paperBaseTime ρ = tBase)
    (hpaperR : section6_paperR ρ = r)
    (hpaperDelta : section6_paperDelta α ρ δ η = Δ)
    (hcOU :
      cOU =
        (8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
          (1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + s)))))
    (hCmm : Cmm = max cOU 8)
    (hclose_base :
      l2Dist (ornsteinUhlenbeck' n tBase (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (tBase + s) (gaussianIndicator (n := n) B)) ≤
          ((1 + Cmm) * Eclose) ^ (1 / (1 + α))) :
    l2Dist (ornsteinUhlenbeck' n tBase (gaussianIndicator (n := n) A))
      (ornsteinUhlenbeck' n (tBase + s) (gaussianIndicator (n := n) B)) ≤
        (1 + max
              ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                (1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + s))))) 8) ^ (1 / (1 + α)) *
          section6_paperSameTimeWitnessKminMixed_paper η ρ t₀ α δ := by
  have hCmm_nonneg : 0 ≤ (1 + Cmm) := by
    rw [hCmm]
    exact nonneg_one_add_max_eight cOU
  have hbase :
      (1 + Cmm) =
        (1 + max
              ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                (1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + s))))) 8) := by
    simp [hCmm, hcOU]
  have hwit :
      section6_paperMomentCloseTRKmin_paper ηreg ρ tBase t₀ r α Δ =
        section6_paperSameTimeWitnessKminMixed_paper η ρ t₀ α δ := by
    rw [hηreg]
    simp [section6_paperSameTimeWitnessKminMixed_paper, section6_paperMomentCloseTRKmin_paper,
      section6_paperMomentCloseTR_paper, hpaperBase, hpaperR, hpaperDelta]
  simpa using closeTR_le_sameTimeWitnessKminMixed_paper_of_close_base'
    (n := n) (A := A) (B := B)
    (tBase := tBase) (s := s) (α := α) (Cmm := Cmm)
    (η := η) (ηreg := ηreg) (ρ := ρ) (t₀ := t₀) (r := r)
    (δ := δ) (Δ := Δ) (δ' := δ') (Eclose := Eclose)
    hα hδPrimeKmin hEclose_def hEclose_nonneg hCmm_nonneg hwit hclose_base hbase

lemma closeTR_le_sameTimeWitnessKminMixed_paper_of_close_base'_of_mean
    (A B : Set (Fin n → ℝ))
    (μ tBase s α Cmm η ηreg ρ t₀ r δ Δ δ' Eclose : ℝ)
    (hα : 0 < α)
    (hδPrimeKmin : δ' ≤ section6_paperMomentDeltaPrimeKmin_of_mean ρ r tBase μ ηreg Δ)
    (hEclose_def : Eclose = section6_paperMomentEclose ηreg ρ t₀ r δ')
    (hEclose_nonneg : 0 ≤ Eclose)
    (hCmm_nonneg : 0 ≤ (1 + Cmm))
    (hwit :
      section6_paperMomentCloseTRKmin_paper_of_mean μ ηreg ρ tBase t₀ r α Δ =
        section6_paperSameTimeWitnessKminMixed_paper_of_mean μ η ρ t₀ α δ)
    (hclose_base :
      l2Dist (ornsteinUhlenbeck' n tBase (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (tBase + s) (gaussianIndicator (n := n) B)) ≤
          ((1 + Cmm) * Eclose) ^ (1 / (1 + α)))
    (hbase :
      (1 + Cmm) =
        (1 + max
              ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                (1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + s))))) 8)) :
    l2Dist (ornsteinUhlenbeck' n tBase (gaussianIndicator (n := n) A))
      (ornsteinUhlenbeck' n (tBase + s) (gaussianIndicator (n := n) B)) ≤
        (1 + max
              ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                (1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + s))))) 8) ^ (1 / (1 + α)) *
          section6_paperSameTimeWitnessKminMixed_paper_of_mean μ η ρ t₀ α δ := by
  have hRHS :
      ((1 + Cmm) * section6_paperMomentEclose ηreg ρ t₀ r
        (section6_paperMomentDeltaPrimeKmin_of_mean ρ r tBase μ ηreg Δ)) ^ ((1 + α)⁻¹ : ℝ) =
        (1 + Cmm) ^ ((1 + α)⁻¹ : ℝ) *
          section6_paperMomentCloseTRKmin_paper_of_mean μ ηreg ρ tBase t₀ r α Δ := by
    unfold section6_paperMomentCloseTRKmin_paper_of_mean section6_paperMomentCloseTR_paper
    simpa using
      (Real.mul_rpow
        (x := 1 + Cmm)
        (y := section6_paperMomentEclose ηreg ρ t₀ r
          (section6_paperMomentDeltaPrimeKmin_of_mean ρ r tBase μ ηreg Δ))
        (z := ((1 + α)⁻¹ : ℝ))
        hCmm_nonneg
        (section6_paperMomentEclose_nonneg (η := ηreg) (ρ := ρ) (t := t₀) (r := r)
          (δPrime := section6_paperMomentDeltaPrimeKmin_of_mean ρ r tBase μ ηreg Δ)))
  have hEclose_le :
      section6_paperMomentEclose ηreg ρ t₀ r δ' ≤
        section6_paperMomentEclose ηreg ρ t₀ r
          (section6_paperMomentDeltaPrimeKmin_of_mean ρ r tBase μ ηreg Δ) :=
    section6_paperMomentEclose_le_of_deltaPrime_le hδPrimeKmin
  have hEclose_le' :
      Eclose ≤ section6_paperMomentEclose ηreg ρ t₀ r
        (section6_paperMomentDeltaPrimeKmin_of_mean ρ r tBase μ ηreg Δ) := by
    simpa [hEclose_def] using hEclose_le
  have hpow_nonneg : 0 ≤ ((1 + α)⁻¹ : ℝ) := by
    simpa [one_div] using one_div_one_add_nonneg_of_pos hα
  have hclose_le :
      l2Dist (ornsteinUhlenbeck' n tBase (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (tBase + s) (gaussianIndicator (n := n) B)) ≤
        ((1 + Cmm) *
          section6_paperMomentEclose ηreg ρ t₀ r
            (section6_paperMomentDeltaPrimeKmin_of_mean ρ r tBase μ ηreg Δ)) ^
          ((1 + α)⁻¹ : ℝ) := by
    refine le_trans hclose_base ?_
    have hmul_le :
        ((1 + Cmm) * Eclose) ^ ((1 + α)⁻¹ : ℝ) ≤
          ((1 + Cmm) *
            section6_paperMomentEclose ηreg ρ t₀ r
              (section6_paperMomentDeltaPrimeKmin_of_mean ρ r tBase μ ηreg Δ)) ^
            ((1 + α)⁻¹ : ℝ) := by
      refine Real.rpow_le_rpow ?_ ?_ hpow_nonneg
      · exact mul_nonneg hCmm_nonneg hEclose_nonneg
      · exact mul_le_mul_of_nonneg_left hEclose_le' hCmm_nonneg
    simpa [one_div] using hmul_le
  have hclose_le' :
      l2Dist (ornsteinUhlenbeck' n tBase (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (tBase + s) (gaussianIndicator (n := n) B)) ≤
        (1 + Cmm) ^ (1 / (1 + α)) *
          section6_paperMomentCloseTRKmin_paper_of_mean μ ηreg ρ tBase t₀ r α Δ := by
    calc
      l2Dist (ornsteinUhlenbeck' n tBase (gaussianIndicator (n := n) A))
          (ornsteinUhlenbeck' n (tBase + s) (gaussianIndicator (n := n) B)) ≤
          ((1 + Cmm) *
            section6_paperMomentEclose ηreg ρ t₀ r
              (section6_paperMomentDeltaPrimeKmin_of_mean ρ r tBase μ ηreg Δ)) ^
            ((1 + α)⁻¹ : ℝ) := hclose_le
      _ = (1 + Cmm) ^ (1 / (1 + α)) *
            section6_paperMomentCloseTRKmin_paper_of_mean μ ηreg ρ tBase t₀ r α Δ := by
          simpa [one_div] using hRHS
  rw [← hbase]
  simpa [hwit] using hclose_le'

lemma closeTR_le_explicit_sameTimeWitnessKminMixed_of_mean
    (A B : Set (Fin n → ℝ))
    (μ tBase t₀ s α η ηreg ρ r δ Δ δ' Eclose cOU Cmm : ℝ)
    (hα : 0 < α)
    (hδPrimeKmin : δ' ≤ section6_paperMomentDeltaPrimeKmin_of_mean ρ r tBase μ ηreg Δ)
    (hEclose_def : Eclose = section6_paperMomentEclose ηreg ρ t₀ r δ')
    (hEclose_nonneg : 0 ≤ Eclose)
    (hηreg : ηreg = min η (μ * (1 - μ)))
    (hpaperBase : section6_paperBaseTime ρ = tBase)
    (hpaperR : section6_paperR ρ = r)
    (hpaperDelta : section6_paperDelta α ρ δ η = Δ)
    (hcOU :
      cOU =
        (8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
          (1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + s)))))
    (hCmm : Cmm = max cOU 8)
    (hclose_base :
      l2Dist (ornsteinUhlenbeck' n tBase (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (tBase + s) (gaussianIndicator (n := n) B)) ≤
          ((1 + Cmm) * Eclose) ^ (1 / (1 + α))) :
    l2Dist (ornsteinUhlenbeck' n tBase (gaussianIndicator (n := n) A))
      (ornsteinUhlenbeck' n (tBase + s) (gaussianIndicator (n := n) B)) ≤
        (1 + max
              ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                (1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + s))))) 8) ^ (1 / (1 + α)) *
          section6_paperSameTimeWitnessKminMixed_paper_of_mean μ η ρ t₀ α δ := by
  have hCmm_nonneg : 0 ≤ (1 + Cmm) := by
    rw [hCmm]
    exact nonneg_one_add_max_eight cOU
  have hbase :
      (1 + Cmm) =
        (1 + max
              ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                (1 / Real.sqrt (1 - Real.exp (-2 * (t₀ + s))))) 8) := by
    simp [hCmm, hcOU]
  have hwit :
      section6_paperMomentCloseTRKmin_paper_of_mean μ ηreg ρ tBase t₀ r α Δ =
        section6_paperSameTimeWitnessKminMixed_paper_of_mean μ η ρ t₀ α δ := by
    rw [hηreg]
    simp [section6_paperSameTimeWitnessKminMixed_paper_of_mean,
      section6_paperMomentCloseTRKmin_paper_of_mean, section6_paperMomentCloseTR_paper,
      hpaperBase, hpaperR, hpaperDelta]
  simpa using closeTR_le_sameTimeWitnessKminMixed_paper_of_close_base'_of_mean
    (n := n) (A := A) (B := B) (μ := μ)
    (tBase := tBase) (s := s) (α := α) (Cmm := Cmm)
    (η := η) (ηreg := ηreg) (ρ := ρ) (t₀ := t₀) (r := r)
    (δ := δ) (Δ := Δ) (δ' := δ') (Eclose := Eclose)
    hα hδPrimeKmin hEclose_def hEclose_nonneg hCmm_nonneg hwit hclose_base hbase

lemma close_const_le_explicit_sameTimeWitnessKminMixed_of_mean
    (f : (Fin n → ℝ) → ℝ)
    (μ tBase t₀ α η ηreg ρ r δ Δ δ' Eclose : ℝ)
    (hα : 0 < α)
    (hδPrimeKmin : δ' ≤ section6_paperMomentDeltaPrimeKmin_of_mean ρ r tBase μ ηreg Δ)
    (hEclose_def : Eclose = section6_paperMomentEclose ηreg ρ t₀ r δ')
    (hEclose_nonneg : 0 ≤ Eclose)
    (hηreg : ηreg = min η (μ * (1 - μ)))
    (hpaperBase : section6_paperBaseTime ρ = tBase)
    (hpaperR : section6_paperR ρ = r)
    (hpaperDelta : section6_paperDelta α ρ δ η = Δ)
    (hclose_base :
      l2Dist (n := n) (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) f)
        (fun _ => μ) ≤
          (2 * Eclose) ^ (1 / (1 + α))) :
    l2Dist (n := n) (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) f)
      (fun _ => μ) ≤
        (1 + max
              ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8) ^ (1 / (1 + α)) *
          section6_paperSameTimeWitnessKminMixed_paper_of_mean μ η ρ t₀ α δ := by
  have hEclose_le :
      section6_paperMomentEclose ηreg ρ t₀ r δ' ≤
        section6_paperMomentEclose ηreg ρ t₀ r
          (section6_paperMomentDeltaPrimeKmin_of_mean ρ r tBase μ ηreg Δ) :=
    section6_paperMomentEclose_le_of_deltaPrime_le hδPrimeKmin
  have hEclose_le' :
      Eclose ≤ section6_paperMomentEclose ηreg ρ t₀ r
        (section6_paperMomentDeltaPrimeKmin_of_mean ρ r tBase μ ηreg Δ) := by
    simpa [hEclose_def] using hEclose_le
  have hEcloseKmin_nonneg :
      0 ≤ section6_paperMomentEclose ηreg ρ t₀ r
        (section6_paperMomentDeltaPrimeKmin_of_mean ρ r tBase μ ηreg Δ) :=
    section6_paperMomentEclose_nonneg (η := ηreg) (ρ := ρ) (t := t₀) (r := r)
      (δPrime := section6_paperMomentDeltaPrimeKmin_of_mean ρ r tBase μ ηreg Δ)
  have hscale_nonneg :
      0 ≤ (1 + max
            ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
              (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8) := by
    exact nonneg_one_add_max_eight _
  have h2_le :
      (2 : ℝ) ≤ (1 + max
        ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
          (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8) := by
    exact two_le_one_add_max_eight _
  have hmul_le :
      2 * Eclose ≤
        (1 + max
              ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8) *
          section6_paperMomentEclose ηreg ρ t₀ r
            (section6_paperMomentDeltaPrimeKmin_of_mean ρ r tBase μ ηreg Δ) := by
    have hleft :
        2 * Eclose ≤
          (1 + max
                ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                  (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8) *
            Eclose := by
      exact mul_le_mul_of_nonneg_right h2_le hEclose_nonneg
    have hright :
        (1 + max
              ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8) *
            Eclose ≤
          (1 + max
                ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                  (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8) *
            section6_paperMomentEclose ηreg ρ t₀ r
              (section6_paperMomentDeltaPrimeKmin_of_mean ρ r tBase μ ηreg Δ) := by
      exact mul_le_mul_of_nonneg_left hEclose_le' hscale_nonneg
    exact le_trans hleft hright
  have hpow_nonneg : 0 ≤ (1 / (1 + α) : ℝ) :=
    one_div_one_add_nonneg_of_pos hα
  have hpow_le :
      (2 * Eclose) ^ (1 / (1 + α)) ≤
        ((1 + max
              ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8) *
          section6_paperMomentEclose ηreg ρ t₀ r
            (section6_paperMomentDeltaPrimeKmin_of_mean ρ r tBase μ ηreg Δ)) ^
          (1 / (1 + α)) := by
    have hnonneg : 0 ≤ 2 * Eclose := mul_nonneg (by norm_num) hEclose_nonneg
    exact Real.rpow_le_rpow hnonneg hmul_le hpow_nonneg
  have hclose_le :
      l2Dist (n := n) (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) f)
        (fun _ => μ) ≤
          ((1 + max
                ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                  (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8) *
            section6_paperMomentEclose ηreg ρ t₀ r
              (section6_paperMomentDeltaPrimeKmin_of_mean ρ r tBase μ ηreg Δ)) ^
            (1 / (1 + α)) := by
    exact le_trans hclose_base hpow_le
  have hRHS :
        ((1 + max
              ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8) *
          section6_paperMomentEclose ηreg ρ t₀ r
            (section6_paperMomentDeltaPrimeKmin_of_mean ρ r tBase μ ηreg Δ)) ^ (1 / (1 + α)) =
        (1 + max
              ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8) ^ (1 / (1 + α)) *
          section6_paperMomentCloseTRKmin_paper_of_mean μ ηreg ρ tBase t₀ r α Δ := by
    unfold section6_paperMomentCloseTRKmin_paper_of_mean section6_paperMomentCloseTR_paper
    simpa using
      (Real.mul_rpow
        (x := 1 + max
          ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
            (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8)
        (y := section6_paperMomentEclose ηreg ρ t₀ r
          (section6_paperMomentDeltaPrimeKmin_of_mean ρ r tBase μ ηreg Δ))
        (z := (1 / (1 + α)))
        (nonneg_one_add_max_eight _)
        (section6_paperMomentEclose_nonneg (η := ηreg) (ρ := ρ) (t := t₀) (r := r)
          (δPrime := section6_paperMomentDeltaPrimeKmin_of_mean ρ r tBase μ ηreg Δ)))
  have hwit :
      section6_paperMomentCloseTRKmin_paper_of_mean μ ηreg ρ tBase t₀ r α Δ =
        section6_paperSameTimeWitnessKminMixed_paper_of_mean μ η ρ t₀ α δ := by
    rw [hηreg]
    simp [section6_paperSameTimeWitnessKminMixed_paper_of_mean,
      section6_paperMomentCloseTRKmin_paper_of_mean,
      section6_paperMomentCloseTR_paper, hpaperBase, hpaperR, hpaperDelta]
  have hclose_le' :
      l2Dist (n := n) (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) f)
        (fun _ => μ) ≤
        (1 + max
              ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8) ^ (1 / (1 + α)) *
          section6_paperMomentCloseTRKmin_paper_of_mean μ ηreg ρ tBase t₀ r α Δ := by
    rw [← hRHS]
    exact hclose_le
  simpa [hwit]
    using hclose_le'

lemma close_const_half_le_sameTimeWitnessKminMixed_paper_of_close_base
    (f : (Fin n → ℝ) → ℝ)
    (tBase α η ηreg ρ t₀ r δ Δ δ' δPrimeKmin Eclose : ℝ)
    (hα : 0 < α)
    (hδPrimeKmin : δ' ≤ δPrimeKmin)
    (hEclose_def : Eclose = section6_paperMomentEclose ηreg ρ t₀ r δ')
    (hEclose_nonneg : 0 ≤ Eclose)
    (hRHS :
      ((1 + max
            ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
              (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8) *
          section6_paperMomentEclose ηreg ρ t₀ r δPrimeKmin) ^ (1 / (1 + α)) =
        (1 + max
              ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8) ^ (1 / (1 + α)) *
          section6_paperMomentCloseTRKmin_paper ηreg ρ tBase t₀ r α Δ)
    (hwit :
      section6_paperMomentCloseTRKmin_paper ηreg ρ tBase t₀ r α Δ =
        section6_paperSameTimeWitnessKminMixed_paper η ρ t₀ α δ)
    (hclose_base :
      l2Dist (n := n) (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) f)
        (fun _ => (1 / 2 : ℝ)) ≤
          (2 * Eclose) ^ (1 / (1 + α))) :
    l2Dist (n := n) (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) f)
      (fun _ => (1 / 2 : ℝ)) ≤
        (1 + max
              ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8) ^ (1 / (1 + α)) *
          section6_paperSameTimeWitnessKminMixed_paper η ρ t₀ α δ := by
  have hEclose_le :
      section6_paperMomentEclose ηreg ρ t₀ r δ' ≤
        section6_paperMomentEclose ηreg ρ t₀ r δPrimeKmin :=
    section6_paperMomentEclose_le_of_deltaPrime_le hδPrimeKmin
  have hEclose_le' :
      Eclose ≤ section6_paperMomentEclose ηreg ρ t₀ r δPrimeKmin := by
    simpa [hEclose_def] using hEclose_le
  have hEcloseKmin_nonneg :
      0 ≤ section6_paperMomentEclose ηreg ρ t₀ r δPrimeKmin :=
    section6_paperMomentEclose_nonneg (η := ηreg) (ρ := ρ) (t := t₀) (r := r)
      (δPrime := δPrimeKmin)
  have hscale_nonneg :
      0 ≤ (1 + max
            ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
              (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8) := by
    exact nonneg_one_add_max_eight _
  have h2_le :
      (2 : ℝ) ≤ (1 + max
        ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
          (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8) := by
    exact two_le_one_add_max_eight _
  have hmul_le :
      2 * Eclose ≤
        (1 + max
              ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8) *
          section6_paperMomentEclose ηreg ρ t₀ r δPrimeKmin := by
    have hleft :
        2 * Eclose ≤
          (1 + max
                ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                  (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8) *
            Eclose := by
      exact mul_le_mul_of_nonneg_right h2_le hEclose_nonneg
    have hright :
        (1 + max
              ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8) *
            Eclose ≤
          (1 + max
                ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                  (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8) *
            section6_paperMomentEclose ηreg ρ t₀ r δPrimeKmin := by
      exact mul_le_mul_of_nonneg_left hEclose_le' hscale_nonneg
    exact le_trans hleft hright
  have hpow_nonneg : 0 ≤ (1 / (1 + α) : ℝ) :=
    one_div_one_add_nonneg_of_pos hα
  have hpow_le :
      (2 * Eclose) ^ (1 / (1 + α)) ≤
        ((1 + max
              ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8) *
          section6_paperMomentEclose ηreg ρ t₀ r δPrimeKmin) ^ (1 / (1 + α)) := by
    have hnonneg : 0 ≤ 2 * Eclose := mul_nonneg (by norm_num) hEclose_nonneg
    exact Real.rpow_le_rpow hnonneg hmul_le hpow_nonneg
  have hclose_le :
      l2Dist (n := n) (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) f)
        (fun _ => (1 / 2 : ℝ)) ≤
          ((1 + max
                ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                  (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8) *
            section6_paperMomentEclose ηreg ρ t₀ r δPrimeKmin) ^ (1 / (1 + α)) := by
    exact le_trans hclose_base hpow_le
  have hclose_le' :
      l2Dist (n := n) (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) f)
        (fun _ => (1 / 2 : ℝ)) ≤
        (1 + max
              ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8) ^ (1 / (1 + α)) *
          section6_paperMomentCloseTRKmin_paper ηreg ρ tBase t₀ r α Δ := by
    rw [← hRHS]
    exact hclose_le
  simpa [hwit] using hclose_le'

lemma close_const_half_le_sameTimeWitnessKminMixed_paper_of_close_base'
    (f : (Fin n → ℝ) → ℝ)
    (tBase α η ηreg ρ t₀ r δ Δ δ' Eclose : ℝ)
    (hα : 0 < α)
    (hδPrimeKmin : δ' ≤ section6_paperMomentDeltaPrimeKmin ρ r tBase ηreg Δ)
    (hEclose_def : Eclose = section6_paperMomentEclose ηreg ρ t₀ r δ')
    (hEclose_nonneg : 0 ≤ Eclose)
    (hwit :
      section6_paperMomentCloseTRKmin_paper ηreg ρ tBase t₀ r α Δ =
        section6_paperSameTimeWitnessKminMixed_paper η ρ t₀ α δ)
    (hclose_base :
      l2Dist (n := n) (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) f)
        (fun _ => (1 / 2 : ℝ)) ≤
          (2 * Eclose) ^ (1 / (1 + α))) :
    l2Dist (n := n) (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) f)
      (fun _ => (1 / 2 : ℝ)) ≤
        (1 + max
              ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8) ^ (1 / (1 + α)) *
          section6_paperSameTimeWitnessKminMixed_paper η ρ t₀ α δ := by
  have hRHS :
      ((1 + max
            ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
              (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8) *
          section6_paperMomentEclose ηreg ρ t₀ r
            (section6_paperMomentDeltaPrimeKmin ρ r tBase ηreg Δ)) ^ (1 / (1 + α)) =
        (1 + max
              ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8) ^ (1 / (1 + α)) *
          section6_paperMomentCloseTRKmin_paper ηreg ρ tBase t₀ r α Δ := by
    simpa using section6_paperMomentCloseTRKmin_paper_mul_rpow
      (C := 1 + max
        ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
          (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8)
      (ηreg := ηreg) (ρ := ρ) (tBase := tBase) (t₀ := t₀)
      (r := r) (α := α) (Δ := Δ)
      (nonneg_one_add_max_eight _)
  simpa using close_const_half_le_sameTimeWitnessKminMixed_paper_of_close_base
    (n := n) (f := f) (tBase := tBase) (α := α)
    (η := η) (ηreg := ηreg) (ρ := ρ) (t₀ := t₀) (r := r)
    (δ := δ) (Δ := Δ) (δ' := δ')
    (δPrimeKmin := section6_paperMomentDeltaPrimeKmin ρ r tBase ηreg Δ) (Eclose := Eclose)
    hα hδPrimeKmin hEclose_def hEclose_nonneg hRHS hwit hclose_base

lemma close_const_half_le_explicit_sameTimeWitnessKminMixed
    (f : (Fin n → ℝ) → ℝ)
    (tBase t₀ α η ηreg ρ r δ Δ δ' Eclose : ℝ)
    (hα : 0 < α)
    (hδPrimeKmin : δ' ≤ section6_paperMomentDeltaPrimeKmin ρ r tBase ηreg Δ)
    (hEclose_def : Eclose = section6_paperMomentEclose ηreg ρ t₀ r δ')
    (hEclose_nonneg : 0 ≤ Eclose)
    (hηreg : ηreg = min η (1 / 4 : ℝ))
    (hpaperBase : section6_paperBaseTime ρ = tBase)
    (hpaperR : section6_paperR ρ = r)
    (hpaperDelta : section6_paperDelta α ρ δ η = Δ)
    (hclose_base :
      l2Dist (n := n) (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) f)
        (fun _ => (1 / 2 : ℝ)) ≤
          (2 * Eclose) ^ (1 / (1 + α))) :
    l2Dist (n := n) (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) f)
      (fun _ => (1 / 2 : ℝ)) ≤
        (1 + max
              ((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
                (1 / Real.sqrt (1 - Real.exp (-2 * t₀)))) 8) ^ (1 / (1 + α)) *
          section6_paperSameTimeWitnessKminMixed_paper η ρ t₀ α δ := by
  have hwit :
      section6_paperMomentCloseTRKmin_paper ηreg ρ tBase t₀ r α Δ =
        section6_paperSameTimeWitnessKminMixed_paper η ρ t₀ α δ := by
    rw [hηreg]
    simp [section6_paperSameTimeWitnessKminMixed_paper, section6_paperMomentCloseTRKmin_paper,
      section6_paperMomentCloseTR_paper, hpaperBase, hpaperR, hpaperDelta]
  simpa using close_const_half_le_sameTimeWitnessKminMixed_paper_of_close_base'
    (n := n) (f := f) (tBase := tBase) (α := α)
    (η := η) (ηreg := ηreg) (ρ := ρ) (t₀ := t₀) (r := r)
    (δ := δ) (Δ := Δ) (δ' := δ') (Eclose := Eclose)
    hα hδPrimeKmin hEclose_def hEclose_nonneg hwit hclose_base

lemma smallS_symmDiff_bound_of_parallel_halfspace
    (A B : Set (Fin n → ℝ))
    (t s εcloseTR δ : ℝ)
    (hA : MeasurableSet A) (hB : IsHalfspace B)
    {μ : ℝ}
    (hAμ : gaussianMeasure' n A = μ)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1)
    (ht : 0 < t)
    (hs : 0 < s)
    (hεclose_nonneg : 0 ≤ εcloseTR)
    (hδ_nonneg : 0 ≤ δ)
    (hvol : gaussianMeasure' n A = gaussianMeasure' n B)
    (hparallel :
      ∃ (a0 : Fin n → ℝ) (b0 c0 : ℝ),
        B = {x | ∑ i : Fin n, a0 i * x i ≥ b0} ∧
        B = {x | ∑ i : Fin n, a0 i * x i ≥ c0})
    (hclose :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (t + s) (gaussianIndicator (n := n) B)) ≤ εcloseTR)
    (hcross :
      gaussianMean n (fun x => gaussianIndicator (n := n) A x *
        ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A) x) ≥
      gaussianMean n (fun x => gaussianIndicator (n := n) B x *
            ornsteinUhlenbeck' n t (gaussianIndicator (n := n) B) x) - δ) :
    gaussianMeasure' n (symmDiff A B) ≤
      8 * max (smallSSetWitness t μ μ εcloseTR δ)
        ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) *
          Real.sqrt (smallSSetWitness t μ μ εcloseTR δ)) := by
  have hbound :=
    symmDiff_bound_of_smallSSetWitness_self (n := n)
      (t := t) ht (A := A) (B := B) (hA := hA) (hB := hB) (hAμ := hAμ) hμ
      (s := s) hs (ε₁ := εcloseTR) (ε₂ := δ) hεclose_nonneg hδ_nonneg
      (hvol := hvol) (hparallel := hparallel) (hclose := hclose) (hcross := hcross)
  simpa using hbound

lemma smallS_symmDiff_bound_of_section6TargetHalfspace
    (A : Set (Fin n → ℝ))
    (a : Fin n → ℝ) (b t s εcloseTR δ : ℝ)
    (hA : MeasurableSet A)
    {μ : ℝ}
    (hAμ : gaussianMeasure' n A = μ)
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1)
    (ht : 0 < t)
    (hs : 0 < s)
    (hεclose_nonneg : 0 ≤ εcloseTR)
    (hδ_nonneg : 0 ≤ δ)
    (hvol : gaussianMeasure' n A = gaussianMeasure' n (section6TargetHalfspace a b))
    (hclose :
      l2Dist (ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (t + s)
          (gaussianIndicator (n := n) (section6TargetHalfspace a b))) ≤ εcloseTR)
    (hcross :
      gaussianMean n (fun x => gaussianIndicator (n := n) A x *
        ornsteinUhlenbeck' n t (gaussianIndicator (n := n) A) x) ≥
      gaussianMean n (fun x => gaussianIndicator (n := n) (section6TargetHalfspace a b) x *
            ornsteinUhlenbeck' n t
              (gaussianIndicator (n := n) (section6TargetHalfspace a b)) x) - δ) :
    gaussianMeasure' n (symmDiff A (section6TargetHalfspace a b)) ≤
      8 * max (smallSSetWitness t μ μ εcloseTR δ)
        ((Real.exp (2 * t) - 1) ^ ((1 : ℝ) / 4) *
          Real.sqrt (smallSSetWitness t μ μ εcloseTR δ)) := by
  simpa [section6TargetHalfspace] using smallS_symmDiff_bound_of_parallel_halfspace
    (n := n) (A := A) (B := section6TargetHalfspace a b) (t := t) (s := s)
    (εcloseTR := εcloseTR) (δ := δ)
    hA (by exact ⟨a, b, rfl⟩) hAμ hμ ht hs hεclose_nonneg hδ_nonneg
    hvol
    (by refine ⟨a, b, b, ?_, ?_⟩ <;> rfl)
    hclose hcross

lemma gaussianNoiseStabilitySet_le_quarter_add_half_mul_l2Dist_to_const_half_baseTime
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    (hμ : gaussianMeasure' n A = (1 / 2 : ℝ))
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (εTR : ℝ)
    (hclose :
      l2Dist (n := n)
        (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) (gaussianIndicator (n := n) A))
        (fun _ => (1 / 2 : ℝ)) ≤ εTR) :
    gaussianNoiseStabilitySet (n := n) A ρ ≤ (1 / 4 : ℝ) + εTR / 2 := by
  simpa [section6_paperBaseTime] using
    (BorellTexUniform.gaussianNoiseStabilitySet_le_quarter_add_half_mul_l2Dist_to_const_half
      (n := n) (A := A) hA hμ (θ := ρ) hρ (εTR := εTR) hclose)

lemma gaussianNoiseStabilitySet_le_borellJ_add_l2Dist_to_const_baseTime
    (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A)
    {μ : ℝ}
    (hμ : gaussianMeasure' n A = μ)
    (hμ01 : μ ∈ Set.Ioo (0 : ℝ) 1)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    {εTR : ℝ}
    (hclose :
      l2Dist (n := n)
        (ornsteinUhlenbeck' n (section6_paperBaseTime ρ) (gaussianIndicator (n := n) A))
        (fun _ => μ) ≤ εTR) :
    gaussianNoiseStabilitySet (n := n) A ρ ≤ borellJ μ μ ρ + εTR := by
  set PtA : (Fin n → ℝ) → ℝ :=
    ornsteinUhlenbeck' n (section6_paperBaseTime ρ) (gaussianIndicator (n := n) A)
  have hρt : Real.exp (-section6_paperBaseTime ρ) = ρ := by
    rw [section6_paperBaseTime, neg_neg]
    exact Real.exp_log hρ.1
  have hstab :
      gaussianNoiseStabilitySet (n := n) A ρ =
        gaussianMean n (fun x => gaussianIndicator (n := n) A x * PtA x) := by
    symm
    simpa [PtA] using
      (BorellTexUniform.gaussianMean_mul_ou_indicator_eq_gaussianNoiseStabilitySet (n := n)
        (A := A) hA (ρ := ρ) (t := section6_paperBaseTime ρ) hρt)
  have hmean_ind :
      gaussianMean n (gaussianIndicator (n := n) A) = μ := by
    simpa using gaussianMean_gaussianIndicator (n := n) A hA |>.trans hμ
  have hPt_mean :
      gaussianMean n PtA = μ := by
    have hf_int := integrable_gaussianIndicator (n := n) A hA
    have hbase_pos : 0 < section6_paperBaseTime ρ := by
      simpa [section6_paperBaseTime] using neg_log_pos_of_zero_lt_lt_one hρ.1 hρ.2
    have hpres :=
      ornsteinUhlenbeck'_preserves_mean (n := n) (f := gaussianIndicator (n := n) A)
        hf_int (section6_paperBaseTime ρ)
        hbase_pos.le
    simpa [PtA, hmean_ind] using hpres
  have hPtA01 : ∀ x, 0 ≤ PtA x ∧ PtA x ≤ 1 := by
    simpa [PtA] using
      range01_ornsteinUhlenbeck'_gaussianIndicator (n := n) (A := A) (section6_paperBaseTime ρ)
  have hL1_le_L2 :
      gaussianL1Distance' n PtA (fun _ : Fin n → ℝ => μ) ≤
        gaussianL2Distance' n PtA (fun _ : Fin n → ℝ => μ) :=
    gaussianL1Distance'_le_gaussianL2Distance'_of_range01 (n := n)
      (g := PtA) (h := fun _ : Fin n → ℝ => μ)
      hPtA01 (fun x => by exact ⟨hμ01.1.le, hμ01.2.le⟩)
      (by simpa [PtA] using
        (measurable_ornsteinUhlenbeck' (n := n) (t := section6_paperBaseTime ρ)
          (f := gaussianIndicator (n := n) A) (measurable_gaussianIndicator (n := n) A hA)))
      measurable_const
  have hL1 :
      gaussianL1Distance' n PtA (fun _ : Fin n → ℝ => μ) ≤ εTR := by
    exact le_trans hL1_le_L2 (by simpa [PtA, l2Dist] using hclose)
  have hmeas_diff : Measurable (fun x : Fin n → ℝ => PtA x - μ) := by
    have hPtA_meas : Measurable PtA := by
      simpa [PtA] using
        measurable_ornsteinUhlenbeck' (n := n) (t := section6_paperBaseTime ρ)
          (f := gaussianIndicator (n := n) A)
          (measurable_gaussianIndicator (n := n) A hA)
    fun_prop
  have hcov_le :
      gaussianMean n (fun x => gaussianIndicator (n := n) A x * (PtA x - μ)) ≤ εTR := by
    have hL1' :
        ∫ x : Fin n → ℝ, |PtA x - μ| ∂ gaussianPi n ≤ εTR := by
      simpa [gaussianL1Distance', gaussianMean, gaussianPi] using hL1
    have hrhs_int : MeasureTheory.Integrable
        (fun x : Fin n → ℝ => |PtA x - μ|) (gaussianPi n) := by
      refine MeasureTheory.Integrable.of_bound ?_ 1 ?_
      · exact hmeas_diff.norm.aestronglyMeasurable
      · exact Filter.Eventually.of_forall (fun x => by
          have hμ0 : 0 ≤ μ := hμ01.1.le
          have hμ1 : μ ≤ 1 := hμ01.2.le
          have hPt := hPtA01 x
          have habs1 : |PtA x - μ| ≤ 1 := by
            refine abs_le.2 ?_
            constructor
            · nlinarith [hPt.2, hμ0]
            · nlinarith [hPt.1, hμ1]
          simpa [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)] using habs1)
    have hleft_int : MeasureTheory.Integrable
        (fun x : Fin n → ℝ => gaussianIndicator (n := n) A x * (PtA x - μ)) (gaussianPi n) := by
      refine MeasureTheory.Integrable.of_bound ?_ 1 ?_
      · exact ((measurable_gaussianIndicator (n := n) A hA).mul hmeas_diff).aestronglyMeasurable
      · exact Filter.Eventually.of_forall (fun x => by
          have hx : 0 ≤ gaussianIndicator (n := n) A x := (gaussianIndicator_range01 (n := n) A x).1
          have hx1 : gaussianIndicator (n := n) A x ≤ 1 := (gaussianIndicator_range01 (n := n) A x).2
          have hμ0 : 0 ≤ μ := hμ01.1.le
          have hμ1 : μ ≤ 1 := hμ01.2.le
          have hPt := hPtA01 x
          have habs1 : |PtA x - μ| ≤ 1 := by
            refine abs_le.2 ?_
            constructor
            · nlinarith [hPt.2, hμ0]
            · nlinarith [hPt.1, hμ1]
          calc
            ‖gaussianIndicator (n := n) A x * (PtA x - μ)‖
                ≤ gaussianIndicator (n := n) A x * |PtA x - μ| := by
                  rw [norm_eq_abs, abs_mul, abs_of_nonneg hx]
            _ ≤ 1 := by
                  nlinarith [abs_nonneg (PtA x - μ), hx, hx1, habs1])
    have hint :
        ∫ x : Fin n → ℝ, gaussianIndicator (n := n) A x * (PtA x - μ) ∂ gaussianPi n ≤
          ∫ x : Fin n → ℝ, |PtA x - μ| ∂ gaussianPi n := by
      have hbound :
          (fun x : Fin n → ℝ => gaussianIndicator (n := n) A x * (PtA x - μ)) ≤ᵐ[gaussianPi n]
            (fun x : Fin n → ℝ => |PtA x - μ|) := by
        exact Filter.Eventually.of_forall (fun x => by
          have hx : 0 ≤ gaussianIndicator (n := n) A x := (gaussianIndicator_range01 (n := n) A x).1
          have hx1 : gaussianIndicator (n := n) A x ≤ 1 := (gaussianIndicator_range01 (n := n) A x).2
          calc
            gaussianIndicator (n := n) A x * (PtA x - μ)
                ≤ |gaussianIndicator (n := n) A x * (PtA x - μ)| := le_abs_self _
            _ = gaussianIndicator (n := n) A x * |PtA x - μ| := by
                rw [abs_mul, abs_of_nonneg hx]
            _ ≤ |PtA x - μ| := by
                nlinarith [abs_nonneg (PtA x - μ), hx, hx1])
      exact MeasureTheory.integral_mono_ae hleft_int hrhs_int hbound
    change (∫ x : Fin n → ℝ, gaussianIndicator (n := n) A x * (PtA x - μ) ∂ gaussianPi n) ≤ εTR
    exact le_trans hint hL1'
  have hmain :
      gaussianNoiseStabilitySet (n := n) A ρ ≤ μ * μ + εTR := by
    rw [hstab]
    calc
      gaussianMean n (fun x => gaussianIndicator (n := n) A x * PtA x)
          = gaussianMean n (fun x => gaussianIndicator (n := n) A x * (PtA x - μ)) + μ * μ := by
              have hsplit :
                  (fun x => gaussianIndicator (n := n) A x * PtA x) =
                    fun x => gaussianIndicator (n := n) A x * (PtA x - μ) +
                      μ * gaussianIndicator (n := n) A x := by
                    funext x
                    ring
              have hleft_int : MeasureTheory.Integrable
                  (fun x : Fin n → ℝ => gaussianIndicator (n := n) A x * (PtA x - μ)) (gaussianPi n) := by
                refine MeasureTheory.Integrable.of_bound ?_ 1 ?_
                · exact ((measurable_gaussianIndicator (n := n) A hA).mul
                    hmeas_diff).aestronglyMeasurable
                · exact Filter.Eventually.of_forall (fun x => by
                    have hx : 0 ≤ gaussianIndicator (n := n) A x := (gaussianIndicator_range01 (n := n) A x).1
                    have hx1 : gaussianIndicator (n := n) A x ≤ 1 := (gaussianIndicator_range01 (n := n) A x).2
                    have hμ0 : 0 ≤ μ := hμ01.1.le
                    have hμ1 : μ ≤ 1 := hμ01.2.le
                    have hPt := hPtA01 x
                    have habs1 : |PtA x - μ| ≤ 1 := by
                      refine abs_le.2 ?_
                      constructor
                      · nlinarith [hPt.2, hμ0]
                      · nlinarith [hPt.1, hμ1]
                    calc
                      ‖gaussianIndicator (n := n) A x * (PtA x - μ)‖
                          ≤ gaussianIndicator (n := n) A x * |PtA x - μ| := by
                            rw [norm_eq_abs, abs_mul, abs_of_nonneg hx]
                      _ ≤ 1 := by
                            nlinarith [abs_nonneg (PtA x - μ), hx, hx1, habs1])
              have hright_int : MeasureTheory.Integrable
                  (fun x : Fin n → ℝ => μ * gaussianIndicator (n := n) A x) (gaussianPi n) := by
                simpa [mul_comm] using (integrable_gaussianIndicator (n := n) A hA).const_mul μ
              rw [hsplit]
              change (∫ x : Fin n → ℝ,
                  (gaussianIndicator (n := n) A x * (PtA x - μ) +
                    μ * gaussianIndicator (n := n) A x) ∂ gaussianPi n) =
                (∫ x : Fin n → ℝ,
                  gaussianIndicator (n := n) A x * (PtA x - μ) ∂ gaussianPi n) + μ * μ
              rw [MeasureTheory.integral_add hleft_int hright_int]
              congr 1
              rw [MeasureTheory.integral_const_mul]
              change μ * gaussianMean n (gaussianIndicator (n := n) A) = μ * μ
              rw [hmean_ind]
      _ ≤ εTR + μ * μ := by gcongr
      _ = μ * μ + εTR := by ring
  have hfkg : μ * μ ≤ borellJ μ μ ρ :=
    borellJ_fkg_lower_bound hμ01.1 hμ01.2 hμ01.1 hμ01.2 hρ
  linarith

lemma explicitBranchWitnessKminMixed_sameTime_payload
    (A : Set (Fin n → ℝ))
    (a : Fin n → ℝ) (b tBase s εcloseTR : ℝ)
    (hs0 : s = 0)
    (hclose :
      l2Dist (ornsteinUhlenbeck' n tBase (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (tBase + s)
          (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b})) ≤ εcloseTR)
    (hsymm :
      gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤
        8 * max εcloseTR
          ((Real.exp (2 * tBase) - 1) ^ ((1 : ℝ) / 4) *
            Real.sqrt εcloseTR)) :
    s = 0 ∧
      l2Dist (ornsteinUhlenbeck' n tBase (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (tBase + s)
          (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b})) ≤ εcloseTR ∧
      gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤
        8 * max εcloseTR
          ((Real.exp (2 * tBase) - 1) ^ ((1 : ℝ) / 4) *
            Real.sqrt εcloseTR) := by
  exact ⟨hs0, hclose, hsymm⟩

lemma explicitBranchWitnessKminMixed_smallS_payload
    (A : Set (Fin n → ℝ))
    (a : Fin n → ℝ) (b tBase s εcloseTR δ : ℝ)
    {μ : ℝ}
    (hs : 0 < s)
    (hclose :
      l2Dist (ornsteinUhlenbeck' n tBase (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (tBase + s)
          (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b})) ≤ εcloseTR)
    (hsymm :
      gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤
        8 * max
          (smallSSetWitness tBase μ μ εcloseTR δ)
          ((Real.exp (2 * tBase) - 1) ^ ((1 : ℝ) / 4) *
            Real.sqrt (smallSSetWitness tBase μ μ εcloseTR δ))) :
    0 < s ∧
      l2Dist (ornsteinUhlenbeck' n tBase (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (tBase + s)
          (gaussianIndicator (n := n) {x | ∑ i : Fin n, a i * x i ≥ b})) ≤ εcloseTR ∧
      gaussianMeasure' n (symmDiff A {x | ∑ i : Fin n, a i * x i ≥ b}) ≤
        8 * max
          (smallSSetWitness tBase μ μ εcloseTR δ)
          ((Real.exp (2 * tBase) - 1) ^ ((1 : ℝ) / 4) *
            Real.sqrt (smallSSetWitness tBase μ μ εcloseTR δ)) := by
  exact ⟨hs, hclose, hsymm⟩

lemma sameTimeWitnessKminMixed_paper_eq_of_paper_data
    (η ρ tBase t₀ r α δ Δ : ℝ)
    (hpaperBase : tBase = section6_paperBaseTime ρ)
    (hpaperR : r = section6_paperR ρ)
    (hpaperDelta : Δ = section6_paperDelta α ρ δ η) :
    section6_paperMomentCloseTRKmin_paper (min η (1 / 4 : ℝ)) ρ tBase t₀ r α Δ =
      section6_paperSameTimeWitnessKminMixed_paper η ρ t₀ α δ := by
  simp [section6_paperSameTimeWitnessKminMixed_paper, section6_paperMomentCloseTRKmin_paper,
    section6_paperMomentCloseTR_paper, hpaperBase, hpaperR, hpaperDelta]

/-- Moving a unit-normal halfspace `{⟨a,x⟩ ≥ bRaw}` whose Gaussian measure is within `Eclose` of
`1/2` to the central halfspace `{⟨a,x⟩ ≥ 0}` changes its Ornstein–Uhlenbeck smoothing at time
`t > 0` by at most `max (8 (2π)^{-1/2} (1 - e^{-2t})^{-1/2}) 8 · Eclose` in `L²`. -/
lemma linear_mean_match_transport_l2_bound
    (a : Fin n → ℝ) (ha_norm : ∑ i : Fin n, (a i) ^ 2 = 1)
    (bRaw t Eclose : ℝ)
    (ht : 0 < t)
    (hEclose_nonneg : 0 ≤ Eclose)
    (hgap : |gaussianMeasure' n ({x : Fin n → ℝ | ∑ i, a i * x i ≥ bRaw}) - (1 / 2 : ℝ)| ≤ Eclose) :
    l2Dist (ornsteinUhlenbeck' n t
        (gaussianIndicator (n := n) {x : Fin n → ℝ | ∑ i, a i * x i ≥ bRaw}))
      (ornsteinUhlenbeck' n t
        (gaussianIndicator (n := n) {x : Fin n → ℝ | ∑ i, a i * x i ≥ 0})) ≤
      max
        (((8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
          (1 / Real.sqrt (1 - Real.exp (-2 * t))))) 8 * Eclose := by
  let cOU : ℝ :=
    (8 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ *
      (1 / Real.sqrt (1 - Real.exp (-2 * t)))
  by_cases hEclose_lt : Eclose < (1 / 8 : ℝ)
  · have hgap' :
        |gaussianMeasure' n ({x : Fin n → ℝ | ∑ i, a i * x i ≥ bRaw}) - (2⁻¹ : ℝ)| ≤ Eclose := by
      have hhalf : (1 / 2 : ℝ) = (2⁻¹ : ℝ) := by norm_num
      simpa [hhalf] using hgap
    have hb :
        |bRaw| ≤ 8 * Eclose :=
      BorellTexUniform.abs_halfspace_threshold_le_eight_mul_abs_measure_gap_of_lt_one_eighth
        (n := n) (a := a) ha_norm (b := bRaw) (E := Eclose)
        (hE := hgap') hEclose_lt
    have hL2half :
        gaussianL2Distance' n
            (ornsteinUhlenbeck' n t
              (gaussianIndicator {x : Fin n → ℝ | ∑ i, a i * x i ≥ bRaw}))
            (ornsteinUhlenbeck' n t
              (gaussianIndicator {x : Fin n → ℝ | ∑ i, a i * x i ≥ 0})) ≤
          (Real.sqrt (2 * Real.pi))⁻¹ *
            (1 / Real.sqrt (1 - Real.exp (-2 * t))) * |bRaw - 0| :=
      gaussianL2Distance'_ornsteinUhlenbeck'_halfspace_threshold_le_of_normalized
        (n := n) (a := a) ha_norm (t := t) ht (b₁ := bRaw) (b₂ := 0)
    have hfac_nonneg :
        0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (1 / Real.sqrt (1 - Real.exp (-2 * t))) := by
      refine mul_nonneg ?_ ?_
      · exact inv_nonneg.2 (Real.sqrt_nonneg _)
      · exact one_div_nonneg.2 (Real.sqrt_nonneg _)
    have hL2half' :
        gaussianL2Distance' n
            (ornsteinUhlenbeck' n t
              (gaussianIndicator {x : Fin n → ℝ | ∑ i, a i * x i ≥ bRaw}))
            (ornsteinUhlenbeck' n t
              (gaussianIndicator {x : Fin n → ℝ | ∑ i, a i * x i ≥ 0})) ≤
          (Real.sqrt (2 * Real.pi))⁻¹ *
            (1 / Real.sqrt (1 - Real.exp (-2 * t))) * (8 * Eclose) := by
      have hb0 : |bRaw - 0| = |bRaw| := by simp
      have hL2half0 :
          gaussianL2Distance' n
              (ornsteinUhlenbeck' n t
                (gaussianIndicator {x : Fin n → ℝ | ∑ i, a i * x i ≥ bRaw}))
              (ornsteinUhlenbeck' n t
                (gaussianIndicator {x : Fin n → ℝ | ∑ i, a i * x i ≥ 0})) ≤
            (Real.sqrt (2 * Real.pi))⁻¹ *
              (1 / Real.sqrt (1 - Real.exp (-2 * t))) * |bRaw| := by
        simpa [hb0] using hL2half
      refine le_trans hL2half0 ?_
      exact mul_le_mul_of_nonneg_left hb hfac_nonneg
    have hcOU :
        (Real.sqrt (2 * Real.pi))⁻¹ * (1 / Real.sqrt (1 - Real.exp (-2 * t))) * (8 * Eclose) =
          cOU * Eclose := by
      dsimp [cOU]
      ring
    have hL2'' :
        gaussianL2Distance' n
            (ornsteinUhlenbeck' n t
              (gaussianIndicator {x : Fin n → ℝ | ∑ i, a i * x i ≥ bRaw}))
            (ornsteinUhlenbeck' n t
              (gaussianIndicator {x : Fin n → ℝ | ∑ i, a i * x i ≥ 0})) ≤
          cOU * Eclose := by
      calc
        gaussianL2Distance' n
            (ornsteinUhlenbeck' n t
              (gaussianIndicator {x : Fin n → ℝ | ∑ i, a i * x i ≥ bRaw}))
            (ornsteinUhlenbeck' n t
              (gaussianIndicator {x : Fin n → ℝ | ∑ i, a i * x i ≥ 0})) ≤
          (Real.sqrt (2 * Real.pi))⁻¹ *
            (1 / Real.sqrt (1 - Real.exp (-2 * t))) * (8 * Eclose) := hL2half'
        _ = cOU * Eclose := hcOU
    exact le_trans hL2'' (by gcongr; exact le_max_left _ _)
  · have hEclose_ge : (1 / 8 : ℝ) ≤ Eclose := le_of_not_gt hEclose_lt
    have hle1 :
        l2Dist (ornsteinUhlenbeck' n t
            (gaussianIndicator (n := n) {x : Fin n → ℝ | ∑ i, a i * x i ≥ bRaw}))
          (ornsteinUhlenbeck' n t
            (gaussianIndicator (n := n) {x : Fin n → ℝ | ∑ i, a i * x i ≥ 0})) ≤ 1 := by
      refine gaussianL2Distance'_le_one_of_range01 (n := n)
        (g := ornsteinUhlenbeck' n t
          (gaussianIndicator (n := n) {x : Fin n → ℝ | ∑ i, a i * x i ≥ bRaw}))
        (h := ornsteinUhlenbeck' n t
          (gaussianIndicator (n := n) {x : Fin n → ℝ | ∑ i, a i * x i ≥ 0}))
        (hg01 := range01_ornsteinUhlenbeck'_gaussianIndicator (n := n)
          (A := {x : Fin n → ℝ | ∑ i, a i * x i ≥ bRaw}) t)
        (hh01 := range01_ornsteinUhlenbeck'_gaussianIndicator (n := n)
          (A := {x : Fin n → ℝ | ∑ i, a i * x i ≥ 0}) t)
        (hg_meas := by
          exact measurable_ornsteinUhlenbeck' (n := n) (t := t)
            (f := gaussianIndicator (n := n) {x : Fin n → ℝ | ∑ i, a i * x i ≥ bRaw})
            (measurable_gaussianIndicator (n := n)
              {x : Fin n → ℝ | ∑ i, a i * x i ≥ bRaw} (measurableSet_halfspace_ge' (n := n) a bRaw)))
        (hh_meas := by
          exact measurable_ornsteinUhlenbeck' (n := n) (t := t)
            (f := gaussianIndicator (n := n) {x : Fin n → ℝ | ∑ i, a i * x i ≥ 0})
            (measurable_gaussianIndicator (n := n)
              {x : Fin n → ℝ | ∑ i, a i * x i ≥ 0} (measurableSet_halfspace_ge' (n := n) a 0)))
    have h1_le : (1 : ℝ) ≤ max cOU 8 * Eclose := by
      have h8_le : (8 : ℝ) ≤ max cOU 8 := le_max_right _ _
      have h1_le8E : (1 : ℝ) ≤ 8 * Eclose :=
        one_le_eight_mul_of_one_eighth_le hEclose_ge
      have h8E_le : 8 * Eclose ≤ max cOU 8 * Eclose :=
        mul_le_mul_of_nonneg_right h8_le hEclose_nonneg
      exact le_trans h1_le8E h8E_le
    exact le_trans hle1 h1_le

/-- Triangle inequality: if `P_{t₀} 1_A` is within `Eclose` of `P_{t₀+s} 1_{Braw}` and
`P_{t₀+s} 1_{Braw}` is within `Cmm · Eclose` of `P_{t₀+s} 1_B`, then `P_{t₀} 1_A` is within
`(1 + Cmm) · Eclose` of `P_{t₀+s} 1_B` in `L²`. -/
lemma close_t0_le_of_raw_and_matched
    (A B Braw : Set (Fin n → ℝ))
    (t₀ s Cmm Eclose : ℝ)
    (hA : MeasurableSet A) (hBraw_meas : MeasurableSet Braw) (hB_meas : MeasurableSet B)
    (hclose_raw :
      l2Dist (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (t₀ + s) (gaussianIndicator (n := n) Braw)) ≤ Eclose)
    (htrans_l2 :
      l2Dist (ornsteinUhlenbeck' n (t₀ + s) (gaussianIndicator (n := n) Braw))
        (ornsteinUhlenbeck' n (t₀ + s) (gaussianIndicator (n := n) B)) ≤ Cmm * Eclose) :
    l2Dist (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
      (ornsteinUhlenbeck' n (t₀ + s) (gaussianIndicator (n := n) B)) ≤
        (1 + Cmm) * Eclose := by
  have htri :=
    gaussianL2Distance'_triangle_of_range01 (n := n)
      (f := ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
      (g := ornsteinUhlenbeck' n (t₀ + s) (gaussianIndicator (n := n) Braw))
      (h := ornsteinUhlenbeck' n (t₀ + s) (gaussianIndicator (n := n) B))
      (ornsteinUhlenbeck'_gaussianIndicator_integrable (n := n) A hA t₀)
      (ornsteinUhlenbeck'_gaussianIndicator_integrable (n := n) Braw hBraw_meas (t₀ + s))
      (ornsteinUhlenbeck'_gaussianIndicator_integrable (n := n) B hB_meas (t₀ + s))
      (range01_ornsteinUhlenbeck'_gaussianIndicator (n := n) (A := A) t₀)
      (range01_ornsteinUhlenbeck'_gaussianIndicator (n := n) (A := Braw) (t₀ + s))
      (range01_ornsteinUhlenbeck'_gaussianIndicator (n := n) (A := B) (t₀ + s))
  have hsum :
      l2Dist (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
          (ornsteinUhlenbeck' n (t₀ + s) (gaussianIndicator (n := n) Braw)) +
        l2Dist (ornsteinUhlenbeck' n (t₀ + s) (gaussianIndicator (n := n) Braw))
          (ornsteinUhlenbeck' n (t₀ + s) (gaussianIndicator (n := n) B)) ≤
      Eclose + Cmm * Eclose := by
    exact add_le_add hclose_raw htrans_l2
  have hsum' : Eclose + Cmm * Eclose = (1 + Cmm) * Eclose := by
    calc
      Eclose + Cmm * Eclose = 1 * Eclose + Cmm * Eclose := by simp
      _ = (1 + Cmm) * Eclose := by
        simpa using (add_mul (1 : ℝ) Cmm Eclose).symm
  have htri' :
      l2Dist (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (t₀ + s) (gaussianIndicator (n := n) B)) ≤
      l2Dist (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
          (ornsteinUhlenbeck' n (t₀ + s) (gaussianIndicator (n := n) Braw)) +
        l2Dist (ornsteinUhlenbeck' n (t₀ + s) (gaussianIndicator (n := n) Braw))
          (ornsteinUhlenbeck' n (t₀ + s) (gaussianIndicator (n := n) B)) := by
    simpa [l2Dist] using htri
  exact le_trans htri' (by simpa [hsum'] using hsum)

/-- Passing from time `t₀` back to an earlier base time `tBase < t₀ ≤ (1+α) tBase`: an `L²`
bound `M` between `P_{t₀} 1_A` and `P_{t₀+s} 1_B` gives the bound `M^{1/(1+α)}` between
`P_{tBase} 1_A` and `P_{tBase+s} 1_B` (partial pullback, Lemma 4.6 of Mossel–Neeman). -/
lemma close_base_le_of_close_t0
    (A B : Set (Fin n → ℝ))
    (tBase t₀ s α M : ℝ)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hs_nonneg : 0 ≤ s) (htBase : 0 < tBase) (ht0 : 0 < t₀)
    (htBt0 : tBase < t₀) (hα : 0 < α)
    (ht0_le : t₀ ≤ (1 + α) * tBase)
    (hclose_t0 :
      l2Dist (n := n)
        (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
        (ornsteinUhlenbeck' n (t₀ + s) (gaussianIndicator (n := n) B)) ≤ M) :
    l2Dist (n := n)
      (ornsteinUhlenbeck' n tBase (gaussianIndicator (n := n) A))
      (ornsteinUhlenbeck' n (tBase + s) (gaussianIndicator (n := n) B)) ≤
        M ^ (1 / (1 + α)) := by
  have hIndA_meas : Measurable (gaussianIndicator (n := n) A) :=
    measurable_gaussianIndicator (n := n) A hA
  have hIndB_meas : Measurable (gaussianIndicator (n := n) B) :=
    measurable_gaussianIndicator (n := n) B hB
  have hIndA01 : ∀ x, 0 ≤ gaussianIndicator (n := n) A x ∧ gaussianIndicator (n := n) A x ≤ 1 := by
    intro x
    by_cases hx : x ∈ A <;> simp [gaussianIndicator, setIndicator', hx]
  have hIndB01 : ∀ x, 0 ≤ gaussianIndicator (n := n) B x ∧ gaussianIndicator (n := n) B x ≤ 1 := by
    intro x
    by_cases hx : x ∈ B <;> simp [gaussianIndicator, setIndicator', hx]
  have hpull_l2 :
      l2Dist (n := n)
          (ornsteinUhlenbeck' n tBase (gaussianIndicator (n := n) A))
          (ornsteinUhlenbeck' n (tBase + s) (gaussianIndicator (n := n) B)) ≤
        (l2Dist (n := n)
            (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
            (ornsteinUhlenbeck' n (t₀ + s) (gaussianIndicator (n := n) B))) ^ (1 / (1 + α)) := by
    simpa using
      (BorellTex.l2Dist_partial_pullback_shift_of_range01 (n := n)
        (f := gaussianIndicator (n := n) A) (g := gaussianIndicator (n := n) B)
        hIndA_meas hIndB_meas hIndA01 hIndB01
        (hs := hs_nonneg) (htBase := htBase) (ht0 := ht0) (htBt0 := htBt0)
        (hα := hα) (ht0_le := ht0_le))
  have hexp_nonneg : (0 : ℝ) ≤ (1 / (1 + α) : ℝ) :=
    one_div_one_add_nonneg_of_pos hα
  have hpow :
      (l2Dist (n := n)
          (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
          (ornsteinUhlenbeck' n (t₀ + s) (gaussianIndicator (n := n) B))) ^ (1 / (1 + α)) ≤
        M ^ (1 / (1 + α)) := by
    have hnonneg :
        0 ≤ l2Dist (n := n)
          (ornsteinUhlenbeck' n t₀ (gaussianIndicator (n := n) A))
          (ornsteinUhlenbeck' n (t₀ + s) (gaussianIndicator (n := n) B)) :=
      gaussianL2Distance'_nonneg _ _ _
    exact Real.rpow_le_rpow hnonneg hclose_t0 hexp_nonneg
  exact le_trans hpull_l2 hpow

end

end Gaussian.RobustBorell
