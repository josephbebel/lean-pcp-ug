import Gaussian.Hypercontractivity.BonamiBecknerTruncation
import Gaussian.Hypercontractivity.LinearFunctional
import Gaussian.Hypercontractivity.OU.GeneralTime
import Gaussian.Linear.Integrability
import Gaussian.Integrability.Basic
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Sharp affine Gaussian Bonami inequality

This file extends the bounded Gross–Nelson hypercontractivity theorem to affine functions
`a + b x` of a standard Gaussian. This is the Gaussian case of the Bonami–Beckner theorem as stated
by Mossel–O'Donnell–Oleszkiewicz ("Noise stability of functions with low influences", Section 3.2)
and by Mossel ("Gaussian bounds for noise correlation of functions", Theorem 3.16): a standard
Gaussian is `(2,q,(q-1)^(-1/2))`-hypercontractive. The extension keeps the sharp exponent and
noise parameter: it clamps the affine input, applies the bounded theorem, and passes both moments
to the limit by dominated convergence.
-/

namespace Gaussian
namespace Hypercontractivity

open MeasureTheory ProbabilityTheory Filter Gaussian
open scoped ENNReal Topology

noncomputable section

/-- An affine linear functional on Gaussian space. -/
def gaussianAffine {n : ℕ} (a : ℝ) (b : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  a + Gaussian.linearFunctional b x

/-- Affine functions remain affine under the Gaussian noise operator. -/
theorem gaussianNoiseOp_gaussianAffine {n : ℕ} (ρ a : ℝ)
    (b : Fin n → ℝ) (x : Fin n → ℝ) :
    gaussianNoiseOp n ρ (gaussianAffine a b) x =
      a + ρ * Gaussian.linearFunctional b x := by
  have hconst : Integrable
      (fun _z : Fin n → ℝ => (1 : ℝ)) (Gaussian.gaussianPi n) :=
    integrable_const 1
  have hlin : Integrable
      (fun z : Fin n → ℝ =>
        Gaussian.linearFunctional b
          (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i))
      (Gaussian.gaussianPi n) := by
    have heq :
        (fun z : Fin n → ℝ =>
          Gaussian.linearFunctional b
            (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i)) =
        fun z => ρ * Gaussian.linearFunctional b x +
          Real.sqrt (1 - ρ ^ 2) * Gaussian.linearFunctional b z := by
      funext z
      unfold Gaussian.linearFunctional
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [heq]
    exact (integrable_const _).add
      ((Gaussian.integrable_linearFunctional b).const_mul _)
  have h := gaussianNoiseOp_linear n ρ a 1 (fun _ => 1)
    (Gaussian.linearFunctional b) x hconst hlin
  rw [gaussianNoiseOp_linearFunctional] at h
  simpa [gaussianAffine, gaussianNoiseOp, Gaussian.gaussianPi] using h

/-- The transformed affine integrand is integrable in the noise variable. -/
lemma integrable_gaussianAffine_noiseTransform {n : ℕ} (ρ a : ℝ)
    (b x : Fin n → ℝ) :
    Integrable
      (fun z : Fin n → ℝ =>
        gaussianAffine a b
          (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i))
      (Gaussian.gaussianPi n) := by
  have hlf :
      ∀ z : Fin n → ℝ,
        Gaussian.linearFunctional b
          (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) =
        ρ * Gaussian.linearFunctional b x +
          Real.sqrt (1 - ρ ^ 2) * Gaussian.linearFunctional b z := by
    intro z
    unfold Gaussian.linearFunctional
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hi :=
    (integrable_const (a + ρ * Gaussian.linearFunctional b x)).add
      ((Gaussian.integrable_linearFunctional b).const_mul
        (Real.sqrt (1 - ρ ^ 2)))
  exact hi.congr (Filter.Eventually.of_forall fun z => by
    change (a + ρ * Gaussian.linearFunctional b x) +
      Real.sqrt (1 - ρ ^ 2) * Gaussian.linearFunctional b z =
      a + Gaussian.linearFunctional b
        (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i)
    rw [hlf z]
    ring)

/-- Clamping an affine input commutes with the Gaussian noise integral in the
limit. -/
theorem tendsto_gaussianNoiseOp_truncAt_gaussianAffine {n : ℕ}
    (ρ a : ℝ) (b x : Fin n → ℝ) :
    Tendsto
      (fun k : ℕ => gaussianNoiseOp n ρ
        (truncAt (gaussianAffine a b) k) x)
      atTop
      (𝓝 (gaussianNoiseOp n ρ (gaussianAffine a b) x)) := by
  let A : (Fin n → ℝ) → (Fin n → ℝ) :=
    fun z i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i
  let f : (Fin n → ℝ) → ℝ := gaussianAffine a b
  have hf_meas : Measurable f := by
    exact measurable_const.add (Gaussian.linearFunctional_measurable b)
  have hA_meas : Measurable A := by
    apply Measurable.of_eval
    intro i
    exact measurable_const.add
      (measurable_const.mul (measurable_pi_apply i))
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable
      (fun z => truncAt f k (A z)) (Gaussian.gaussianPi n) := by
    intro k
    exact ((measurable_truncAt hf_meas k).comp hA_meas).aestronglyMeasurable
  have hbound : Integrable (fun z => |f (A z)|) (Gaussian.gaussianPi n) := by
    exact (integrable_gaussianAffine_noiseTransform ρ a b x).abs
  have hdom : ∀ k : ℕ, ∀ᵐ z ∂(Gaussian.gaussianPi n),
      ‖truncAt f k (A z)‖ ≤ |f (A z)| := by
    intro k
    exact Filter.Eventually.of_forall fun z => by
      simpa [Real.norm_eq_abs] using abs_truncAt_le f k (A z)
  have hlim : ∀ᵐ z ∂(Gaussian.gaussianPi n),
      Tendsto (fun k : ℕ => truncAt f k (A z)) atTop (𝓝 (f (A z))) :=
    Filter.Eventually.of_forall fun z => tendsto_truncAt f (A z)
  have h := MeasureTheory.tendsto_integral_of_dominated_convergence
    (μ := Gaussian.gaussianPi n) (F := fun k : ℕ => fun z => truncAt f k (A z))
    (f := fun z => f (A z)) (fun z => |f (A z)|)
    hmeas hbound hdom hlim
  simpa [gaussianNoiseOp, A, f] using h

/-- Every positive real moment of a one-dimensional affine Gaussian is
integrable. -/
lemma integrable_abs_affine_gaussianReal_rpow {q : ℝ} (hq : 0 < q)
    (a b : ℝ) :
    Integrable (fun x : ℝ => |a + b * x| ^ q) (gaussianReal 0 1) := by
  have hid : MemLp (fun x : ℝ => x) (ENNReal.ofReal q) (gaussianReal 0 1) :=
    ProbabilityTheory.memLp_id_gaussianReal' (ENNReal.ofReal q) (by simp)
  have hconst : MemLp (fun _x : ℝ => a) (ENNReal.ofReal q)
      (gaussianReal 0 1) := memLp_const a
  have haff : MemLp (fun x : ℝ => a + b * x) (ENNReal.ofReal q)
      (gaussianReal 0 1) := by
    have h := hconst.add (hid.const_mul b)
    convert h using 1
  have hzero : ENNReal.ofReal q ≠ 0 := by
    intro h
    rw [ENNReal.ofReal_eq_zero] at h
    exact (not_le_of_gt hq) h
  have h := haff.integrable_norm_rpow hzero (by simp)
  rw [ENNReal.toReal_ofReal hq.le] at h
  simpa [Real.norm_eq_abs] using h

/-- Every positive real moment of an affine coordinate under `gaussianPi 1`
is integrable. -/
lemma integrable_abs_affine_coord_rpow {q : ℝ} (hq : 0 < q) (a b : ℝ) :
    Integrable (fun x : Fin 1 → ℝ => |a + b * x 0| ^ q)
      (Gaussian.gaussianPi 1) := by
  have hbase := integrable_abs_affine_gaussianReal_rpow hq a b
  have hcomp := MeasureTheory.integrable_comp_eval
    (μ := fun _ : Fin 1 => gaussianReal 0 1) (i := (0 : Fin 1))
    (f := fun x : ℝ => |a + b * x| ^ q) hbase
  simpa [Gaussian.gaussianPi] using hcomp

/-- The standard convexity majorant for a real power of a sum. -/
lemma real_add_rpow_le_two_rpow_mul {u v q : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hq : 1 ≤ q) :
    (u + v) ^ q ≤ 2 ^ (q - 1) * (u ^ q + v ^ q) := by
  lift u to NNReal using hu with u'
  lift v to NNReal using hv with v'
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow u' v' hq

/-- The constant noise-tail term used to dominate all clamped affine
outputs. -/
def gaussianAffineNoiseTail (ρ b : ℝ) : ℝ :=
  |Real.sqrt (1 - ρ ^ 2) * b| *
    Gaussian.gaussianMean 1 (fun z => |z 0|)

lemma gaussianAffineNoiseTail_nonneg (ρ b : ℝ) :
    0 ≤ gaussianAffineNoiseTail ρ b := by
  unfold gaussianAffineNoiseTail Gaussian.gaussianMean
  exact mul_nonneg (abs_nonneg _) (integral_nonneg fun z => abs_nonneg _)

/-- A uniform affine majorant for the noisy clamped inputs. -/
lemma abs_gaussianNoiseOp_truncAt_affineCoord_le
    (ρ a b : ℝ) (k : ℕ) (x : Fin 1 → ℝ) :
    |gaussianNoiseOp 1 ρ (truncAt (fun y => a + b * y 0) k) x| ≤
      |a + ρ * b * x 0| + gaussianAffineNoiseTail ρ b := by
  let sigma : ℝ := Real.sqrt (1 - ρ ^ 2)
  let A : (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
    fun z i => ρ * x i + sigma * z i
  let rhs : (Fin 1 → ℝ) → ℝ :=
    fun z => |a + ρ * b * x 0| + |sigma * b| * |z 0|
  have hzabs : Integrable (fun z : Fin 1 → ℝ => |z 0|)
      (Gaussian.gaussianPi 1) := by
    have hbase0 := integrable_abs_rpow_gaussianReal (m := 1) (by norm_num)
    have hbase : Integrable (fun u : ℝ => |u|) (gaussianReal 0 1) := by
      simpa using hbase0
    have hcomp := MeasureTheory.integrable_comp_eval
      (μ := fun _ : Fin 1 => gaussianReal 0 1) (i := (0 : Fin 1))
      (f := fun u : ℝ => |u|) hbase
    simpa [Gaussian.gaussianPi] using hcomp
  have hrhs : Integrable rhs (Gaussian.gaussianPi 1) := by
    unfold rhs
    exact (integrable_const _).add (hzabs.const_mul _)
  have hpoint : ∀ z,
      |truncAt (fun y : Fin 1 → ℝ => a + b * y 0) k (A z)| ≤ rhs z := by
    intro z
    calc
      |truncAt (fun y : Fin 1 → ℝ => a + b * y 0) k (A z)|
          ≤ |a + b * (A z) 0| := abs_truncAt_le _ _ _
      _ = |(a + ρ * b * x 0) + (sigma * b) * z 0| := by
        unfold A
        ring_nf
      _ ≤ |a + ρ * b * x 0| + |(sigma * b) * z 0| := abs_add_le _ _
      _ = rhs z := by simp [rhs, abs_mul]
  calc
    |gaussianNoiseOp 1 ρ (truncAt (fun y => a + b * y 0) k) x| =
        ‖∫ z, truncAt (fun y : Fin 1 → ℝ => a + b * y 0) k (A z)
          ∂Gaussian.gaussianPi 1‖ := by
      dsimp [gaussianNoiseOp, A, sigma]
    _ ≤ ∫ z, ‖truncAt (fun y : Fin 1 → ℝ => a + b * y 0) k (A z)‖
          ∂Gaussian.gaussianPi 1 := norm_integral_le_integral_norm _
    _ = ∫ z, |truncAt (fun y : Fin 1 → ℝ => a + b * y 0) k (A z)|
          ∂Gaussian.gaussianPi 1 := by rfl
    _ ≤ ∫ z, rhs z ∂Gaussian.gaussianPi 1 := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun z => abs_nonneg _
      · exact hrhs
      · exact Filter.Eventually.of_forall hpoint
    _ = |a + ρ * b * x 0| + gaussianAffineNoiseTail ρ b := by
      unfold rhs gaussianAffineNoiseTail Gaussian.gaussianMean sigma
      rw [integral_add (integrable_const _) (hzabs.const_mul _),
        integral_const, integral_const_mul]
      simp [Gaussian.gaussianPi]

/-- The affine majorant has a finite `q`-moment for every `q ≥ 1`. -/
lemma integrable_affineNoiseMajorant_rpow {q : ℝ} (hq : 1 ≤ q)
    (ρ a b : ℝ) :
    Integrable
      (fun x : Fin 1 → ℝ =>
        (|a + ρ * b * x 0| + gaussianAffineNoiseTail ρ b) ^ q)
      (Gaussian.gaussianPi 1) := by
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hq0 : 0 ≤ q := hqpos.le
  have hA := integrable_abs_affine_coord_rpow hqpos a (ρ * b)
  have hCint : Integrable
      (fun _x : Fin 1 → ℝ => (gaussianAffineNoiseTail ρ b) ^ q)
      (Gaussian.gaussianPi 1) := integrable_const _
  have hmajor : Integrable
      (fun x : Fin 1 → ℝ =>
        2 ^ (q - 1) *
          (|a + ρ * b * x 0| ^ q + (gaussianAffineNoiseTail ρ b) ^ q))
      (Gaussian.gaussianPi 1) := (hA.add hCint).const_mul _
  refine hmajor.mono' ?_ ?_
  · have hbase : Measurable
        (fun x : Fin 1 → ℝ =>
          |a + ρ * b * x 0| + gaussianAffineNoiseTail ρ b) :=
      (measurable_const.add
        (measurable_const.mul (measurable_pi_apply 0))).abs.add measurable_const
    exact ((Real.continuous_rpow_const hq0).measurable.comp hbase).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg
          (add_nonneg (abs_nonneg _) (gaussianAffineNoiseTail_nonneg ρ b)) _)]
      exact real_add_rpow_le_two_rpow_mul (abs_nonneg _)
        (gaussianAffineNoiseTail_nonneg ρ b) hq

/-- The `q`-moments of the noisy clamps converge to the `q`-moment of the
noisy affine function. -/
theorem tendsto_gaussianMean_abs_noise_truncAt_affineCoord_rpow
    {q : ℝ} (hq : 1 ≤ q) (ρ a b : ℝ) :
    Tendsto
      (fun k : ℕ => Gaussian.gaussianMean 1
        (fun x =>
          |gaussianNoiseOp 1 ρ (truncAt (fun y => a + b * y 0) k) x| ^ q))
      atTop
      (𝓝 (Gaussian.gaussianMean 1
        (fun x => |gaussianNoiseOp 1 ρ (fun y => a + b * y 0) x| ^ q))) := by
  let f : (Fin 1 → ℝ) → ℝ := fun y => a + b * y 0
  have hf_meas : Measurable f :=
    measurable_const.add (measurable_const.mul (measurable_pi_apply 0))
  have hq0 : 0 ≤ q := le_trans zero_le_one hq
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable
      (fun x => |gaussianNoiseOp 1 ρ (truncAt f k) x| ^ q)
      (Gaussian.gaussianPi 1) := by
    intro k
    have hnoise : Measurable (gaussianNoiseOp 1 ρ (truncAt f k)) :=
      (stronglyMeasurable_gaussianNoiseOp 1 ρ (truncAt f k)
        (measurable_truncAt hf_meas k)).measurable
    exact ((Real.continuous_rpow_const hq0).measurable.comp hnoise.abs)
      |>.aestronglyMeasurable
  have hbound := integrable_affineNoiseMajorant_rpow hq ρ a b
  have hdom : ∀ k : ℕ, ∀ᵐ x ∂(Gaussian.gaussianPi 1),
      ‖|gaussianNoiseOp 1 ρ (truncAt f k) x| ^ q‖ ≤
        (|a + ρ * b * x 0| + gaussianAffineNoiseTail ρ b) ^ q := by
    intro k
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _)
        (abs_gaussianNoiseOp_truncAt_affineCoord_le ρ a b k x) hq0
  have hlim : ∀ᵐ x ∂(Gaussian.gaussianPi 1),
      Tendsto
        (fun k : ℕ => |gaussianNoiseOp 1 ρ (truncAt f k) x| ^ q)
        atTop
        (𝓝 (|gaussianNoiseOp 1 ρ f x| ^ q)) := by
    refine Filter.Eventually.of_forall fun x => ?_
    let c : Fin 1 → ℝ := fun _ => b
    have hfc : gaussianAffine a c = f := by
      funext y
      simp [gaussianAffine, Gaussian.linearFunctional, c, f]
    have hnoise : Tendsto
        (fun k : ℕ => gaussianNoiseOp 1 ρ (truncAt f k) x)
        atTop (𝓝 (gaussianNoiseOp 1 ρ f x)) := by
      simpa [hfc] using
        (tendsto_gaussianNoiseOp_truncAt_gaussianAffine ρ a c x)
    have hcont : Continuous (fun u : ℝ => |u| ^ q) :=
      (Real.continuous_rpow_const hq0).comp continuous_abs
    exact hcont.continuousAt.tendsto.comp hnoise
  have h := MeasureTheory.tendsto_integral_of_dominated_convergence
    (μ := Gaussian.gaussianPi 1)
    (F := fun k : ℕ => fun x => |gaussianNoiseOp 1 ρ (truncAt f k) x| ^ q)
    (f := fun x => |gaussianNoiseOp 1 ρ f x| ^ q)
    (fun x => (|a + ρ * b * x 0| + gaussianAffineNoiseTail ρ b) ^ q)
    hmeas hbound hdom hlim
  simpa [Gaussian.gaussianMean, f] using h

/-- The second moments of affine Gaussian clamps converge to the affine
second moment. -/
theorem tendsto_gaussianMean_sq_truncAt_affineCoord (a b : ℝ) :
    Tendsto
      (fun k : ℕ => Gaussian.gaussianMean 1
        (fun x => (truncAt (fun y => a + b * y 0) k x) ^ (2 : ℝ)))
      atTop
      (𝓝 (Gaussian.gaussianMean 1 (fun x => (a + b * x 0) ^ (2 : ℝ)))) := by
  let f : (Fin 1 → ℝ) → ℝ := fun x => a + b * x 0
  have hf_meas : Measurable f :=
    measurable_const.add (measurable_const.mul (measurable_pi_apply 0))
  have hf : MemLp f 2 (Gaussian.gaussianPi 1) := by
    apply (memLp_two_iff_integrable_sq hf_meas.aestronglyMeasurable).2
    have h := integrable_abs_affine_coord_rpow (q := 2) (by norm_num) a b
    exact h.congr (Filter.Eventually.of_forall fun x => by
      simp only [f]
      norm_num [Real.rpow_two, sq_abs])
  have h := tendsto_integral_abs_truncAt_rpow hf_meas hf 1 (by norm_num) (by norm_num)
  simpa only [Gaussian.gaussianMean, f, one_add_one_eq_two,
    Real.rpow_two, sq_abs] using h

/-- The sharp Gross--Nelson moment inequality for an affine standard-Gaussian
coordinate at every positive time.  This is the unbounded affine extension of
`gaussianOUHypercontractive_of_bdd_general`. -/
theorem gaussianOUHypercontractive_affineCoord_general
    (T : ℝ) (hT : 0 < T) (a b : ℝ) :
    Gaussian.gaussianMean 1
        (fun x =>
          |ornsteinUhlenbeck' 1 T (fun y => a + b * y 0) x| ^
            gaussianGrossQ T) ≤
      (Gaussian.gaussianMean 1 (fun x => (a + b * x 0) ^ (2 : ℝ))) ^
        (gaussianGrossQ T / 2) := by
  let f : (Fin 1 → ℝ) → ℝ := fun y => a + b * y 0
  have hf_meas : Measurable f :=
    measurable_const.add (measurable_const.mul (measurable_pi_apply 0))
  have hq : 1 ≤ gaussianGrossQ T := (gaussianGrossQ_one_lt T).le
  have hqhalf : 0 ≤ gaussianGrossQ T / 2 := by positivity
  have hlhs := tendsto_gaussianMean_abs_noise_truncAt_affineCoord_rpow
    hq (Real.exp (-T)) a b
  have hrhsMoment := tendsto_gaussianMean_sq_truncAt_affineCoord a b
  have hrhs : Tendsto
      (fun k : ℕ =>
        (Gaussian.gaussianMean 1
          (fun x => (truncAt f k x) ^ (2 : ℝ))) ^
            (gaussianGrossQ T / 2))
      atTop
      (𝓝 ((Gaussian.gaussianMean 1 (fun x => (f x) ^ (2 : ℝ))) ^
        (gaussianGrossQ T / 2))) :=
    (Real.continuousAt_rpow_const _ _ (Or.inr hqhalf)).tendsto.comp
      (by simpa [f] using hrhsMoment)
  have hineq : ∀ k : ℕ,
      Gaussian.gaussianMean 1
          (fun x =>
            |gaussianNoiseOp 1 (Real.exp (-T)) (truncAt f k) x| ^
              gaussianGrossQ T) ≤
        (Gaussian.gaussianMean 1
          (fun x => (truncAt f k x) ^ (2 : ℝ))) ^
            (gaussianGrossQ T / 2) := by
    intro k
    have hM : ∀ x, |truncAt f k x| ≤ (k : ℝ) + 1 :=
      abs_truncAt_le_bound f k
    simpa [ornsteinUhlenbeck'] using
      (gaussianOUHypercontractive_of_bdd_general
        (n := 1) (truncAt f k) (measurable_truncAt hf_meas k)
        (truncAt_bound_pos k) hM T hT)
  exact le_of_tendsto_of_tendsto
    (by simpa [ornsteinUhlenbeck', f] using hlhs)
    hrhs
    (Filter.Eventually.of_forall hineq)

/-- The Gross time corresponding to the Bonami exponent `q` has exactly the
paper's exponent and noise parameter. -/
lemma gaussian_bonami_time_spec {q : ℝ} (hq : 2 < q) :
    let T := Real.log (Real.sqrt (q - 1))
    0 < T ∧ gaussianGrossQ T = q ∧
      Real.exp (-T) = (q - 1) ^ (-(1 / 2 : ℝ)) := by
  dsimp
  have hx1 : 1 < q - 1 := by linarith
  have hx0 : 0 < q - 1 := lt_trans zero_lt_one hx1
  have hsqrt1 : 1 < Real.sqrt (q - 1) := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
    exact hx1
  have hsqrt0 : 0 < Real.sqrt (q - 1) :=
    lt_trans zero_lt_one hsqrt1
  refine ⟨Real.log_pos hsqrt1, ?_, ?_⟩
  · rw [gaussianGrossQ]
    have hexp :
        Real.exp (2 * Real.log (Real.sqrt (q - 1))) =
          (Real.sqrt (q - 1)) ^ (2 : ℕ) := by
      rw [show 2 * Real.log (Real.sqrt (q - 1)) =
        Real.log (Real.sqrt (q - 1)) +
          Real.log (Real.sqrt (q - 1)) by ring,
        Real.exp_add, Real.exp_log hsqrt0]
      ring
    rw [hexp, Real.sq_sqrt hx0.le]
    ring
  · rw [Real.exp_neg, Real.exp_log hsqrt0]
    rw [Real.rpow_neg hx0.le]
    congr 1
    rw [Real.sqrt_eq_rpow]

/-- The sharp root-free affine Gaussian Bonami inequality at exponent `q > 2`: the moment form
of the Gaussian case of the Bonami–Beckner theorem. -/
theorem gaussian_affine_bonami_moment {q : ℝ} (hq : 2 < q) (a b : ℝ) :
    Gaussian.gaussianMean 1
        (fun x =>
          |a + (q - 1) ^ (-(1 / 2 : ℝ)) * b * x 0| ^ q) ≤
      (Gaussian.gaussianMean 1 (fun x => (a + b * x 0) ^ (2 : ℝ))) ^
        (q / 2) := by
  let T : ℝ := Real.log (Real.sqrt (q - 1))
  obtain ⟨hT, hqT, hetaT⟩ := gaussian_bonami_time_spec hq
  have h := gaussianOUHypercontractive_affineCoord_general T hT a b
  have hou : ∀ x : Fin 1 → ℝ,
      ornsteinUhlenbeck' 1 T (fun y => a + b * y 0) x =
        a + Real.exp (-T) * b * x 0 := by
    intro x
    let c : Fin 1 → ℝ := fun _ => b
    have hfc : gaussianAffine a c = fun y : Fin 1 → ℝ => a + b * y 0 := by
      funext y
      simp [gaussianAffine, Gaussian.linearFunctional, c]
    unfold ornsteinUhlenbeck'
    rw [← hfc]
    have hh := gaussianNoiseOp_gaussianAffine (Real.exp (-T)) a c x
    simpa [gaussianAffine, Gaussian.linearFunctional, c, mul_assoc] using hh
  simp_rw [hou] at h
  rw [hqT, hetaT] at h
  exact h

/-- The standard Gaussian is sharply
`(2,q,(q-1)^(-1/2))`-hypercontractive in the full affine norm sense. -/
theorem gaussian_affine_bonami {q : ℝ} (hq : 2 < q) (a b : ℝ) :
    (Gaussian.gaussianMean 1
        (fun x =>
          |a + (q - 1) ^ (-(1 / 2 : ℝ)) * b * x 0| ^ q)) ^ q⁻¹ ≤
      (Gaussian.gaussianMean 1 (fun x => (a + b * x 0) ^ (2 : ℝ))) ^
        (1 / 2 : ℝ) := by
  have h := gaussian_affine_bonami_moment hq a b
  have hq0 : 0 ≤ q⁻¹ := inv_nonneg.mpr (by linarith)
  have hleft : 0 ≤ Gaussian.gaussianMean 1
      (fun x => |a + (q - 1) ^ (-(1 / 2 : ℝ)) * b * x 0| ^ q) :=
    integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hright : 0 ≤ Gaussian.gaussianMean 1
      (fun x => (a + b * x 0) ^ (2 : ℝ)) := by
    unfold Gaussian.gaussianMean
    exact integral_nonneg fun x => by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      positivity
  calc
    (Gaussian.gaussianMean 1
        (fun x =>
          |a + (q - 1) ^ (-(1 / 2 : ℝ)) * b * x 0| ^ q)) ^ q⁻¹
        ≤ ((Gaussian.gaussianMean 1 (fun x => (a + b * x 0) ^ (2 : ℝ))) ^
            (q / 2)) ^ q⁻¹ := Real.rpow_le_rpow hleft h hq0
    _ = (Gaussian.gaussianMean 1 (fun x => (a + b * x 0) ^ (2 : ℝ))) ^
        (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul hright]
      congr 1
      field_simp

end

end Hypercontractivity
end Gaussian
