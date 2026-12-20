import Gaussian.Measure.Range01.Affine
import Gaussian.OU.ViaNoiseOp
import Gaussian.NoiseStability.BooleanBridge
import Gaussian.Measure.Range01.Integrable
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.UniformSpace.Uniformizable
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open Classical

noncomputable section

namespace KernelInterior

/-!
# Interior bounds for `P_t f`, and the ε-perturbation

This file gives two ways to obtain functions with values strictly inside `(0, 1)` without a
global interiority hypothesis `ε ≤ f ≤ 1-ε`:

1. If `0 ≤ f ≤ 1` and `gaussianMean n f ∈ (0,1)`, then for every `t > 0` and `x` we have
   `ornsteinUhlenbeck' n t f x ∈ (0,1)`.

   The proof uses that the Ornstein–Uhlenbeck kernel measure at time `t` is a nondegenerate
   Gaussian, hence mutually absolutely continuous with the standard Gaussian measure (both are
   equivalent to Lebesgue measure).

2. The ε-perturbation `fε := ε + (1-2ε) f` takes values in `[ε, 1-ε]`, and `P_t fε` is the same
   affine function of `P_t f`.
-/

/-!
## Absolute continuity for finite products
-/

/-- If `μ i ≪ ν i` for every coordinate `i : Fin n` (all σ-finite), then
`Measure.pi μ ≪ Measure.pi ν`.

This is used to transfer positivity of the measure of `Function.support f` between
nondegenerate Gaussians. -/

theorem absolutelyContinuous_pi_fin
    {n : ℕ} {μ ν : Fin n → Measure ℝ} [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (hμν : ∀ i, μ i ≪ ν i) :
    Measure.pi μ ≪ Measure.pi ν := by
  classical
  induction n with
  | zero =>
      -- `Fin 0 → ℝ` is a singleton type, so all measures coincide.
      have hμν' : μ = ν := by
        funext i
        exact (Fin.elim0 i)
      simpa [hμν'] using (Measure.absolutelyContinuous_rfl : (Measure.pi μ ≪ Measure.pi μ))
  | succ n ih =>
      -- Split off one coordinate using `piFinSuccAbove 0`.
      let e : (Fin (n + 1) → ℝ) ≃ᵐ (ℝ × (Fin n → ℝ)) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (0 : Fin (n + 1))
      let μtail : Fin n → Measure ℝ := fun j => μ ((0 : Fin (n + 1)).succAbove j)
      let νtail : Fin n → Measure ℝ := fun j => ν ((0 : Fin (n + 1)).succAbove j)
      have htail : ∀ j, μtail j ≪ νtail j := fun j => hμν ((0 : Fin (n + 1)).succAbove j)
      have hprod :
          (μ 0).prod (Measure.pi μtail) ≪ (ν 0).prod (Measure.pi νtail) := by
        exact (hμν 0).prod (ih htail)
      -- Transfer the `prod` absolute continuity back through the measurable equivalence.
      refine Measure.AbsolutelyContinuous.mk fun s hs hνs => ?_
      have hs' : MeasurableSet (e '' s) := (e.measurableSet_image).2 hs
      have hmapμ :
          Measure.map e (Measure.pi μ) = (μ 0).prod (Measure.pi μtail) := by
        simpa [e, μtail] using
          (measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => ℝ)
            (μ := μ) (i := (0 : Fin (n + 1)))).map_eq
      have hmapν :
          Measure.map e (Measure.pi ν) = (ν 0).prod (Measure.pi νtail) := by
        simpa [e, νtail] using
          (measurePreserving_piFinSuccAbove (α := fun _ : Fin (n + 1) => ℝ)
            (μ := ν) (i := (0 : Fin (n + 1)))).map_eq
      have hνprod : ((ν 0).prod (Measure.pi νtail)) (e '' s) = 0 := by
        have : ((ν 0).prod (Measure.pi νtail)) (e '' s) = (Measure.pi ν) s := by
          calc
            ((ν 0).prod (Measure.pi νtail)) (e '' s)
                = (Measure.map e (Measure.pi ν)) (e '' s) := by simp [hmapν]
            _ = (Measure.pi ν) (e ⁻¹' (e '' s)) := by
                  simpa using (Measure.map_apply e.measurable hs')
            _ = (Measure.pi ν) s := by simp [e.preimage_image]
        simpa [this] using hνs
      -- Apply absolute continuity on the `prod` side, then transfer back.
      have hμprod : ((μ 0).prod (Measure.pi μtail)) (e '' s) = 0 := hprod hνprod
      have : (Measure.pi μ) s = ((μ 0).prod (Measure.pi μtail)) (e '' s) := by
        have : ((μ 0).prod (Measure.pi μtail)) (e '' s) = (Measure.pi μ) s := by
          calc
            ((μ 0).prod (Measure.pi μtail)) (e '' s)
                = (Measure.map e (Measure.pi μ)) (e '' s) := by simp [hmapμ]
            _ = (Measure.pi μ) (e ⁻¹' (e '' s)) := by
                  simpa using (Measure.map_apply e.measurable hs')
            _ = (Measure.pi μ) s := by simp [e.preimage_image]
        simp [this]
      simpa [this] using hμprod

/-- If `f ≥ 0` is integrable and has positive Gaussian mean, its support has positive standard
Gaussian measure. -/
private theorem measure_support_pos_of_integral_pos
    {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))
    (hpos : 0 < gaussianMean n f) :
    0 < (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) (Function.support f) := by
  classical
  set γn : Measure (Fin n → ℝ) :=
    Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hpos' : 0 < ∫ x : Fin n → ℝ, f x ∂γn := by
    simpa [Gaussian.gaussianMean, _root_.gaussianMean, γn] using hpos
  have :
      0 < γn (Function.support f) := by
        simpa [γn] using
          (MeasureTheory.integral_pos_iff_support_of_nonneg_ae (f := f) (μ := γn)
              (Filter.Eventually.of_forall hf_nonneg) hf_int).1 hpos'
  simpa [γn] using this

/-!
## Interior bound for `P_t f`
-/

/-- If `f` is measurable with values in `[0, 1]` and `0 < E f < 1`, then `0 < P_t f(x) < 1` for
every `t > 0` and every `x`.

The proof identifies the Ornstein–Uhlenbeck kernel measure at `t > 0` with a product of
nondegenerate Gaussians, uses its equivalence with the standard Gaussian measure, and transfers
positivity of the measure of the support via `integral_pos_iff_support_of_nonneg_ae`; the upper
bound applies the same argument to `1 - f`. -/

theorem ornsteinUhlenbeck'_mem_Ioo_of_gaussianMean_mem_Ioo
    {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hμ : 0 < gaussianMean n f ∧ gaussianMean n f < 1)
    {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) :
    ornsteinUhlenbeck' n t f x ∈ Set.Ioo (0 : ℝ) 1 := by
  classical
  let γn : Measure (Fin n → ℝ) :=
    Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal))
  have hf_nonneg : ∀ y, 0 ≤ f y := fun y => (hf_range y).1

  -- OU parameters and the affine map A(z) = ρx + σz
  let ρ : ℝ := Real.exp (-t)
  let σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hρpos : 0 < ρ := by simpa [ρ] using Real.exp_pos (-t)
  have hρlt1 : ρ < 1 := by
    have : (-t) < 0 := by linarith
    simpa [ρ] using (Real.exp_lt_one_iff.mpr this)
  have hσpos : 0 < σ := by
    have hρsq_lt1 : ρ ^ 2 < 1 := by nlinarith [hρpos, hρlt1]
    have : 0 < (1 - ρ ^ 2) := by linarith
    simpa [σ] using Real.sqrt_pos.2 this
  have hσne : σ ≠ 0 := ne_of_gt hσpos
  let vσ : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩
  have hvσ : vσ ≠ 0 := by
    intro h
    have hsq : σ ^ 2 = 0 := by
      exact congrArg NNReal.toReal h
    exact hσne (sq_eq_zero_iff.mp hsq)

  let A : (Fin n → ℝ) → (Fin n → ℝ) := fun z i => ρ * x i + σ * z i
  have hA_meas : Measurable A := by
    refine Measurable.of_eval (fun i => ?_)
    exact (measurable_const.add (measurable_const.mul (measurable_pi_apply i)))
  let κ : Measure (Fin n → ℝ) := Measure.map A γn

  -- `γn ≪ κ`, by identifying `κ` as a product of nondegenerate Gaussians.
  have hγn_ac_κ : γn ≪ κ := by
    -- κ is the product of the 1D pushforwards
    have hκ_pi :
        κ =
          Measure.pi (fun i : Fin n =>
            (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)).map (fun z : ℝ => ρ * x i + σ * z)) := by
      have hf :
          ∀ i : Fin n, AEMeasurable (fun z : ℝ => ρ * x i + σ * z)
            (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)) := by
        intro i
        exact (measurable_const.add (measurable_const.mul measurable_id)).aemeasurable
      simpa [κ, γn, A] using
        (Measure.pi_map_pi
          (μ := fun _ : Fin n => ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal))
          (f := fun i z => ρ * x i + σ * z) hf)
    -- Identify each 1D pushforward as a Gaussian with variance `vσ`.
    have hγ_map : ∀ i : Fin n,
        (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)).map (fun z : ℝ => ρ * x i + σ * z) =
          ProbabilityTheory.gaussianReal (ρ * x i) vσ := by
      intro i
      -- map by `σ * ·`, then by `· + ρ*x_i`
      have hmul :
          (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)).map (fun z : ℝ => σ * z)
            = ProbabilityTheory.gaussianReal (0 : ℝ) (.mk (σ ^ 2) (sq_nonneg σ)) := by
        simpa [mul_zero] using
          ProbabilityTheory.gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : NNReal)) σ
      have hmul' :
          (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)).map (fun z : ℝ => σ * z) =
            ProbabilityTheory.gaussianReal (0 : ℝ) vσ := by
        have hvσ_eq : (.mk (σ ^ 2) (sq_nonneg σ) : NNReal) = vσ := by
          ext
          rfl
        simpa [hvσ_eq] using hmul
      have hadd :
          (ProbabilityTheory.gaussianReal (0 : ℝ) vσ).map (fun z : ℝ => z + ρ * x i)
            = ProbabilityTheory.gaussianReal (ρ * x i) vσ := by
        simpa using
          (ProbabilityTheory.gaussianReal_map_add_const (μ := (0 : ℝ)) (v := vσ) (ρ * x i))
      calc
        (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)).map (fun z : ℝ => ρ * x i + σ * z)
            = (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)).map (fun z : ℝ => (σ * z) + ρ * x i) := by
                ext s hs
                simp [add_comm, mul_comm]
        _ =
              ((ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)).map (fun z : ℝ => σ * z)).map
                (fun z : ℝ => z + ρ * x i) := by
                symm
                change
                  ((ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)).map
                      (fun z : ℝ => σ * z)).map (fun z : ℝ => z + ρ * x i) =
                    (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)).map
                      ((fun z : ℝ => z + ρ * x i) ∘ fun z : ℝ => σ * z)
                exact Measure.map_map
                  (μ := ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal))
                  (f := fun z : ℝ => σ * z) (g := fun z : ℝ => z + ρ * x i)
                  (by fun_prop) (by fun_prop)
        _ = ProbabilityTheory.gaussianReal (ρ * x i) vσ := by simpa [hmul'] using hadd
    -- Coordinatewise absolute continuity, lifted to `Fin n`.
    have hcoord :
        ∀ i : Fin n,
          (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal))
            ≪ (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)).map (fun z : ℝ => ρ * x i + σ * z) := by
      intro i
      -- γ ≪ volume ≪ gaussianReal(ρ x_i, vσ)
      have h1 :
          ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal) ≪ (volume : Measure ℝ) :=
        ProbabilityTheory.gaussianReal_absolutelyContinuous (μ := (0 : ℝ)) (v := (1 : NNReal))
          (by simp)
      have h2 :
          (volume : Measure ℝ) ≪
            (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)).map (fun z : ℝ => ρ * x i + σ * z) := by
        simpa [hγ_map i] using
          (ProbabilityTheory.gaussianReal_absolutelyContinuous' (μ := (ρ * x i)) (v := vσ) hvσ)
      exact h1.trans h2
    have :
        ∀ i : Fin n,
          SigmaFinite
            ((ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)).map (fun z : ℝ => ρ * x i + σ * z)) := by
      intro i
      simpa [hγ_map i] using (inferInstance : SigmaFinite (ProbabilityTheory.gaussianReal (ρ * x i) vσ))
    have hpi_ac :
        Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal))
          ≪ Measure.pi (fun i : Fin n =>
              (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)).map (fun z : ℝ => ρ * x i + σ * z)) :=
      absolutelyContinuous_pi_fin (n := n)
        (μ := fun _ : Fin n => ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal))
        (ν := fun i : Fin n =>
          (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)).map (fun z : ℝ => ρ * x i + σ * z)) hcoord
    simpa [γn, hκ_pi] using hpi_ac

  -- Support positivity under `γn` from the mean hypothesis, and transfer to `κ`.
  have hf_int_γn : Integrable f γn := by
    change Integrable f (gaussianPi n)
    exact integrable_of_range01 (n := n) (f := f) hf_meas hf_range
  have hSupp_γn : 0 < γn (Function.support f) := by
    change
      0 <
        (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)))
          (Function.support f)
    exact measure_support_pos_of_integral_pos (n := n) (f := f) hf_nonneg hf_int_γn hμ.1
  have hSupp_κ : 0 < κ (Function.support f) := by
    by_contra hnot
    have hκ0 : κ (Function.support f) = 0 :=
      le_antisymm (le_of_not_gt hnot) (zero_le)
    have hγn0 : γn (Function.support f) = 0 := hγn_ac_κ hκ0
    exact (hSupp_γn.ne' hγn0)

  -- write `P_t f(x)` as an integral under `κ`
  have hf_int_κ : Integrable f κ := by
    have hmeas : AEStronglyMeasurable f κ := hf_meas.aestronglyMeasurable
    have hdom : Integrable (fun _ : Fin n → ℝ => (1 : ℝ)) κ := integrable_const 1
    refine Integrable.mono' hdom hmeas ?_
    refine ae_of_all _ ?_
    intro y
    have hy0 : 0 ≤ f y := (hf_range y).1
    have hy1 : f y ≤ 1 := (hf_range y).2
    simpa [Real.norm_eq_abs, abs_of_nonneg hy0] using hy1
  have hPt :
      ornsteinUhlenbeck' n t f x = ∫ y : Fin n → ℝ, f y ∂κ := by
    -- `P_t f(x)` is the integral of `f ∘ A` under `γn`.
    unfold ornsteinUhlenbeck' gaussianNoiseOp
    have : (∫ z : Fin n → ℝ, f (fun i => ρ * x i + σ * z i) ∂γn)
        = ∫ y : Fin n → ℝ, f y ∂κ := by
      have hf_sm : StronglyMeasurable f := hf_meas.stronglyMeasurable
      have h := @MeasureTheory.integral_map_of_stronglyMeasurable
        (Fin n → ℝ) ℝ _ _ _ γn (Fin n → ℝ) _ A hA_meas f hf_sm
      simp only [κ, A] at h ⊢
      exact h.symm
    simp only [γn, ρ, σ] at this ⊢
    convert this using 2
  have hPt_pos : 0 < ornsteinUhlenbeck' n t f x := by
    have hpos_iff :=
      (MeasureTheory.integral_pos_iff_support_of_nonneg_ae (f := f) (μ := κ)
          (Filter.Eventually.of_forall hf_nonneg) hf_int_κ)
    have : 0 < ∫ y : Fin n → ℝ, f y ∂κ := hpos_iff.2 hSupp_κ
    simpa [hPt] using this

  -- Upper bound by applying the same argument to `g := 1 - f`.
  let g : (Fin n → ℝ) → ℝ := fun y => 1 - f y
  have hg_meas : Measurable g := by
    exact measurable_const.sub hf_meas
  have hg_range : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := by
    intro y
    have hy0 : 0 ≤ f y := (hf_range y).1
    have hy1 : f y ≤ 1 := (hf_range y).2
    constructor <;> linarith
  have hmean_g_pos : 0 < gaussianMean n g := by
    -- `E[1-f] = 1 - E[f]` and `E[f] < 1`.
    have : gaussianMean n g = 1 - gaussianMean n f := by
      have hf_int : Integrable f γn := hf_int_γn
      have h1_int : Integrable (fun _ : Fin n → ℝ => (1 : ℝ)) γn := integrable_const 1
      have hsub :
          (∫ y : Fin n → ℝ, g y ∂γn) = (∫ y : Fin n → ℝ, (1 : ℝ) ∂γn) - ∫ y, f y ∂γn := by
        simpa [g] using (MeasureTheory.integral_sub h1_int hf_int)
      have hprob : IsProbabilityMeasure γn := by infer_instance
      calc
        gaussianMean n g = ∫ y : Fin n → ℝ, g y ∂γn := by
          simp [Gaussian.gaussianMean, _root_.gaussianMean, γn]
        _ = (∫ y : Fin n → ℝ, (1 : ℝ) ∂γn) - ∫ y, f y ∂γn := hsub
        _ = 1 - gaussianMean n f := by
          simp [Gaussian.gaussianMean, _root_.gaussianMean, γn]
    have : 0 < 1 - gaussianMean n f := sub_pos.mpr hμ.2
    simp_all
  have hPg_pos : 0 < ornsteinUhlenbeck' n t g x := by
    -- same proof as `hPt_pos`, with `g`.
    have hg_nonneg : ∀ y, 0 ≤ g y := fun y => (hg_range y).1
    have hg_int_γn : Integrable g γn := by
      change Integrable g (gaussianPi n)
      exact integrable_of_range01 (n := n) (f := g) hg_meas hg_range
    have hSupp_g_γn : 0 < γn (Function.support g) := by
      change
        0 <
          (Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)))
            (Function.support g)
      exact measure_support_pos_of_integral_pos (n := n) (f := g) hg_nonneg hg_int_γn
        hmean_g_pos
    have hSupp_g_κ : 0 < κ (Function.support g) := by
      by_contra hnot
      have hκ0 : κ (Function.support g) = 0 :=
        le_antisymm (le_of_not_gt hnot) (zero_le)
      have hγn0 : γn (Function.support g) = 0 := hγn_ac_κ hκ0
      exact (hSupp_g_γn.ne' hγn0)
    have hg_int_κ : Integrable g κ := by
      have hmeas : AEStronglyMeasurable g κ := hg_meas.aestronglyMeasurable
      have hdom : Integrable (fun _ : Fin n → ℝ => (1 : ℝ)) κ := integrable_const 1
      refine Integrable.mono' hdom hmeas ?_
      refine ae_of_all _ ?_
      intro y
      have hy0 : 0 ≤ g y := (hg_range y).1
      have hy1 : g y ≤ 1 := (hg_range y).2
      simpa [Real.norm_eq_abs, abs_of_nonneg hy0] using hy1
    have hPg :
        ornsteinUhlenbeck' n t g x = ∫ y : Fin n → ℝ, g y ∂κ := by
      unfold ornsteinUhlenbeck' gaussianNoiseOp
      have : (∫ z : Fin n → ℝ, g (fun i => ρ * x i + σ * z i) ∂γn)
          = ∫ y : Fin n → ℝ, g y ∂κ := by
        have hg_sm : StronglyMeasurable g := hg_meas.stronglyMeasurable
        have h := @MeasureTheory.integral_map_of_stronglyMeasurable
          (Fin n → ℝ) ℝ _ _ _ γn (Fin n → ℝ) _ A hA_meas g hg_sm
        simp only [κ, A] at h ⊢
        exact h.symm
      simpa [γn, ρ, σ] using this
    have hpos_iff :=
      (MeasureTheory.integral_pos_iff_support_of_nonneg_ae (f := g) (μ := κ)
          (Filter.Eventually.of_forall (fun y => (hg_range y).1)) hg_int_κ)
    have : 0 < ∫ y : Fin n → ℝ, g y ∂κ := hpos_iff.2 hSupp_g_κ
    simpa [hPg] using this

  have hPt_lt1 : ornsteinUhlenbeck' n t f x < 1 := by
    -- `P_t(1-f) = 1 - P_t f`.
    have hlin : ornsteinUhlenbeck' n t g x = 1 - ornsteinUhlenbeck' n t f x := by
      unfold ornsteinUhlenbeck' gaussianNoiseOp
      have hf_int :
          Integrable (fun z : Fin n → ℝ => f (fun i => ρ * x i + σ * z i)) γn := by
        have hmeas :
            AEStronglyMeasurable (fun z : Fin n → ℝ => f (fun i => ρ * x i + σ * z i)) γn := by
          exact (hf_meas.comp hA_meas).aestronglyMeasurable
        have hdom : Integrable (fun _ : Fin n → ℝ => (1 : ℝ)) γn := integrable_const 1
        refine Integrable.mono' hdom hmeas ?_
        refine ae_of_all _ ?_
        intro z
        have hz0 : 0 ≤ f (fun i => ρ * x i + σ * z i) := (hf_range _).1
        have hz1 : f (fun i => ρ * x i + σ * z i) ≤ 1 := (hf_range _).2
        simpa [Real.norm_eq_abs, abs_of_nonneg hz0] using hz1
      have h1_int : Integrable (fun _ : Fin n → ℝ => (1 : ℝ)) γn := integrable_const 1
      have hprob_γn : IsProbabilityMeasure γn := by infer_instance
      have hint :
          (∫ z : Fin n → ℝ, g (fun i => ρ * x i + σ * z i) ∂γn) =
            1 - ∫ z : Fin n → ℝ, f (fun i => ρ * x i + σ * z i) ∂γn := by
        simp only [g]
        rw [MeasureTheory.integral_sub h1_int hf_int]
        rw [MeasureTheory.integral_const, smul_eq_mul, mul_one, probReal_univ]
      simp only [g, ρ, σ, γn] at hint ⊢
      exact hint
    have : 0 < 1 - ornsteinUhlenbeck' n t f x := by
      simpa [hlin] using hPg_pos
    linarith

  exact ⟨hPt_pos, hPt_lt1⟩

/-!
## ε-perturbation
-/

/-- The ε-perturbation `fε = ε + (1 - 2ε) f` of `f`, which maps `[0, 1]` into `[ε, 1 - ε]`. -/
noncomputable def epsPerturb {n : ℕ} (ε : ℝ) (f : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  fun x => ε + (1 - 2 * ε) * f x

/-- For `f` with values in `[0, 1]` and `0 < ε < 1/2`, the perturbation `epsPerturb ε f` takes
values in `[ε, 1 - ε]`. -/
theorem epsPerturb_interior
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {ε : ℝ} (hε : 0 < ε ∧ ε < (1 / 2 : ℝ)) :
    ∀ x, ε ≤ epsPerturb (n := n) ε f x ∧ epsPerturb (n := n) ε f x ≤ 1 - ε := by
  intro x
  simpa [epsPerturb] using
    Gaussian.affine01_interior (le_of_lt hε.2) (hf_range x).1 (hf_range x).2

/-- For measurable `f` with values in `[0, 1]`, `P_t (ε + (1 - 2ε) f) = ε + (1 - 2ε) P_t f`. -/
theorem ornsteinUhlenbeck'_epsPerturb
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf_meas : Measurable f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (t : ℝ) (ε : ℝ) (x : Fin n → ℝ) :
    ornsteinUhlenbeck' n t (epsPerturb (n := n) ε f) x =
      ε + (1 - 2 * ε) * ornsteinUhlenbeck' n t f x := by
  classical
  -- Expand as a Gaussian integral and use linearity.
  unfold ornsteinUhlenbeck' gaussianNoiseOp epsPerturb
  set γn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hprob : IsProbabilityMeasure γn := by infer_instance
  have hf_int :
      Integrable (fun z : Fin n → ℝ =>
        f (fun i => Real.exp (-t) * x i + Real.sqrt (1 - Real.exp (-2 * t)) * z i)) γn := by
    have hmeas :
        AEStronglyMeasurable
          (fun z : Fin n → ℝ =>
            f (fun i => Real.exp (-t) * x i + Real.sqrt (1 - Real.exp (-2 * t)) * z i)) γn := by
      have hφ : Measurable (fun z : Fin n → ℝ =>
          fun i => Real.exp (-t) * x i + Real.sqrt (1 - Real.exp (-2 * t)) * z i) := by
        refine Measurable.of_eval (fun i => ?_)
        exact (measurable_const.add (measurable_const.mul (measurable_pi_apply i)))
      exact (hf_meas.comp hφ).aestronglyMeasurable
    have hdom : Integrable (fun _ : Fin n → ℝ => (1 : ℝ)) γn := integrable_const 1
    refine Integrable.mono' hdom hmeas ?_
    refine ae_of_all _ ?_
    intro z
    have hz0 : 0 ≤ f (fun i => Real.exp (-t) * x i + Real.sqrt (1 - Real.exp (-2 * t)) * z i) :=
      (hf_range _).1
    have hz1 : f (fun i => Real.exp (-t) * x i + Real.sqrt (1 - Real.exp (-2 * t)) * z i) ≤ 1 :=
      (hf_range _).2
    rw [Real.norm_eq_abs, abs_of_nonneg hz0]
    exact hz1
  have hε_int : Integrable (fun _ : Fin n → ℝ => ε) γn := integrable_const ε
  have hexp_eq : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hcomp_int :
      Integrable (fun z : Fin n → ℝ => (1 - 2 * ε) *
        f (fun i => Real.exp (-t) * x i + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i)) γn := by
    simp only [hexp_eq] at hf_int ⊢
    exact hf_int.const_mul _
  rw [MeasureTheory.integral_add hε_int hcomp_int]
  rw [MeasureTheory.integral_const, smul_eq_mul, probReal_univ, one_mul]
  congr 1
  simp only [hexp_eq] at hf_int ⊢
  have heq : ∀ z : Fin n → ℝ,
      (1 - 2 * ε) * f (fun i => Real.exp (-t) * x i + Real.sqrt (1 - Real.exp (-2 * t)) * z i)
      = (1 - 2 * ε) • f (fun i => Real.exp (-t) * x i + Real.sqrt (1 - Real.exp (-2 * t)) * z i) := by
    intro z; rfl
  simp_rw [heq]
  rw [MeasureTheory.integral_smul, smul_eq_mul]

end KernelInterior

end

end Gaussian
