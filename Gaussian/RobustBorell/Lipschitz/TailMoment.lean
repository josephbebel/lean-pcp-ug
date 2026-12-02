import Gaussian.CDF.Neg
import Gaussian.Bivariate.Decomposition
import Gaussian.Borell.RtDeriv.SwapBase
import Gaussian.NoiseStability.BooleanBridge
import ForMathlib.Data.Real.MulCancelCompat
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.CDF
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Fourier.BoundedContinuousFunctionChar
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Gaussian.Isoperimetry.CoordMeasure
import Gaussian.Isoperimetry.SetLevel

/-!
# Tail and exp-moment bounds for Lipschitz functions of correlated Gaussians

For an `L`-Lipschitz `v` on the coordinate Gaussian space `Fin n → ℝ` and a `ρ`-correlated
Gaussian pair `(X, Y)`, `0 < ρ < 1`, this file proves Lemma 6.3 of Mossel–Neeman, *Robust
optimality of Gaussian noise stability*:

* `gaussian_concentration_lipschitz_median_zero`: Gaussian concentration in median-zero tail form;
* `lipschitz_tail_bound`: `P(v(X) - v(Y) ≥ L s √(2(1-ρ))) ≤ 1 - Φ(s)` for `s > 0`;
* `lipschitz_exp_moment_bound`: for `0 ≤ β` with `4βL² < 1`,
  `E_ρ[exp(β(v(X)-v(Y))²/(1-ρ))] ≤ 1/√(1-4βL²)`.
-/

open Finset

namespace Gaussian.RobustBorell

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-- Gaussian concentration for Lipschitz functions with median zero: if `g` is `L`-Lipschitz
(`L > 0`, sup norm on `Fin n → ℝ`) and `{g ≤ 0}` has standard Gaussian measure at least `1/2`, then
`μ{g ≥ L*s} ≤ 1 - Φ(s)` for `s > 0`.

The proof applies the Gaussian isoperimetric inequality to the thickening of `{g ≤ 0}` by `s`,
which the Lipschitz condition keeps disjoint from `{g ≥ L*s}`. -/
lemma gaussian_concentration_lipschitz_median_zero {n : ℕ}
    (g : (Fin n → ℝ) → ℝ) (L : ℝ) (hL : 0 < L)
    (hg_meas : Measurable g) (hg_lip : LipschitzWith ⟨L, hL.le⟩ g)
    (h_median :
      (1 / 2 : ENNReal) ≤
          (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
            {x | g x ≤ 0}) (s : ℝ) (hs : 0 < s) :
    (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
        {x | g x ≥ L * s} ≤ ENNReal.ofReal (1 - stdNormalCDF s) := by
  classical
  let μn : Measure (Fin n → ℝ) := gaussianMeasureCoord n
  have : IsProbabilityMeasure μn := by
    simpa [μn, gaussianMeasureCoord] using (MeasureTheory.Measure.pi.instIsProbabilityMeasure
      (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))

  -- Sublevel set at the median.
  let A : Set (Fin n → ℝ) := {x | g x ≤ 0}
  have hA_meas : MeasurableSet A := by
    have : MeasurableSet (g ⁻¹' Set.Iic (0 : ℝ)) := hg_meas measurableSet_Iic
    simpa [A, Set.preimage, Set.mem_Iic] using this

  -- Tail event.
  let T : Set (Fin n → ℝ) := {x | g x ≥ L * s}
  have hT_meas : MeasurableSet T := by
    have : MeasurableSet (g ⁻¹' Set.Ici (L * s)) := hg_meas measurableSet_Ici
    simpa [T, Set.preimage, Set.mem_Ici] using this

  -- If `x` is within distance `< s` of `A`, then `g x < L * s`.
  have hTail_subset :
      T ⊆ (Metric.thickening s A)ᶜ := by
    intro x hxT hxThick
    rcases (Metric.mem_thickening_iff.mp hxThick) with ⟨z, hzA, hxz⟩
    have hz0 : g z ≤ 0 := hzA
    have hLip := hg_lip.norm_sub_le x z
    -- `|g x - g z| ≤ L * dist x z < L * s` and `g z ≤ 0`, so `g x < L * s`.
    have hx_lt : g x < L * s := by
      have hxz_lt : dist x z < s := hxz
      have hdist_lt : (L : ℝ) * dist x z < L * s := by
        -- `ForMathlib.Compat.mul_lt_mul_of_pos_left_real` replaces `mul_lt_mul_of_pos_left`, which
        -- needs a `PosMulStrictMono ℝ` instance.
        exact ForMathlib.Compat.mul_lt_mul_of_pos_left_real (a := L) (b := dist x z) (c := s) hL hxz_lt
      have habs : |g x - g z| < L * s :=
        lt_of_le_of_lt hLip hdist_lt
      have hsub : g x - g z < L * s := lt_of_le_of_lt (le_abs_self _) habs
      have : g x < L * s + g z := by linarith
      exact lt_of_lt_of_le (by simpa [add_comm, add_left_comm, add_assoc] using this) (by linarith)
    exact (not_lt_of_ge hxT) hx_lt

  have hTail_le_compl : μn T ≤ μn (Metric.thickening s A)ᶜ :=
    MeasureTheory.measure_mono hTail_subset

  -- Gaussian isoperimetry bounds `μn (thickening s A)` from below.
  have h_thick_toReal :
      (μn (Metric.thickening s A)).toReal ≥ stdNormalCDF s := by
    simpa [μn, gaussianMeasureCoord, A] using
      (gaussian_isoperimetric_halfspace (n := n) (A := A) (s := s) hs hA_meas
        (by simpa [μn, gaussianMeasureCoord, A] using h_median))

  have h_thick_ge : ENNReal.ofReal (stdNormalCDF s) ≤ μn (Metric.thickening s A) := by
    have hne : μn (Metric.thickening s A) ≠ ⊤ := MeasureTheory.measure_ne_top _ _
    exact (ENNReal.ofReal_le_iff_le_toReal hne).2 h_thick_toReal

  have h_compl_le :
      μn (Metric.thickening s A)ᶜ ≤ 1 - ENNReal.ofReal (stdNormalCDF s) := by
    simpa using
      (MeasureTheory.prob_compl_le_one_sub_of_le_prob (μ := μn) (s := Metric.thickening s A)
        h_thick_ge (Metric.isOpen_thickening.measurableSet))

  have h_one_sub :
      (1 : ENNReal) - ENNReal.ofReal (stdNormalCDF s) = ENNReal.ofReal (1 - stdNormalCDF s) := by
    have h0 : 0 ≤ stdNormalCDF s := stdNormalCDF_nonneg s
    calc
      (1 : ENNReal) - ENNReal.ofReal (stdNormalCDF s)
          = ENNReal.ofReal (1 : ℝ) - ENNReal.ofReal (stdNormalCDF s) := by
              simp [ENNReal.ofReal_one]
      _ = ENNReal.ofReal (1 - stdNormalCDF s) := by
            simpa [ENNReal.ofReal_one] using
              (ENNReal.ofReal_sub (p := (1 : ℝ)) (q := stdNormalCDF s) h0).symm

  have : μn T ≤ ENNReal.ofReal (1 - stdNormalCDF s) := by
    calc
      μn T ≤ μn (Metric.thickening s A)ᶜ := hTail_le_compl
      _ ≤ 1 - ENNReal.ofReal (stdNormalCDF s) := h_compl_le
      _ = ENNReal.ofReal (1 - stdNormalCDF s) := h_one_sub
  simpa [μn, gaussianMeasureCoord, T] using this

/-- The first part of Lemma 6.3 of Mossel–Neeman: if `v` is `L`-Lipschitz (`L > 0`) and
`0 < ρ < 1`, then for every `s > 0`, `P_ρ(v(X) - v(Y) ≥ L s √(2(1-ρ))) ≤ 1 - Φ(s)`.

The proof writes `X = Z₁ + Z₂`, `Y = Z₁ - Z₂` with independent Gaussians `Z₁`, `Z₂`
(`Z₂` of variance `(1-ρ)/2` per coordinate) and, for each fixed `Z₁`, applies
`gaussian_concentration_lipschitz_median_zero` to the odd function `z ↦ v(Z₁ + z) - v(Z₁ - z)`. -/
theorem lipschitz_tail_bound {n : ℕ} (v : (Fin n → ℝ) → ℝ) (L : ℝ)
    (hL : 0 < L)
    (hv_lip : LipschitzWith ⟨L, hL.le⟩ v)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) (s : ℝ) (hs : 0 < s) :
    gaussianProbability2 ρ (fun x y => v x - v y ≥ L * s * Real.sqrt (2 * (1 - ρ))) ≤
      1 - stdNormalCDF s := by
  classical
  -- The joint law of `n` independent `ρ`-correlated Gaussian pairs.
  let μn : Measure (Fin n → ℝ × ℝ) := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  have : IsProbabilityMeasure μn := by
    simpa [μn] using
      (MeasureTheory.Measure.pi.instIsProbabilityMeasure (fun _ : Fin n => bivariateGaussian ρ))

  let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
  let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
  -- `Z₁ = (x + y)/2` and `Z₂ = (x - y)/2`, coordinatewise.
  let Z1 : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => ((xy i).1 + (xy i).2) / 2
  let Z2 : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => ((xy i).1 - (xy i).2) / 2
  have h_event_eq :
      {xy | v (x_coords xy) - v (y_coords xy) ≥ L * s * Real.sqrt (2 * (1 - ρ))} =
        {xy | v (Z1 xy + Z2 xy) - v (Z1 xy - Z2 xy) ≥ L * s * Real.sqrt (2 * (1 - ρ))} := by
    ext xy
    have hx : x_coords xy = Z1 xy + Z2 xy := by
      ext i; simp only [x_coords, Z1, Z2, Pi.add_apply]; ring
    have hy : y_coords xy = Z1 xy - Z2 xy := by
      ext i; simp only [y_coords, Z1, Z2, Pi.sub_apply]; ring
    simp only [Set.mem_ofPred_eq, hx, hy]

  let c : ENNReal := ENNReal.ofReal (1 - stdNormalCDF s)

  -- Linear change of variables per coordinate: `(x, y) ↦ ((x + y)/2, (x - y)/2)`.
  let T : (ℝ × ℝ) → (ℝ × ℝ) := fun p => ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
  let Tpi : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) := fun xy i => T (xy i)
  have hTpi_meas : Measurable Tpi := by fun_prop

  -- The event can be expressed in terms of `Tpi`.
  let F : Set (Fin n → ℝ × ℝ) :=
    {z | v (x_coords z + y_coords z) - v (x_coords z - y_coords z) ≥ L * s * Real.sqrt (2 * (1 - ρ))}
  have hF_meas : MeasurableSet F := by
    have hv_meas : Measurable v := hv_lip.continuous.measurable
    have hf_meas : Measurable (fun z : Fin n → ℝ × ℝ =>
        v (x_coords z + y_coords z) - v (x_coords z - y_coords z)) := by
      have hplus : Measurable (fun z : Fin n → ℝ × ℝ => x_coords z + y_coords z) := by
        fun_prop
      have hminus : Measurable (fun z : Fin n → ℝ × ℝ => x_coords z - y_coords z) := by
        fun_prop
      exact (hv_meas.comp hplus).sub (hv_meas.comp hminus)
    simpa [F] using (measurableSet_le measurable_const hf_meas)

  have h_event2_preim :
      {xy | v (Z1 xy + Z2 xy) - v (Z1 xy - Z2 xy) ≥ L * s * Real.sqrt (2 * (1 - ρ))} =
        Tpi ⁻¹' F := by
    ext xy
    have hx : x_coords (Tpi xy) = Z1 xy := by
      ext i; simp [x_coords, Z1, Tpi, T]
    have hy : y_coords (Tpi xy) = Z2 xy := by
      ext i; simp [y_coords, Z2, Tpi, T]
    simp [F, hx, hy, Set.preimage, Set.mem_ofPred_eq]

  -- The pushforward of `μn` under `Tpi`, computed coordinatewise.
  have : ∀ i : Fin n, SigmaFinite ((bivariateGaussian ρ).map T) := fun _ => by infer_instance
  have hμn_map_Tpi :
      μn.map Tpi =
        MeasureTheory.Measure.pi (fun _ : Fin n => (bivariateGaussian ρ).map T) := by
    have hT_ae : ∀ _ : Fin n, AEMeasurable T (bivariateGaussian ρ) := fun _ =>
      (by fun_prop : Measurable T).aemeasurable
    simpa [μn, Tpi] using
      (MeasureTheory.Measure.pi_map_pi (μ := fun _ : Fin n => bivariateGaussian ρ)
        (f := fun _ : Fin n => T) hT_ae)

  -- Identify each coordinate pushforward with the product of the Z₁ and Z₂ marginals.
  let μ1 : Measure ℝ :=
    ProbabilityTheory.gaussianReal 0 ⟨(1 + ρ) / 2, by linarith⟩
  let μ2 : Measure ℝ :=
    ProbabilityTheory.gaussianReal 0 ⟨(1 - ρ) / 2, by linarith⟩
  let : IsProbabilityMeasure μ1 := by
    dsimp [μ1]
    exact ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  let : IsProbabilityMeasure μ2 := by
    dsimp [μ2]
    exact ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
  let : ∀ _ : Fin n, SigmaFinite μ1 := fun _ => inferInstance
  let : ∀ _ : Fin n, SigmaFinite μ2 := fun _ => inferInstance
  have hT_coord : (bivariateGaussian ρ).map T = μ1.prod μ2 := by
    simpa [T, μ1, μ2] using (bivariateGaussian_map_z1z2 (ρ := ρ) hρ)

  let μZ : Measure (Fin n → ℝ × ℝ) := MeasureTheory.Measure.pi (fun _ : Fin n => μ1.prod μ2)
  have hμZ : μn.map Tpi = μZ := by
    simpa [μZ, hT_coord] using hμn_map_Tpi

  -- Split `μZ` into a product measure on Z₁ and Z₂ using `arrowProdEquivProdArrow`.
  let μZ1 : Measure (Fin n → ℝ) := MeasureTheory.Measure.pi (fun _ : Fin n => μ1)
  let μZ2 : Measure (Fin n → ℝ) := MeasureTheory.Measure.pi (fun _ : Fin n => μ2)
  let : IsProbabilityMeasure μZ1 := by
    dsimp [μZ1]
    infer_instance
  let : IsProbabilityMeasure μZ2 := by
    dsimp [μZ2]
    infer_instance
  let e := (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))
  have h_e : MeasurePreserving e μZ (μZ1.prod μZ2) := by
    simpa [μZ, μZ1, μZ2] using
      (MeasureTheory.measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
        (μ := fun _ : Fin n => μ1) (ν := fun _ : Fin n => μ2))
  have h_map_e : μZ.map e = μZ1.prod μZ2 := h_e.map_eq

  -- Express `F` as the preimage of a set `S` in the product space via `e`.
  let S : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
    {p | v (p.1 + p.2) - v (p.1 - p.2) ≥ L * s * Real.sqrt (2 * (1 - ρ))}
  have hS_meas : MeasurableSet S := by
    have hv_meas : Measurable v := hv_lip.continuous.measurable
    have hf_meas : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        v (p.1 + p.2) - v (p.1 - p.2)) := by
      have hplus :
          Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 + p.2) := by
        fun_prop
      have hminus :
          Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 - p.2) := by
        fun_prop
      exact (hv_meas.comp hplus).sub (hv_meas.comp hminus)
    simpa [S] using (measurableSet_le measurable_const hf_meas)
  have hF_eq : F = e ⁻¹' S := by
    ext z
    simp [F, S, e, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow,
      x_coords, y_coords]

  -- Main `ENNReal` bound on the event.
  have h_event_measure :
      μn {xy | v (x_coords xy) - v (y_coords xy) ≥ L * s * Real.sqrt (2 * (1 - ρ))} ≤ c := by
    -- Rewrite to the `Z₁`/`Z₂` event, push forward along `Tpi`, and split the resulting product.
    have h1 :
        μn {xy | v (x_coords xy) - v (y_coords xy) ≥ L * s * Real.sqrt (2 * (1 - ρ))} =
          μn (Tpi ⁻¹' F) := by
      have hset :
          {xy | v (x_coords xy) - v (y_coords xy) ≥ L * s * Real.sqrt (2 * (1 - ρ))} = Tpi ⁻¹' F := by
        calc
          {xy | v (x_coords xy) - v (y_coords xy) ≥ L * s * Real.sqrt (2 * (1 - ρ))}
              = {xy | v (Z1 xy + Z2 xy) - v (Z1 xy - Z2 xy) ≥ L * s * Real.sqrt (2 * (1 - ρ))} :=
                h_event_eq
          _ = Tpi ⁻¹' F := h_event2_preim
      exact congrArg (fun A => μn A) hset
    have h2 : μn (Tpi ⁻¹' F) = (μZ1.prod μZ2) S := by
      have h_map_apply : μn (Tpi ⁻¹' F) = (μn.map Tpi) F := by
        symm
        simpa using (MeasureTheory.Measure.map_apply hTpi_meas hF_meas)
      have h3 : (μn.map Tpi) F = μZ F := by simp [hμZ]
      have h4 : μZ F = (μZ1.prod μZ2) S := by
        have h_map_apply_e : (μZ.map e) S = μZ (e ⁻¹' S) :=
          MeasureTheory.Measure.map_apply e.measurable hS_meas
        have : μZ (e ⁻¹' S) = (μZ1.prod μZ2) S := by
          simpa [h_map_e] using h_map_apply_e.symm
        simpa [hF_eq] using this
      simpa [h_map_apply] using (h3.trans h4)
    -- Fubini: integrate the section bounds in `z1`.
    have : SFinite μZ2 := by infer_instance
    have h_prod :
        (μZ1.prod μZ2) S = ∫⁻ z1, μZ2 (Prod.mk z1 ⁻¹' S) ∂μZ1 := by
      simpa using (MeasureTheory.Measure.prod_apply (μ := μZ1) (ν := μZ2) hS_meas)
    -- Tail bound for each section, by Gaussian concentration for a rescaled standard Gaussian.
    have h_section : ∀ z1 : Fin n → ℝ, μZ2 (Prod.mk z1 ⁻¹' S) ≤ c := by
      intro z1
      -- Rescale Z₂ to a standard Gaussian.
      let a : ℝ := Real.sqrt (2 * (1 - ρ)) / 2
      have ha_nonneg : 0 ≤ a := by
        have : 0 ≤ Real.sqrt (2 * (1 - ρ)) := Real.sqrt_nonneg _
        simpa [a] using (div_nonneg this (by norm_num : (0 : ℝ) ≤ 2))
      have ha_sq : a ^ 2 = (1 - ρ) / 2 := by
        have hnonneg : 0 ≤ 2 * (1 - ρ) := by nlinarith [hρ.2.le]
        have :
            (Real.sqrt (2 * (1 - ρ)) / 2) ^ 2 =
              (Real.sqrt (2 * (1 - ρ)) ^ 2) / (2 ^ 2) := by
          simpa using (div_pow (Real.sqrt (2 * (1 - ρ))) 2 2)
        calc
          a ^ 2 = (Real.sqrt (2 * (1 - ρ)) ^ 2) / (2 ^ 2) := by simpa [a] using this
          _ = (Real.sqrt (2 * (1 - ρ)) ^ 2) / 4 := by norm_num
          _ = (2 * (1 - ρ)) / 4 := by rw [Real.sq_sqrt hnonneg]
          _ = (1 - ρ) / 2 := by ring
      let μstd : Measure (Fin n → ℝ) := gaussianMeasureCoord n
      let scale : (Fin n → ℝ) → (Fin n → ℝ) := fun z => a • z
      have hscale_meas : Measurable scale := by fun_prop
      have hμZ2_eq : μZ2 = μstd.map scale := by
        have : ∀ i : Fin n, SigmaFinite (((ProbabilityTheory.gaussianReal 0 1).map (a * ·))) := by
          intro _; infer_instance
        have h_map :
            (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)).map
                (fun x : Fin n → ℝ => fun i => a * x i) =
              MeasureTheory.Measure.pi
                (fun _ : Fin n => (ProbabilityTheory.gaussianReal 0 1).map (a * ·)) := by
          have h_ae : ∀ _ : Fin n, AEMeasurable (a * ·) (ProbabilityTheory.gaussianReal 0 1) := by
            intro _; exact (measurable_const_mul a).aemeasurable
          simpa using
            (MeasureTheory.Measure.pi_map_pi (μ := fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
              (f := fun _ : Fin n => (a * ·)) h_ae)
        have h_oneD :
            (ProbabilityTheory.gaussianReal 0 1).map (a * ·) = μ2 := by
          have hmap :
              (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)).map (a * ·) =
                ProbabilityTheory.gaussianReal (a * 0)
                  (NNReal.mk (a ^ 2) (sq_nonneg a) * (1 : NNReal)) := by
            exact ProbabilityTheory.gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : NNReal)) a
          have hvar :
              NNReal.mk (a ^ 2) (sq_nonneg a) * (1 : NNReal) =
                (⟨(1 - ρ) / 2, by linarith⟩ : NNReal) := by
            ext
            simp only [NNReal.coe_mk, mul_one]
            exact ha_sq
          simp [μ2, hmap, hvar]
        have : (μstd.map scale) = μZ2 := by
          have hμstd : μstd = MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) := by
            rfl
          have hscale : scale = fun x : Fin n → ℝ => fun i => a * x i := by
            funext x; ext i; simp [scale]
          simp [hμstd, hscale, h_map, h_oneD, μZ2]
        simp [this]

      -- Apply Gaussian concentration to the scaled shift-difference function.
      let L' : ℝ := L * Real.sqrt (2 * (1 - ρ))
      have hL' : 0 < L' := by
        have hpos : 0 < Real.sqrt (2 * (1 - ρ)) := by
          have : 0 < 2 * (1 - ρ) := by nlinarith [hρ.2]
          exact Real.sqrt_pos.2 this
        nlinarith
      let g : (Fin n → ℝ) → ℝ := fun z => v (z1 + a • z) - v (z1 - a • z)
      have hg_meas : Measurable g := by
        have hv_meas : Measurable v := hv_lip.continuous.measurable
        have hplus : Measurable (fun z : Fin n → ℝ => z1 + a • z) := by
          fun_prop
        have hminus : Measurable (fun z : Fin n → ℝ => z1 - a • z) := by
          fun_prop
        exact (hv_meas.comp hplus).sub (hv_meas.comp hminus)
      have hg_odd : ∀ z, g (-z) = -g z := by
        intro z
        simpa [g, smul_neg] using (shift_diff_odd (v := v) (z1 := z1) (z2 := a • z))
      have h_median :
          (1 / 2 : ENNReal) ≤
            (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))
              {x | g x ≤ 0} := by
        have hmed := (gaussian_pi_median_zero (n := n) g hg_meas (by
          intro x; simpa using (hg_odd x))).2
        simpa [gaussianMeasureCoord, μstd] using hmed
      have hg_lip : LipschitzWith ⟨L', hL'.le⟩ g := by
        refine LipschitzWith.of_dist_le_mul ?_
        intro z z'
        have h_base :=
          (lipschitz_shift_diff (n := n) (v := v) (L := L) hL hv_lip z1).dist_le_mul (a • z) (a • z')
        have hdist : dist (a • z) (a • z') = ‖a‖ * dist z z' := by
          simpa using (dist_smul₀ a z z')
        have hnorm : ‖a‖ = a := by simp [Real.norm_of_nonneg ha_nonneg]
        have hcoeff : (2 * L) * a = L' := by
          -- `(2L) · (√(2(1 - ρ))/2) = L √(2(1 - ρ))`
          simp [L', a, mul_assoc, mul_comm, div_eq_mul_inv]
        calc
          dist (g z) (g z') ≤ (2 * L) * dist (a • z) (a • z') := by
            convert h_base using 1
            congr 1
          _ = (2 * L) * (‖a‖ * dist z z') := by simp [hdist]
          _ = ((2 * L) * a) * dist z z' := by simp [hnorm, mul_assoc, mul_comm]
          _ = L' * dist z z' := by simp [hcoeff]

      have h_tail_std :
          μstd {x | g x ≥ L' * s} ≤ c := by
        have h_tail :=
          gaussian_concentration_lipschitz_median_zero (n := n) g L' hL' hg_meas hg_lip h_median s hs
        simpa [c, μstd, gaussianMeasureCoord] using h_tail

      -- Transfer the tail bound from `μstd` to `μZ2` using the scaling map.
      have h_section_set :
          Prod.mk z1 ⁻¹' S = {z2 | v (z1 + z2) - v (z1 - z2) ≥ L * s * Real.sqrt (2 * (1 - ρ))} := by
        ext z2; simp [S]
      have h_section_meas : MeasurableSet (Prod.mk z1 ⁻¹' S) :=
        hS_meas.preimage (measurable_prodMk_left : Measurable (Prod.mk z1))
      have h_map_apply :
          μZ2 (Prod.mk z1 ⁻¹' S) = μstd (scale ⁻¹' (Prod.mk z1 ⁻¹' S)) := by
        have hmap :
            (μstd.map scale) (Prod.mk z1 ⁻¹' S) = μstd (scale ⁻¹' (Prod.mk z1 ⁻¹' S)) := by
          simpa using
            (MeasureTheory.Measure.map_apply (μ := μstd) (f := scale) hscale_meas h_section_meas)
        simpa [hμZ2_eq] using hmap
      have h_preim :
          scale ⁻¹' (Prod.mk z1 ⁻¹' S) = {x | g x ≥ L' * s} := by
        ext x
        simp [scale, S, g, L', a, mul_assoc, mul_left_comm, mul_comm, sub_eq_add_neg]
      calc
        μZ2 (Prod.mk z1 ⁻¹' S)
            = μstd (scale ⁻¹' (Prod.mk z1 ⁻¹' S)) := h_map_apply
        _ = μstd {x | g x ≥ L' * s} := by simp [h_preim]
        _ ≤ c := h_tail_std

    have hS_le : (μZ1.prod μZ2) S ≤ c := by
      calc
        (μZ1.prod μZ2) S
            = ∫⁻ z1, μZ2 (Prod.mk z1 ⁻¹' S) ∂μZ1 := h_prod
        _ ≤ ∫⁻ _ : Fin n → ℝ, c ∂μZ1 := by
              refine lintegral_mono ?_
              intro z1
              exact h_section z1
        _ = c := by simp [MeasureTheory.lintegral_const]
    have hEq :
        μn {xy | v (x_coords xy) - v (y_coords xy) ≥ L * s * Real.sqrt (2 * (1 - ρ))} =
          (μZ1.prod μZ2) S := by
      calc
        μn {xy | v (x_coords xy) - v (y_coords xy) ≥ L * s * Real.sqrt (2 * (1 - ρ))}
            = μn (Tpi ⁻¹' F) := h1
        _ = (μZ1.prod μZ2) S := h2
    calc
      μn {xy | v (x_coords xy) - v (y_coords xy) ≥ L * s * Real.sqrt (2 * (1 - ρ))}
          = (μZ1.prod μZ2) S := hEq
      _ ≤ c := hS_le

  have hb : 0 ≤ 1 - stdNormalCDF s := by
    exact sub_nonneg.2 (stdNormalCDF_le_one s)
  have h_toReal :
      (μn {xy | v (x_coords xy) - v (y_coords xy) ≥ L * s * Real.sqrt (2 * (1 - ρ))}).toReal ≤
        1 - stdNormalCDF s :=
    ENNReal.toReal_le_of_le_ofReal hb (by simpa [c] using h_event_measure)
  simpa [gaussianProbability2, μn, x_coords, y_coords] using h_toReal

/-- `exp(c·z²)` is integrable under `N(0,1)` when `c < 1/2`. -/
lemma integrable_exp_quadratic_gaussian (c : ℝ) (hc : c < 1 / 2) :
    Integrable (fun z => Real.exp (c * z ^ 2)) (ProbabilityTheory.gaussianReal 0 1) := by
  set b := (1 / 2 : ℝ) - c with hb_def
  have hb_pos : 0 < b := by simp only [b]; linarith
  have hpdf_lt : ∀ᵐ x ∂(volume : Measure ℝ), ProbabilityTheory.gaussianPDF 0 1 x < ⊤ :=
    ae_of_all _ (fun _ => ProbabilityTheory.gaussianPDF_lt_top)
  have hμ_eq : ProbabilityTheory.gaussianReal 0 1 =
      volume.withDensity (ProbabilityTheory.gaussianPDF 0 1) := by
    exact ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero
  rw [hμ_eq]
  have hiff :=
    (MeasureTheory.integrable_withDensity_iff (μ := (volume : Measure ℝ))
      (f := ProbabilityTheory.gaussianPDF 0 1)
      (ProbabilityTheory.measurable_gaussianPDF 0 1) hpdf_lt
      (g := fun z : ℝ => Real.exp (c * z ^ 2)))
  refine (hiff.2 ?_)
  -- `exp(c z²) · φ(z) = (√(2π))⁻¹ · exp(-b z²)`
  have heq : ∀ z : ℝ, Real.exp (c * z ^ 2) * (ProbabilityTheory.gaussianPDF 0 1 z).toReal
      = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-b * z ^ 2) := by
    intro z
    simp only [ProbabilityTheory.toReal_gaussianPDF, ProbabilityTheory.gaussianPDFReal,
      one_div, mul_one, sub_zero, NNReal.coe_one, b]
    rw [mul_comm, mul_assoc, ← Real.exp_add]
    congr 1
    ring_nf
  apply Integrable.congr ((integrable_exp_neg_mul_sq hb_pos).const_mul _)
  filter_upwards with z
  rw [heq z]

/-- A measurable, a.e. nonnegative `f` with `∫⁻ ofReal (f x) < ⊤` is integrable. -/
lemma integrable_of_lintegral_ofReal_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf_meas : Measurable f) (hf_nn : 0 ≤ᵐ[μ] f)
    (hlt : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) < ⊤) : Integrable f μ := by
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [MeasureTheory.hasFiniteIntegral_iff_ofReal hf_nn]
  exact hlt


/-- For `L, t > 0`, the standard Gaussian measure of `{z | t ≤ 2 L² z²}` is
`2 (1 - Φ(√(t / (2 L²))))`. -/
lemma gaussian_quadratic_tail_measure (L : ℝ) (hL : 0 < L) (t : ℝ) (ht : 0 < t) :
    (ProbabilityTheory.gaussianReal 0 1) {z : ℝ | t ≤ 2 * L ^ 2 * z ^ 2} =
      2 * ENNReal.ofReal
        (1 - stdNormalCDF (Real.sqrt (t / (2 * L ^ 2)))) := by
  let μStd : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  have : IsProbabilityMeasure μStd := by infer_instance
  have : NullSingletonClass μStd :=
    ProbabilityTheory.nullSingletonClass_gaussianReal (one_ne_zero : (1 : NNReal) ≠ 0)
  let V : ℝ → ℝ := fun z => 2 * L ^ 2 * z ^ 2
  have hL2 : 0 < 2 * L ^ 2 := by nlinarith [hL]
  let s : ℝ := Real.sqrt (t / (2 * L ^ 2))
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_pos : 0 < s := by
    have : 0 < t / (2 * L ^ 2) := div_pos ht hL2
    simpa [s] using Real.sqrt_pos.2 this
  have hμStd_tail :
      μStd {z | t ≤ V z} = 2 * ENNReal.ofReal (1 - stdNormalCDF s) := by
    have hset : {z | t ≤ V z} = (Set.Ici s) ∪ (Set.Iic (-s)) := by
      ext z
      have hL2' : 0 < L ^ 2 := by nlinarith [hL]
      constructor
      · intro hz
        have hz' : t ≤ 2 * L ^ 2 * z ^ 2 := hz
        have : s ≤ |z| := by
          -- `t ≤ 2L² z²`, so `t/(2L²) ≤ z²` and `√(t/(2L²)) ≤ |z|`
          have hz2 : t / (2 * L ^ 2) ≤ z ^ 2 := by
            have hpos : 0 < (2 * L ^ 2 : ℝ) := by nlinarith [hL]
            rw [div_le_iff₀ hpos]
            linarith [hz']
          have hz2' : t / (2 * L ^ 2) ≤ |z| ^ 2 := by simpa [abs_pow] using hz2
          have : Real.sqrt (t / (2 * L ^ 2)) ≤ Real.sqrt (|z| ^ 2) :=
            Real.sqrt_le_sqrt hz2'
          simpa [s, Real.sqrt_sq_eq_abs] using this
        by_cases hz0 : 0 ≤ z
        · left
          have : s ≤ z := by simpa [abs_of_nonneg hz0] using this
          simpa [Set.mem_Ici] using this
        · right
          have hz0' : z ≤ 0 := le_of_not_ge hz0
          have hz_abs : |z| = -z := abs_of_nonpos hz0'
          have hsz : s ≤ -z := by rw [← hz_abs]; exact this
          have : z ≤ -s := by linarith
          simpa [Set.mem_Iic] using this
      · intro hz
        rcases hz with hz | hz
        · -- case `z ≥ s`
          have hz' : s ≤ z := hz
          have hz_nonneg : 0 ≤ z := le_trans hs_nonneg hz'
          have hs_sq : s ^ 2 = t / (2 * L ^ 2) := by
            show (√(t / (2 * L ^ 2))) ^ 2 = t / (2 * L ^ 2)
            rw [sq, Real.mul_self_sqrt (div_nonneg ht.le hL2.le)]
          have hsq : s ^ 2 ≤ z ^ 2 := sq_le_sq.2 (by
            rw [abs_of_nonneg hs_nonneg, abs_of_nonneg hz_nonneg]; exact hz')
          have hdiv : t / (2 * L ^ 2) ≤ z ^ 2 := by linarith
          have hV : t ≤ 2 * L ^ 2 * z ^ 2 := by
            have hpos : 0 < (2 * L ^ 2 : ℝ) := by nlinarith [hL]
            calc t = (t / (2 * L ^ 2)) * (2 * L ^ 2) := by field_simp
                 _ ≤ z ^ 2 * (2 * L ^ 2) := by nlinarith
                 _ = 2 * L ^ 2 * z ^ 2 := by ring
          simpa [V] using hV
        · -- case `z ≤ -s`
          have hz' : z ≤ -s := hz
          have hz0 : z ≤ 0 := le_trans hz' (by linarith [hs_nonneg])
          have habs_le : s ≤ |z| := by
            have hnz : -z ≥ s := by linarith
            rw [abs_of_nonpos hz0]; exact hnz
          have hs_sq : s ^ 2 = t / (2 * L ^ 2) := by
            show (√(t / (2 * L ^ 2))) ^ 2 = t / (2 * L ^ 2)
            rw [sq, Real.mul_self_sqrt (div_nonneg ht.le hL2.le)]
          have hsq : s ^ 2 ≤ z ^ 2 := sq_le_sq.2 (by
            rw [abs_of_nonneg hs_nonneg]; exact habs_le)
          have hdiv : t / (2 * L ^ 2) ≤ z ^ 2 := by linarith
          have hV : t ≤ 2 * L ^ 2 * z ^ 2 := by
            have hpos : 0 < (2 * L ^ 2 : ℝ) := by nlinarith [hL]
            calc t = (t / (2 * L ^ 2)) * (2 * L ^ 2) := by field_simp
                 _ ≤ z ^ 2 * (2 * L ^ 2) := by nlinarith
                 _ = 2 * L ^ 2 * z ^ 2 := by ring
          simpa [V] using hV
    have hs_meas : MeasurableSet (Set.Ici s ∪ Set.Iic (-s)) := (measurableSet_Ici.union measurableSet_Iic)
    have hdisj : Disjoint (Set.Ici s) (Set.Iic (-s)) := by
      refine Set.disjoint_left.2 ?_
      intro z hzI hzL
      have : s ≤ -s := le_trans hzI hzL
      linarith [hs_pos]
    have hμIci :
        μStd (Set.Ici s) = ENNReal.ofReal (1 - stdNormalCDF s) := by
      -- `μ(Ici s) = 1 - μ(Iic s)`, since the Gaussian has no atoms
      have hprob : μStd (Set.Ici s) = 1 - μStd (Set.Iic s) := by
        have hIci_eq_Ioi : μStd (Set.Ici s) = μStd (Set.Ioi s) :=
          (MeasureTheory.measure_congr Ioi_ae_eq_Ici.symm)
        have hcompl : Set.Ioi s = (Set.Iic s)ᶜ := Eq.symm Set.compl_Iic
        have hIoi : μStd (Set.Ioi s) = 1 - μStd (Set.Iic s) := by
          simpa [Set.compl_Iic] using (MeasureTheory.measure_compl (μ := μStd) (measurableSet_Iic (a := s)))
        simpa [hIci_eq_Ioi] using hIoi
      have hIic : μStd (Set.Iic s) = ENNReal.ofReal (stdNormalCDF s) := by
        simp [stdNormalCDF, ProbabilityTheory.cdf_eq_real, MeasureTheory.Measure.real, μStd]
      -- symmetry: `μStd (Ici s) = μStd (Iic (-s))`, then `stdNormalCDF_neg`
      have h0 : 0 ≤ stdNormalCDF s := stdNormalCDF_nonneg s
      have h1 : stdNormalCDF s ≤ 1 := stdNormalCDF_le_one s
      have hsymm : μStd (Set.Ici s) = μStd (Set.Iic (-s)) := by
        have h_neg_map : μStd.map Neg.neg = μStd := by
          simp [μStd, ProbabilityTheory.gaussianReal_map_neg]
        have h_pre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iic (-s) = Set.Ici s := by
          ext z; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici, neg_le_neg_iff]
        have hmap_apply : μStd.map Neg.neg (Set.Iic (-s)) = μStd ((Neg.neg) ⁻¹' Set.Iic (-s)) :=
          MeasureTheory.Measure.map_apply measurable_neg measurableSet_Iic
        rw [← h_pre, ← hmap_apply, h_neg_map]
      have hIic_neg : μStd (Set.Iic (-s)) = ENNReal.ofReal (stdNormalCDF (-s)) := by
        simp [stdNormalCDF, ProbabilityTheory.cdf_eq_real, MeasureTheory.Measure.real, μStd]
      calc μStd (Set.Ici s)
          = μStd (Set.Iic (-s)) := hsymm
        _ = ENNReal.ofReal (stdNormalCDF (-s)) := hIic_neg
        _ = ENNReal.ofReal (1 - stdNormalCDF s) := by rw [stdNormalCDF_neg]
    -- The standard normal measure of `{z | t ≤ V z}`.
    have hμabs_toReal :
        (μStd ({z | t ≤ V z} : Set ℝ)).toReal = 2 * (1 - stdNormalCDF s) := by
      have hset' : ({z | t ≤ V z} : Set ℝ) = (Set.Ici s) ∪ (Set.Iic (-s)) := hset
      have hmeas1 : MeasurableSet (Set.Ici s) := measurableSet_Ici
      have hmeas2 : MeasurableSet (Set.Iic (-s)) := measurableSet_Iic
      have hdisj' : Disjoint (Set.Ici s) (Set.Iic (-s)) := hdisj
      have hunion :
          μStd ((Set.Ici s) ∪ (Set.Iic (-s))) = μStd (Set.Ici s) + μStd (Set.Iic (-s)) :=
        MeasureTheory.measure_union hdisj' hmeas2
      have hIic_toReal : (μStd (Set.Iic (-s))).toReal = stdNormalCDF (-s) := by
        simp [stdNormalCDF, ProbabilityTheory.cdf_eq_real, MeasureTheory.Measure.real, μStd]
      have hIci_toReal : (μStd (Set.Ici s)).toReal = 1 - stdNormalCDF s := by
        have hsymm : μStd (Set.Ici s) = μStd (Set.Iic (-s)) := by
          have h_neg_map : μStd.map Neg.neg = μStd := by
            simp [μStd, ProbabilityTheory.gaussianReal_map_neg]
          have h_pre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Iic (-s) = Set.Ici s := by
            ext z; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici, neg_le_neg_iff]
          have hmap_apply : μStd.map Neg.neg (Set.Iic (-s)) = μStd ((Neg.neg) ⁻¹' Set.Iic (-s)) :=
            MeasureTheory.Measure.map_apply measurable_neg measurableSet_Iic
          rw [← h_pre, ← hmap_apply, h_neg_map]
        rw [hsymm, hIic_toReal, stdNormalCDF_neg]
      calc (μStd ({z | t ≤ V z} : Set ℝ)).toReal
          = (μStd ((Set.Ici s) ∪ (Set.Iic (-s)))).toReal := by rw [hset']
        _ = (μStd (Set.Ici s) + μStd (Set.Iic (-s))).toReal := by rw [hunion]
        _ = (μStd (Set.Ici s)).toReal + (μStd (Set.Iic (-s))).toReal := by
              rw [ENNReal.toReal_add (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_ne_top _ _)]
        _ = (1 - stdNormalCDF s) + stdNormalCDF (-s) := by rw [hIci_toReal, hIic_toReal]
        _ = 2 * (1 - stdNormalCDF s) := by rw [stdNormalCDF_neg]; ring
    have hne : μStd {z | t ≤ V z} ≠ ⊤ := MeasureTheory.measure_ne_top _ _
    have h0' : 0 ≤ 1 - stdNormalCDF s := sub_nonneg.2 (stdNormalCDF_le_one s)
    have hb : 0 ≤ 2 * (1 - stdNormalCDF s) := by nlinarith
    have hμStd_eq : μStd {z | t ≤ V z} = ENNReal.ofReal (2 * (1 - stdNormalCDF s)) := by
      rw [← ENNReal.toReal_eq_toReal_iff' hne ENNReal.ofReal_ne_top]
      rw [hμabs_toReal, ENNReal.toReal_ofReal hb]
    have h2mul : ENNReal.ofReal (2 * (1 - stdNormalCDF s)) = 2 * ENNReal.ofReal (1 - stdNormalCDF s) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    rw [hμStd_eq, h2mul]
  simpa [μStd, V, s] using hμStd_tail

/-- For `4βL² < 1`, `E[exp(β · 2L² Z²)] = 1/√(1 - 4βL²)` for `Z ~ N(0,1)`. -/
lemma gaussian_exp_quadratic_moment {L β : ℝ} (hβ : 4 * β * L ^ 2 < 1) :
    (∫ z, Real.exp (β * (2 * L ^ 2 * z ^ 2))
      ∂(ProbabilityTheory.gaussianReal 0 1)) =
      1 / Real.sqrt (1 - 4 * β * L ^ 2) := by
  let μStd : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let V : ℝ → ℝ := fun z => 2 * L ^ 2 * z ^ 2
  have hβ_lt : 2 * β * L ^ 2 < (1 / 2 : ℝ) := by
    nlinarith [hβ]
  have h_std_moment :
      (∫ z, Real.exp (β * V z) ∂μStd) = 1 / Real.sqrt (1 - 4 * β * L ^ 2) := by
    -- Reduce to a Gaussian integral.
    have hv : (1 : NNReal) ≠ 0 := one_ne_zero
    have hμStd : μStd = volume.withDensity (ProbabilityTheory.gaussianPDF 0 1) := by
      simp [μStd, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hv]
    have hpdf_lt_top : ∀ᵐ x ∂(volume : Measure ℝ), ProbabilityTheory.gaussianPDF 0 1 x < ⊤ := by
      exact ae_of_all _ (fun _ => ProbabilityTheory.gaussianPDF_lt_top)
    have h1 :
        ∫ z, Real.exp (β * V z) ∂μStd =
          ∫ z, (ProbabilityTheory.gaussianPDF 0 1 z).toReal * Real.exp (β * V z) ∂(volume : Measure ℝ) := by
      have := integral_withDensity_eq_integral_toReal_smul
        (ProbabilityTheory.measurable_gaussianPDF 0 1) hpdf_lt_top
        (fun z : ℝ => Real.exp (β * V z))
      simpa [hμStd, smul_eq_mul] using this
    set b := (1 / 2 : ℝ) - 2 * β * L ^ 2 with hb_def
    have hb_pos : 0 < b := by linarith [hβ_lt]
    have h2 :
        ∫ z, (ProbabilityTheory.gaussianPDF 0 1 z).toReal * Real.exp (β * V z) ∂(volume : Measure ℝ)
          = (Real.sqrt (2 * Real.pi))⁻¹ *
              ∫ z : ℝ, Real.exp (-b * z ^ 2) ∂(volume : Measure ℝ) := by
      have heq : ∀ z : ℝ,
          (ProbabilityTheory.gaussianPDF 0 1 z).toReal * Real.exp (β * V z) =
            (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-b * z ^ 2) := by
        intro z
        simp only [ProbabilityTheory.toReal_gaussianPDF, ProbabilityTheory.gaussianPDFReal,
          one_div, mul_one, sub_zero, NNReal.coe_one, V, b]
        rw [mul_assoc, ← Real.exp_add]
        congr 1
        ring_nf
      have hconst :
          (∫ z : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-b * z ^ 2) ∂(volume : Measure ℝ)) =
            (Real.sqrt (2 * Real.pi))⁻¹ * ∫ z : ℝ, Real.exp (-b * z ^ 2) ∂(volume : Measure ℝ) := by
        exact
          (MeasureTheory.integral_const_mul (μ := (volume : Measure ℝ)) ((Real.sqrt (2 * Real.pi))⁻¹)
            (fun z : ℝ => Real.exp (-b * z ^ 2)))
      calc
        ∫ z, (ProbabilityTheory.gaussianPDF 0 1 z).toReal * Real.exp (β * V z) ∂(volume : Measure ℝ)
            = ∫ z : ℝ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-b * z ^ 2) ∂(volume : Measure ℝ) := by
              refine MeasureTheory.integral_congr_ae ?_
              exact ae_of_all _ (fun z => by simpa using (heq z))
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * ∫ z : ℝ, Real.exp (-b * z ^ 2) ∂(volume : Measure ℝ) := hconst
    have hgauss : (∫ z : ℝ, Real.exp (-b * z ^ 2) ∂(volume : Measure ℝ)) = Real.sqrt (Real.pi / b) :=
      integral_gaussian b
    have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := by
      have : 0 < Real.sqrt (2 * Real.pi) := by
        have : 0 < 2 * Real.pi := by nlinarith [Real.pi_pos]
        exact Real.sqrt_pos.2 this
      exact ne_of_gt this
    have hfinal : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / b)
        = 1 / Real.sqrt (1 - 4 * β * L ^ 2) := by
      have hdenpos : 0 < (1 - 4 * β * L ^ 2) := by nlinarith [hβ]
      have h2b : 2 * b = 1 - 4 * β * L ^ 2 := by simp only [b]; ring
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have hsqrt_pi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr hpi_pos
      have hsqrt_b_ne : Real.sqrt b ≠ 0 := Real.sqrt_ne_zero'.mpr hb_pos
      have hsqrt_2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ) < 2)
      have hsqrt_den_ne : Real.sqrt (1 - 4 * β * L ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hdenpos
      rw [Real.sqrt_div Real.pi_nonneg b, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2) Real.pi]
      field_simp [hsqrt_pi_ne, hsqrt_b_ne, hsqrt_2_ne, hsqrt_den_ne]
      rw [← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2) b, h2b]
    calc
      ∫ z, Real.exp (β * V z) ∂μStd
          = (Real.sqrt (2 * Real.pi))⁻¹ *
              ∫ z : ℝ, Real.exp (-b * z ^ 2) ∂(volume : Measure ℝ) := by
              simpa [h1] using h2
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / b) := by rw [hgauss]
      _ = 1 / Real.sqrt (1 - 4 * β * L ^ 2) := hfinal

  simpa [μStd, V] using h_std_moment

set_option maxHeartbeats 400000 in
/-- The second part of Lemma 6.3 of Mossel–Neeman: if `v` is `L`-Lipschitz (`L > 0`),
`0 < ρ < 1` and `0 ≤ β` with `4βL² < 1`, then
`E_ρ[exp(β(v(X)-v(Y))²/(1-ρ))] ≤ 1/√(1-4βL²)`.

By `lipschitz_tail_bound` and the symmetry of `(X, Y)`, `(v(X)-v(Y))²/(1-ρ)` is stochastically
dominated by `2L²Z²` with `Z ~ N(0,1)`; the layer-cake formula then compares the exponential
moments, and `gaussian_exp_quadratic_moment` evaluates the Gaussian one. -/
theorem lipschitz_exp_moment_bound {n : ℕ} (v : (Fin n → ℝ) → ℝ) (L : ℝ)
    (hL : 0 < L)
    (hv_lip : LipschitzWith ⟨L, hL.le⟩ v)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ : 4 * β * L^2 < 1) :
    gaussianExpectation ρ (fun x y => Real.exp (β * (v x - v y)^2 / (1 - ρ))) ≤
      1 / Real.sqrt (1 - 4 * β * L^2) := by
  classical
  -- Underlying correlated Gaussian measure on `(Fin n → ℝ × ℝ)`.
  let μn : Measure (Fin n → ℝ × ℝ) := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
  have : IsProbabilityMeasure μn := by
    simpa [μn] using
      (MeasureTheory.Measure.pi.instIsProbabilityMeasure (fun _ : Fin n => bivariateGaussian ρ))
  have hρ' : 0 < 1 - ρ := by linarith [hρ.2]

  let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
  let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
  -- Difference random variable and its square-normalized version.
  let W : (Fin n → ℝ × ℝ) → ℝ := fun xy => v (x_coords xy) - v (y_coords xy)
  let U : (Fin n → ℝ × ℝ) → ℝ := fun xy => (W xy) ^ 2 / (1 - ρ)
  have hU_nonneg : ∀ xy, 0 ≤ U xy := by
    intro xy
    have : 0 ≤ (W xy) ^ 2 := sq_nonneg _
    exact div_nonneg this (by linarith [hρ.2])

  have hv_meas : Measurable v := hv_lip.continuous.measurable
  have hW_meas : Measurable W := by
    have hx : Measurable x_coords := by fun_prop
    have hy : Measurable y_coords := by fun_prop
    exact (hv_meas.comp hx).sub (hv_meas.comp hy)
  have hU_meas : Measurable U := by
    change Measurable (fun xy => W xy ^ 2 / (1 - ρ))
    exact (hW_meas.pow_const 2).div_const _

  -- Symmetry under swapping x/y in the correlated measure.
  have hρ_sq : ρ ^ 2 ≤ 1 := by
    have : |ρ| < 1 := by
      have : 0 ≤ ρ := hρ.1.le
      simpa [abs_of_nonneg this] using hρ.2
    exact le_of_lt ((sq_lt_one_iff_abs_lt_one ρ).2 this)

  have hμn_map_swap : μn.map coordSwap = μn := by
    -- `coordSwap` is coordinatewise `Prod.swap`, and `bivariateGaussian` is swap-invariant.
    have h_coord : (bivariateGaussian ρ).map Prod.swap = bivariateGaussian ρ :=
      Gaussian.Borell.bivariateGaussian_map_swap ρ hρ_sq
    have : ∀ i : Fin n, SigmaFinite ((bivariateGaussian ρ).map Prod.swap) := fun _ => by infer_instance
    have hpi :
        μn.map coordSwap =
          MeasureTheory.Measure.pi (fun _ : Fin n => (bivariateGaussian ρ).map Prod.swap) := by
      have h_ae : ∀ _ : Fin n, AEMeasurable Prod.swap (bivariateGaussian ρ) := fun _ =>
        (measurable_swap : Measurable (Prod.swap : ℝ × ℝ → ℝ × ℝ)).aemeasurable
      change Measure.map (fun x : Fin n → ℝ × ℝ => fun i => Prod.swap (x i)) μn =
        MeasureTheory.Measure.pi (fun _ : Fin n => (bivariateGaussian ρ).map Prod.swap)
      simpa [μn] using
        (MeasureTheory.Measure.pi_map_pi (μ := fun _ : Fin n => bivariateGaussian ρ)
          (f := fun _ : Fin n => (Prod.swap : ℝ × ℝ → ℝ × ℝ)) h_ae)
    simpa [h_coord, μn] using hpi

  have hW_swap : ∀ xy, W (coordSwap xy) = - W xy := by
    intro xy
    -- swapping coordinates swaps `x` and `y`, hence negates the difference
    simp [W, x_coords, y_coords, coordSwap, sub_eq_add_neg, add_comm]

  have h_measure_W_le_neg_eq {a : ℝ} :
      μn {xy | W xy ≤ -a} = μn {xy | W xy ≥ a} := by
    have hA_meas : MeasurableSet {xy | W xy ≥ a} :=
      measurableSet_le measurable_const hW_meas
    have hpre :
        coordSwap ⁻¹' {xy | W xy ≥ a} = {xy | W xy ≤ -a} := by
      ext xy
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hW_swap xy, ge_iff_le, le_neg]
    have hmap_apply :
        (μn.map coordSwap) {xy | W xy ≥ a} = μn (coordSwap ⁻¹' {xy | W xy ≥ a}) :=
      MeasureTheory.Measure.map_apply measurable_coordSwap hA_meas
    calc
      μn {xy | W xy ≤ -a}
          = μn (coordSwap ⁻¹' {xy | W xy ≥ a}) := by simp [hpre]
      _ = (μn.map coordSwap) {xy | W xy ≥ a} := by simp [hmap_apply]
      _ = μn {xy | W xy ≥ a} := by simp [hμn_map_swap]

  -- Tail comparison: `U` is stochastically dominated by `V(z) = 2L² z²` under `N(0, 1)`.
  let μStd : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  have : IsProbabilityMeasure μStd := by infer_instance
  have : NullSingletonClass μStd :=
    ProbabilityTheory.nullSingletonClass_gaussianReal (one_ne_zero : (1 : NNReal) ≠ 0)
  let V : ℝ → ℝ := fun z => 2 * L ^ 2 * z ^ 2
  have hV_nonneg : ∀ z, 0 ≤ V z := by
    intro z
    have : 0 ≤ 2 * L ^ 2 := by nlinarith [sq_nonneg L]
    exact mul_nonneg this (sq_nonneg z)

  have h_tail_le : ∀ t : ℝ, 0 < t → μn {xy | t ≤ U xy} ≤ μStd {z | t ≤ V z} := by
    intro t ht
    have hL2 : 0 < 2 * L ^ 2 := by nlinarith [hL]
    let s : ℝ := Real.sqrt (t / (2 * L ^ 2))
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hs_pos : 0 < s := by
      have : 0 < t / (2 * L ^ 2) := by
        exact div_pos ht hL2
      simpa [s] using Real.sqrt_pos.2 this
    let a : ℝ := L * s * Real.sqrt (2 * (1 - ρ))
    have ha_pos : 0 < a := by
      have hsqrt_pos : 0 < Real.sqrt (2 * (1 - ρ)) := by
        have : 0 < 2 * (1 - ρ) := by nlinarith [hρ.2]
        exact Real.sqrt_pos.2 this
      have : 0 < L * s := mul_pos hL hs_pos
      exact mul_pos this hsqrt_pos
    have hU_set :
        {xy | t ≤ U xy} ⊆ {xy | W xy ≥ a} ∪ {xy | W xy ≤ -a} := by
      intro xy hxy
      have hWsq : t ≤ (W xy) ^ 2 / (1 - ρ) := hxy
      have hden : 0 < 1 - ρ := hρ'
      have hWsq' : t * (1 - ρ) ≤ (W xy) ^ 2 := by
        have := (le_div_iff₀ hden).1 hWsq
        linarith
      -- `t (1 - ρ) = a²`
      have ha_sq : a ^ 2 = t * (1 - ρ) := by
        have hs_sq : s ^ 2 = t / (2 * L ^ 2) := by
          simp only [s, pow_two]
          have h_nonneg : 0 ≤ t / (2 * L ^ 2) := div_nonneg ht.le hL2.le
          convert Real.mul_self_sqrt h_nonneg using 2 <;> ring_nf
        have hsqrt_sq : (Real.sqrt (2 * (1 - ρ))) ^ 2 = 2 * (1 - ρ) := by
          have : 0 ≤ 2 * (1 - ρ) := by nlinarith [hρ.2.le]
          simpa [pow_two] using Real.sq_sqrt this
        calc
          a ^ 2 = (L * s * Real.sqrt (2 * (1 - ρ))) ^ 2 := rfl
          _ = L ^ 2 * s ^ 2 * (Real.sqrt (2 * (1 - ρ))) ^ 2 := by ring
          _ = L ^ 2 * (t / (2 * L ^ 2)) * (2 * (1 - ρ)) := by rw [hs_sq, hsqrt_sq]
          _ = t * (1 - ρ) := by field_simp [hL.ne']
      have habs : a ≤ |W xy| := by
        have hsq_le : a ^ 2 ≤ (W xy) ^ 2 := by simpa [ha_sq] using hWsq'
        have hnonneg : 0 ≤ a := ha_pos.le
        have ha_eq : a = |a| := (abs_of_nonneg hnonneg).symm
        rw [ha_eq]
        apply nonneg_le_nonneg_of_sq_le_sq (abs_nonneg _)
        simp only [← pow_two, sq_abs]
        exact hsq_le
      have : W xy ≥ a ∨ W xy ≤ -a := by
        by_cases hW : 0 ≤ W xy
        · left
          have : a ≤ W xy := by
            simpa [abs_of_nonneg hW] using habs
          exact this
        · right
          have hWneg : W xy ≤ 0 := le_of_not_ge hW
          have : a ≤ -W xy := by
            simpa [abs_of_nonpos hWneg] using habs
          linarith
      exact this.elim (fun h => Or.inl h) (fun h => Or.inr h)
    have h_union_bound :
        μn {xy | t ≤ U xy} ≤ μn {xy | W xy ≥ a} + μn {xy | W xy ≤ -a} := by
      refine (le_trans (MeasureTheory.measure_mono hU_set) ?_)
      exact MeasureTheory.measure_union_le _ _
    have hpos_toReal :
        (μn {xy | W xy ≥ a}).toReal ≤ 1 - stdNormalCDF s := by
      simpa [gaussianProbability2, μn, x_coords, y_coords, W, a] using
        (lipschitz_tail_bound (n := n) (v := v) (L := L) hL hv_lip ρ hρ s hs_pos)
    have hpos_enn :
        μn {xy | W xy ≥ a} ≤ ENNReal.ofReal (1 - stdNormalCDF s) := by
      have hne : μn {xy | W xy ≥ a} ≠ ⊤ := by
        exact (MeasureTheory.measure_ne_top _ _)
      have hb : 0 ≤ 1 - stdNormalCDF s := sub_nonneg.2 (stdNormalCDF_le_one s)
      exact (ENNReal.le_ofReal_iff_toReal_le hne hb).2 hpos_toReal
    have hneg_enn : μn {xy | W xy ≤ -a} ≤ ENNReal.ofReal (1 - stdNormalCDF s) := by
      rw [h_measure_W_le_neg_eq]
      exact hpos_enn
    have hμn_tail :
        μn {xy | t ≤ U xy} ≤ 2 * ENNReal.ofReal (1 - stdNormalCDF s) := by
      calc
        μn {xy | t ≤ U xy}
            ≤ μn {xy | W xy ≥ a} + μn {xy | W xy ≤ -a} := h_union_bound
        _ ≤ ENNReal.ofReal (1 - stdNormalCDF s) + ENNReal.ofReal (1 - stdNormalCDF s) := by
              exact add_le_add hpos_enn hneg_enn
        _ = 2 * ENNReal.ofReal (1 - stdNormalCDF s) := by ring
    -- Compute the standard normal tail exactly.
    have hμStd_tail :
        μStd {z | t ≤ V z} = 2 * ENNReal.ofReal (1 - stdNormalCDF s) := by
      simpa [μStd, V, s] using
        (gaussian_quadratic_tail_measure (L := L) hL t ht)
    -- Since both measures are finite, it suffices to compare `toReal`.
    have hne1 : μn {xy | t ≤ U xy} ≠ ⊤ := MeasureTheory.measure_ne_top _ _
    have hne2 : μStd {z | t ≤ V z} ≠ ⊤ := MeasureTheory.measure_ne_top _ _
    have htoreal :
        (μn {xy | t ≤ U xy}).toReal ≤ (μStd {z | t ≤ V z}).toReal := by
      have hb : 0 ≤ 2 * (1 - stdNormalCDF s) := by
        have : 0 ≤ 1 - stdNormalCDF s := sub_nonneg.2 (stdNormalCDF_le_one s)
        nlinarith
      have hμn_toReal :
          (μn {xy | t ≤ U xy}).toReal ≤ 2 * (1 - stdNormalCDF s) := by
        have h0' : 0 ≤ 1 - stdNormalCDF s := sub_nonneg.2 (stdNormalCDF_le_one s)
        have h2mul : 2 * ENNReal.ofReal (1 - stdNormalCDF s) = ENNReal.ofReal (2 * (1 - stdNormalCDF s)) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        have := ENNReal.toReal_le_of_le_ofReal hb (h2mul ▸ hμn_tail)
        simpa using this
      have hμStd_toReal :
          (μStd {z | t ≤ V z}).toReal = 2 * (1 - stdNormalCDF s) := by
        have h0' : 0 ≤ 1 - stdNormalCDF s := sub_nonneg.2 (stdNormalCDF_le_one s)
        have h2mul : 2 * ENNReal.ofReal (1 - stdNormalCDF s) = ENNReal.ofReal (2 * (1 - stdNormalCDF s)) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        rw [hμStd_tail, h2mul, ENNReal.toReal_ofReal hb]
      simpa [hμStd_toReal] using hμn_toReal
    exact (ENNReal.toReal_le_toReal hne1 hne2).1 htoreal

  -- Layer cake formula with `G(u) = exp(β u) - 1`, so `G'(t) = β exp(β t)`.
  let g : ℝ → ℝ := fun t => β * Real.exp (β * t)
  have g_intble : ∀ t > 0, IntervalIntegrable g volume 0 t := by
    intro t ht
    have hcont : Continuous g := by fun_prop
    exact (hcont.continuousOn).intervalIntegrable
  have g_nn : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), 0 ≤ g t := by
    refine ae_of_all _ (fun t => ?_)
    have : 0 ≤ Real.exp (β * t) := by positivity
    nlinarith [hβ0]

  have hG_eval : ∀ u : ℝ, 0 ≤ u → (∫ t in (0 : ℝ)..u, g t) = Real.exp (β * u) - 1 := by
    intro u hu
    by_cases hβz : β = 0
    · subst hβz
      simp [g]
    -- Fundamental theorem of calculus for `t ↦ exp(β t)`.
    have hderiv : deriv (fun t : ℝ => Real.exp (β * t)) = fun t => g t := by
      funext t
      have h := Real.hasDerivAt_exp (β * t)
      have hmul : HasDerivAt (fun t => β * t) β t := hasDerivAt_const_mul β
      have hcomp : HasDerivAt (fun t => Real.exp (β * t)) (Real.exp (β * t) * β) t := h.comp t hmul
      rw [hcomp.deriv]
      simp only [g]
      ring
    have hdiff : ∀ x ∈ Set.uIcc (0 : ℝ) u, DifferentiableAt ℝ (fun t : ℝ => Real.exp (β * t)) x := by
      intro x _
      exact Real.differentiableAt_exp.comp x (differentiableAt_id.const_mul β)
    have hcont : ContinuousOn (fun t => g t) (Set.uIcc (0 : ℝ) u) := by
      have : Continuous g := by fun_prop
      exact this.continuousOn
    have hFTC :=
      intervalIntegral.integral_deriv_eq_sub' (a := (0 : ℝ)) (b := u)
        (f := fun t : ℝ => Real.exp (β * t)) (f' := fun t => g t) hderiv hdiff hcont
    simp [g, Real.exp_zero, sub_eq_add_neg, add_comm]

  -- Apply the layer-cake identity to compare `μn` and the standard normal law.
  have h_layercake_μn :
      ∫⁻ xy, ENNReal.ofReal (Real.exp (β * U xy) - 1) ∂μn =
        ∫⁻ t in Set.Ioi (0 : ℝ), μn {xy | t ≤ U xy} * ENNReal.ofReal (g t) := by
    have hU_nn : 0 ≤ᵐ[μn] U := by
      exact Filter.Eventually.of_forall hU_nonneg
    have hU_ae : AEMeasurable U μn := hU_meas.aemeasurable
    have h0 :
        (fun xy => ENNReal.ofReal (∫ t in (0 : ℝ)..U xy, g t))
          =ᵐ[μn] fun xy => ENNReal.ofReal (Real.exp (β * U xy) - 1) := by
      filter_upwards [] with xy
      simp [hG_eval (U xy) (hU_nonneg xy)]
    have h :=
      MeasureTheory.lintegral_comp_eq_lintegral_meas_le_mul (μ := μn) (f := U)
        hU_nn hU_ae g_intble g_nn
    rw [← h]
    exact MeasureTheory.lintegral_congr_ae h0.symm

  -- The corresponding identity for `V` under standard normal.
  have h_layercake_μStd :
      ∫⁻ z, ENNReal.ofReal (Real.exp (β * V z) - 1) ∂μStd =
        ∫⁻ t in Set.Ioi (0 : ℝ), μStd {z | t ≤ V z} * ENNReal.ofReal (g t) := by
    have hV_nn : 0 ≤ᵐ[μStd] V := by
      exact Filter.Eventually.of_forall hV_nonneg
    have hV_meas : AEMeasurable V μStd := (by
      have : Measurable V := by fun_prop
      exact this.aemeasurable)
    have h0 :
        (fun z => ENNReal.ofReal (∫ t in (0 : ℝ)..V z, g t))
          =ᵐ[μStd] fun z => ENNReal.ofReal (Real.exp (β * V z) - 1) := by
      filter_upwards [] with z
      simp [hG_eval (V z) (hV_nonneg z)]
    have h :=
      MeasureTheory.lintegral_comp_eq_lintegral_meas_le_mul (μ := μStd) (f := V)
        hV_nn hV_meas g_intble g_nn
    rw [← h]
    exact MeasureTheory.lintegral_congr_ae h0.symm

  have h_lintegral_le :
      ∫⁻ xy, ENNReal.ofReal (Real.exp (β * U xy) - 1) ∂μn ≤
        ∫⁻ z, ENNReal.ofReal (Real.exp (β * V z) - 1) ∂μStd := by
    -- Compare the layer-cake integrands using the tail inequality.
    rw [h_layercake_μn, h_layercake_μStd]
    refine MeasureTheory.lintegral_mono ?_
    intro t
    by_cases ht0 : t ∈ Set.Ioi (0 : ℝ)
    · have htpos : 0 < t := ht0
      have hmeas : μn {xy | t ≤ U xy} ≤ μStd {z | t ≤ V z} := h_tail_le t htpos
      have hg0 : 0 ≤ g t := by
        have : 0 ≤ Real.exp (β * t) := by positivity
        nlinarith [hβ0]
      exact mul_le_mul' hmeas le_rfl
    · simp only [Set.mem_Ioi, not_lt] at ht0
      -- case `t ≤ 0`: both sets are the whole space, since `U ≥ 0` and `V ≥ 0`
      have hUniv1 : {xy | t ≤ U xy} = Set.univ := by
        ext xy; simp [le_trans ht0 (hU_nonneg xy)]
      have hUniv2 : {z | t ≤ V z} = Set.univ := by
        ext z; simp [le_trans ht0 (hV_nonneg z)]
      simp only [hUniv1, hUniv2, MeasureTheory.measure_univ, one_mul, le_refl]

  -- The Gaussian moment `E[exp(2βL² Z²)] = 1/√(1 - 4βL²)`.
  have hβ_lt : 2 * β * L ^ 2 < (1 / 2 : ℝ) := by
    nlinarith [hβ]

  have h_std_moment :
      (∫ z, Real.exp (β * V z) ∂μStd) = 1 / Real.sqrt (1 - 4 * β * L ^ 2) := by
    simpa [μStd, V] using
      (gaussian_exp_quadratic_moment (L := L) (β := β) hβ)

  have h_exp_nonneg : ∀ xy, 0 ≤ Real.exp (β * U xy) := by intro xy; exact Real.exp_nonneg _
  have h_exp_meas : Measurable (fun xy => Real.exp (β * U xy)) :=
    (hU_meas.const_mul β).exp
  have h_expV_nonneg : ∀ z, 0 ≤ Real.exp (β * V z) := by intro z; exact Real.exp_nonneg _

  have hμStd_one : μStd Set.univ = 1 := by simp
  have hμn_one : μn Set.univ = 1 := by simp

  have h_expect_le :
      (∫ xy, Real.exp (β * U xy) ∂μn) ≤ 1 / Real.sqrt (1 - 4 * β * L ^ 2) := by
    -- `∫ exp = 1 + ∫ (exp - 1)`; compare the `(exp - 1)` parts through `h_lintegral_le`.
    have hU_ge : ∀ xy, 0 ≤ Real.exp (β * U xy) - 1 := by
      intro xy
      have h1 : 0 ≤ β * U xy := mul_nonneg hβ0 (hU_nonneg xy)
      have h2 : 1 ≤ Real.exp (β * U xy) := Real.one_le_exp h1
      linarith
    have hV_ge : ∀ z, 0 ≤ Real.exp (β * V z) - 1 := by
      intro z
      have h1 : 0 ≤ β * V z := mul_nonneg hβ0 (hV_nonneg z)
      have h2 : 1 ≤ Real.exp (β * V z) := Real.one_le_exp h1
      linarith

    have hIntV : Integrable (fun z => Real.exp (β * V z) - 1) μStd := by
      have hInt : Integrable (fun z => Real.exp (β * V z)) μStd := by
        have heq : ∀ z, Real.exp ((2 * β * L^2) * z^2) = Real.exp (β * V z) := by
          intro z; simp only [V]; ring_nf
        have hInt' := integrable_exp_quadratic_gaussian (2 * β * L^2) hβ_lt
        exact hInt'.congr (Filter.Eventually.of_forall heq)
      exact hInt.sub (integrable_const 1)

    have hIntU : Integrable (fun xy => Real.exp (β * U xy) - 1) μn := by
      have hV_fin : (∫⁻ z, ENNReal.ofReal (Real.exp (β * V z) - 1) ∂μStd) < ⊤ := by
        have hnn : 0 ≤ᵐ[μStd] fun z => Real.exp (β * V z) - 1 := ae_of_all μStd hV_ge
        rw [← MeasureTheory.hasFiniteIntegral_iff_ofReal hnn]
        exact hIntV.hasFiniteIntegral
      have hlt := lt_of_le_of_lt h_lintegral_le hV_fin
      have hmeas : Measurable (fun xy => Real.exp (β * U xy) - 1) :=
        (measurable_exp.comp (hU_meas.const_mul β)).sub measurable_const
      exact integrable_of_lintegral_ofReal_lt_top hmeas (ae_of_all μn hU_ge) hlt

    have hU_real := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hIntU (ae_of_all μn hU_ge)
    have hV_real := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hIntV (ae_of_all μStd hV_ge)

    have hU_le_V :
        ∫ xy, (Real.exp (β * U xy) - 1) ∂μn ≤ ∫ z, (Real.exp (β * V z) - 1) ∂μStd := by
      have hneU : ENNReal.ofReal (∫ xy, (Real.exp (β * U xy) - 1) ∂μn) ≠ ⊤ :=
        ENNReal.ofReal_ne_top
      have hneV : ENNReal.ofReal (∫ z, (Real.exp (β * V z) - 1) ∂μStd) ≠ ⊤ := by
        exact ENNReal.ofReal_ne_top
      have hle_ennreal : ENNReal.ofReal (∫ xy, (Real.exp (β * U xy) - 1) ∂μn) ≤
            ENNReal.ofReal (∫ z, (Real.exp (β * V z) - 1) ∂μStd) := by
        simpa [hU_real, hV_real] using h_lintegral_le
      have hV_int_nn : 0 ≤ ∫ z, (Real.exp (β * V z) - 1) ∂μStd :=
        integral_nonneg (fun z => hV_ge z)
      exact (ENNReal.ofReal_le_ofReal_iff hV_int_nn).1 hle_ennreal

    -- `∫ exp = 1 + ∫ (exp - 1)`, since `μn` is a probability measure
    have hU_exp :
        ∫ xy, Real.exp (β * U xy) ∂μn =
          1 + ∫ xy, (Real.exp (β * U xy) - 1) ∂μn := by
      have heq : ∀ xy, Real.exp (β * U xy) = (Real.exp (β * U xy) - 1) + 1 := fun _ => by ring
      conv_lhs => rw [show (fun xy => Real.exp (β * U xy)) = (fun xy => (Real.exp (β * U xy) - 1) + 1)
          from funext heq]
      rw [integral_add hIntU (integrable_const 1), integral_const]
      have hreal : μn.real Set.univ = 1 := by simp [Measure.real, hμn_one]
      simp only [hreal, one_smul, add_comm]
    have hV_exp :
        ∫ z, Real.exp (β * V z) ∂μStd =
          1 + ∫ z, (Real.exp (β * V z) - 1) ∂μStd := by
      have heq : ∀ z, Real.exp (β * V z) = (Real.exp (β * V z) - 1) + 1 := fun _ => by ring
      conv_lhs => rw [show (fun z => Real.exp (β * V z)) = (fun z => (Real.exp (β * V z) - 1) + 1)
          from funext heq]
      rw [integral_add hIntV (integrable_const 1), integral_const]
      have hreal : μStd.real Set.univ = 1 := by simp [Measure.real, hμStd_one]
      simp only [hreal, one_smul, add_comm]
    calc
      (∫ xy, Real.exp (β * U xy) ∂μn)
          = 1 + ∫ xy, (Real.exp (β * U xy) - 1) ∂μn := hU_exp
      _ ≤ 1 + ∫ z, (Real.exp (β * V z) - 1) ∂μStd := by gcongr
      _ = ∫ z, Real.exp (β * V z) ∂μStd := by symm; exact hV_exp
      _ = 1 / Real.sqrt (1 - 4 * β * L ^ 2) := h_std_moment

  have h_eq_form : ∀ xy, β * U xy = β * (W xy)^2 / (1 - ρ) := fun xy => by
    simp only [U]; ring
  have h_expect_le' : (∫ xy, Real.exp (β * (W xy)^2 / (1 - ρ)) ∂μn) ≤ 1 / Real.sqrt (1 - 4 * β * L^2) := by
    convert h_expect_le using 2
    ext xy
    congr 1
    exact (h_eq_form xy).symm
  simpa [gaussianExpectation, x_coords, y_coords, μn, W] using h_expect_le'

  end Gaussian.RobustBorell
