import Gaussian.Isoperimetry.Bobkov.DifferentiationTools
import Gaussian.Isoperimetry.Bobkov.TimeBallDomination
import Gaussian.Isoperimetry.Bobkov.Hypotheses
import Gaussian.Isoperimetry.Roadmap
import Gaussian.Isoperimetry.ContinuityAtZero
import Gaussian.NoiseOp.Limits
import Gaussian.Borell.BivariateIBP.Measurability
import Gaussian.IBP.PolyGrowth.OUPaths
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

open Classical

variable {n : ℕ}

/-!
# Bobkov's functional inequality for smooth functions with bounded gradient

`bobkov_functional_inequality_smooth` derives Bobkov's inequality
`I(E f) ≤ E √(I(f)² + |∇f|²)` from three properties of the semigroup functional
`F(t) = E √(I(P_t f)² + |∇P_t f|²)`:

- `F` is antitone on `(0,∞)`,
- the limit of `F` as `t → ∞`,
- the limit of `F` as `t → 0⁺`.

This file proves these three properties for `f` satisfying `BobkovHardAnalysisData f` and
`HasBoundedEGrad f`, giving `bobkov_functional_inequality_smooth_unconditional`. The
differentiation data and iterated-derivative growth are hypotheses, not conclusions established
here. The argument avoids `ContinuousMultilinearMap`-valued differentiation under the integral.
-/

private lemma sqrt_sum_sq_le_sum_abs {n : ℕ} (a : Fin n → ℝ) :
    Real.sqrt (∑ i : Fin n, (a i) ^ 2) ≤ ∑ i : Fin n, |a i| := by
  have hsq : (∑ i : Fin n, (a i) ^ 2) ≤ (∑ i : Fin n, |a i|) ^ 2 := by
    have hdiag :
        (∑ i : Fin n, |a i|) ^ 2 =
          ∑ i : Fin n, ∑ j : Fin n, |a i| * |a j| := by
      simpa [pow_two] using
        (Finset.sum_mul_sum (s := Finset.univ) (t := Finset.univ)
          (f := fun i : Fin n => |a i|) (g := fun j : Fin n => |a j|))
    rw [hdiag]
    refine Finset.sum_le_sum ?_
    intro i hi
    have hterm :
        (a i) ^ 2 ≤ ∑ j : Fin n, |a i| * |a j| := by
      have hdiag_term :
          |a i| * |a i| ≤ ∑ j : Fin n, |a i| * |a j| := by
        simpa using
          (Finset.single_le_sum (s := Finset.univ) (f := fun j : Fin n => |a i| * |a j|)
            (by intro j hj; positivity) (Finset.mem_univ i))
      simpa [pow_two, sq_abs] using hdiag_term
    exact hterm
  have hnonneg : 0 ≤ ∑ i : Fin n, |a i| := by
    refine Finset.sum_nonneg ?_
    intro i hi
    exact abs_nonneg _
  have := Real.sqrt_le_sqrt hsq
  simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg hnonneg] using this

private lemma abs_eGradNorm_sub_le_sum_abs {n : ℕ} (a b : Fin n → ℝ) :
    |Real.sqrt (∑ i : Fin n, (a i) ^ 2) - Real.sqrt (∑ i : Fin n, (b i) ^ 2)| ≤
      ∑ i : Fin n, |a i - b i| := by
  set x : GaussianSpaceEuc n := WithLp.toLp 2 a
  set y : GaussianSpaceEuc n := WithLp.toLp 2 b
  have hx : ‖x‖ = Real.sqrt (∑ i : Fin n, (a i) ^ 2) := by
    rw [PiLp.norm_eq_of_L2]
    simp [x]
  have hy : ‖y‖ = Real.sqrt (∑ i : Fin n, (b i) ^ 2) := by
    rw [PiLp.norm_eq_of_L2]
    simp [y]
  have hsub :
      ‖x - y‖ = Real.sqrt (∑ i : Fin n, (a i - b i) ^ 2) := by
    rw [PiLp.norm_eq_of_L2]
    simp [x, y]
  calc
    |Real.sqrt (∑ i : Fin n, (a i) ^ 2) - Real.sqrt (∑ i : Fin n, (b i) ^ 2)|
        = |‖x‖ - ‖y‖| := by simp [hx, hy]
    _ ≤ ‖x - y‖ := by simpa [Real.norm_eq_abs] using (abs_norm_sub_norm_le x y)
    _ = Real.sqrt (∑ i : Fin n, (a i - b i) ^ 2) := hsub
    _ ≤ ∑ i : Fin n, |a i - b i| := sqrt_sum_sq_le_sum_abs (n := n) (fun i => a i - b i)

/-! ### Antitonicity -/

/-- The Bobkov semigroup functional `t ↦ E √(I(P_t f)² + |∇P_t f|²)` is antitone on `(0, ∞)`:
its derivative is the velocity integral, which is nonpositive. -/
lemma bobkovSemigroupFunctional_antitone_of_iteratedFDeriv {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hData : BobkovHardAnalysisData f) :
    AntitoneOn (bobkovSemigroupFunctionalEuc (n := n) f) (Set.Ioi 0) := by
  classical
  let hball : BobkovTimeBallGrowthData f := hData.timeBallGrowth
  let hDiff : BobkovDifferentiationData f := hData.differentiation
  set F : ℝ → ℝ := bobkovSemigroupFunctionalEuc (n := n) f
  have hF_diff : DifferentiableOn ℝ F (Set.Ioi 0) := by
    intro t ht
    have ht' : 0 < t := by simpa [Set.mem_Ioi] using ht
    obtain ⟨Cdom, mdom, hCdom, hmdom, h_poly⟩ :=
      bobkovVelocityWeight_polyBound_on_ball_of_iteratedFDeriv (n := n) (f := f)
        hball t ht'
    have h_hasDerivAt :=
      bobkov_functional_hasDerivAt_velocity_integral_of_polyBound (n := n) (f := f)
        hDiff t ht'
        Cdom mdom hCdom hmdom h_poly
    exact h_hasDerivAt.differentiableAt.differentiableWithinAt
  have hF_deriv_nonpos : ∀ t, 0 < t → deriv F t ≤ 0 := by
    intro t ht
    obtain ⟨Cdom, mdom, hCdom, hmdom, h_poly⟩ :=
      bobkovVelocityWeight_polyBound_on_ball_of_iteratedFDeriv (n := n) (f := f)
        hball t ht
    have h_deriv_eq :=
      bobkov_functional_deriv_eq_velocity_integral_of_polyBound (n := n) (f := f)
        hDiff t ht
        Cdom mdom hCdom hmdom h_poly
    have h_nonpos :=
      (bobkov_functional_deriv_nonpos (n := n) (f := f) hDiff t ht)
    exact (h_nonpos (h_deriv_eq := by simpa [F] using h_deriv_eq))
  have hanti := (bobkov_functional_antitone (n := n) (f := f))
  exact hanti (by simpa [F] using hF_diff) hF_deriv_nonpos

/-! ### Endpoint limits for functions with bounded gradient -/

/-- `f` has bounded gradient: every coordinate partial derivative `eGrad f x i` is bounded in
absolute value by one constant `M ≥ 0`. -/
def HasBoundedEGrad {n : ℕ} (f : GaussianSpaceEuc n → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ i x, |eGrad f x i| ≤ M

/-- The gradient commutes with the Ornstein–Uhlenbeck semigroup up to the factor `e^{-t}`:
`∂ᵢ (P_t f) = e^{-t} P_t (∂ᵢ f)` for `t > 0` and `C²` functions `f` with values in `[0,1]` and
bounded gradient. -/
lemma eGrad_ou_eq {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf_smooth2 : ContDiff ℝ 2 f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_eGrad_bdd : HasBoundedEGrad (n := n) f)
    {t : ℝ} (ht : 0 < t) (x : GaussianSpaceEuc n) (i : Fin n) :
    eGrad (ornsteinUhlenbeckEuc n t f) x i =
      Real.exp (-t) *
        ornsteinUhlenbeck' n t (fun y : Fin n → ℝ =>
          gradient' (fun z : Fin n → ℝ => f (WithLp.toLp 2 z)) y i) x.ofLp := by
  classical
  let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
  have hg_smooth : ContDiff ℝ 2 g := hf_smooth2.comp PiLp.contDiff_toLp
  have hg_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖ ^ m) := by
    refine ⟨1, 0, by norm_num, by norm_num, ?_⟩
    intro y
    have hy := hf_range (WithLp.toLp 2 y)
    have habs : |g y| ≤ 1 := by
      simpa [g, abs_of_nonneg hy.1] using hy.2
    have : (|g y| : ℝ) ≤ (1 : ℝ) + 1 := le_trans habs (by norm_num)
    simpa [Real.norm_eq_abs, Real.rpow_zero] using this
  rcases hf_eGrad_bdd with ⟨M, hM, hMbdd⟩
  let C : ℝ := max M 1
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hg_grad_growth : ∃ C' m : ℝ, 0 < C' ∧ 0 ≤ m ∧
      ∀ i y, ‖gradient' g y i‖ ≤ C' * (1 + ‖y‖ ^ m) := by
    refine ⟨C, 0, hC, by norm_num, ?_⟩
    intro i y
    have hnorm : ‖gradient' g y i‖ ≤ M := by
      have := hMbdd i (WithLp.toLp 2 y)
      simpa [eGrad, Real.norm_eq_abs, g] using this
    have hMC : M ≤ C := le_max_left _ _
    have hCnn : 0 ≤ C := le_trans hM hMC
    have hone : (1 : ℝ) ≤ (1 + ‖y‖ ^ (0 : ℝ)) := by simp [Real.rpow_zero]
    have hC_le : C ≤ C * (1 + ‖y‖ ^ (0 : ℝ)) := by
      simpa [mul_one] using (mul_le_mul_of_nonneg_left hone hCnn)
    exact le_trans hnorm (le_trans hMC hC_le)
  have hgrad :=
    gradient_ornsteinUhlenbeck_poly (n := n) g t x.ofLp ht hg_smooth hg_growth hg_grad_growth i
  -- Convert the integral on the RHS into `ornsteinUhlenbeck'` of the gradient' component.
  have h_exp_sq : Real.exp (-t) ^ 2 = Real.exp ((-2 : ℝ) * t) := by
    have h' : (-t : ℝ) + (-t) = (-2 : ℝ) * t := by ring
    simpa [pow_two, h'] using (Real.exp_add (-t) (-t)).symm
  have h_exp_sq' : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
    simpa using h_exp_sq
  have hOU :
      ornsteinUhlenbeck' n t (fun y : Fin n → ℝ => gradient' g y i) x.ofLp =
        ∫ z : Fin n → ℝ,
          gradient' g (fun j => Real.exp (-t) * x.ofLp j + Real.sqrt (1 - Real.exp (-(2 * t))) * z j) i ∂
            Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1 := by
    -- unfold and rewrite the `σ` term using `h_exp_sq'`
    simp [ornsteinUhlenbeck', gaussianNoiseOp, h_exp_sq', mul_comm]
  -- Now transport the coordinate identity to `GaussianSpaceEuc`.
  have hgrad' :
      gradient' (ornsteinUhlenbeck' n t g) x.ofLp i =
        Real.exp (-t) * ornsteinUhlenbeck' n t (fun y : Fin n → ℝ => gradient' g y i) x.ofLp := by
    -- rewrite `hgrad` using `hOU`
    simpa [hOU, mul_assoc] using hgrad
  simpa [eGrad, ornsteinUhlenbeckEuc, g] using hgrad'

private lemma bobkovSemigroupFunctional_tendsto_atTop_of_bounded_eGrad {n : ℕ}
    (f : GaussianSpaceEuc n → ℝ)
    (hData : BobkovDifferentiationData f)
    (hf_eGrad_bdd : HasBoundedEGrad (n := n) f) :
    Filter.Tendsto (bobkovSemigroupFunctionalEuc (n := n) f) Filter.atTop
      (nhds (gaussianIsoProfile (∫ x, f x ∂gaussianMeasureEuc n))) := by
  classical
  have hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := hData.range01
  have hf_smooth : ContDiff ℝ 5 f := hData.smooth
  have hf_uniform_interior :
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε :=
    hData.exists_uniform
  let μ := gaussianMeasureEuc n
  have : MeasureTheory.IsProbabilityMeasure μ := by
    -- `gaussianMeasureEuc` is a pushforward of the product Gaussian measure.
    simpa [μ, gaussianMeasureEuc_eq_map] using
      (inferInstance :
        MeasureTheory.IsProbabilityMeasure ((coordinateGaussian n).map (euclideanToCoord n)))
  have : MeasureTheory.IsFiniteMeasure μ := by infer_instance
  rcases hf_eGrad_bdd with ⟨M, hM, hMbdd⟩
  have hf_eGrad_bdd' : HasBoundedEGrad (n := n) f := ⟨M, hM, hMbdd⟩
  let F : ℝ → GaussianSpaceEuc n → ℝ := fun t x =>
    Real.sqrt ((gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x)) ^ 2 +
      (eGradNorm (ornsteinUhlenbeckEuc n t f) x) ^ 2)
  have hmeas : ∀ᶠ t in Filter.atTop, MeasureTheory.AEStronglyMeasurable (F t) μ := by
    -- We only need measurability for `t > 0`, which holds eventually atTop.
    have htpos : ∀ᶠ t : ℝ in Filter.atTop, 0 < t := Filter.eventually_gt_atTop (0 : ℝ)
    filter_upwards [htpos] with t ht
    have hf_smooth2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
    -- `x ↦ ornsteinUhlenbeckEuc n t f x` is measurable.
    have hf_meas : Measurable f := hf_smooth.continuous.measurable
    let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
    have hg_meas : Measurable g := hf_meas.comp (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable
    have hPtg_meas : Measurable (ornsteinUhlenbeck' n t g) := by
      change Measurable (gaussianNoiseOp n (Real.exp (-t)) g)
      exact (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t)) g hg_meas).measurable
    have hPt_meas : Measurable (ornsteinUhlenbeckEuc n t f) := by
      change Measurable
        ((ornsteinUhlenbeck' n t fun y : Fin n → ℝ => f (WithLp.toLp 2 y)) ∘
          WithLp.ofLp)
      exact hPtg_meas.comp (WithLp.measurable_ofLp 2 (Fin n → ℝ))
    have hI_meas : Measurable fun x => gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x) :=
      measurable_gaussianIsoProfile.comp hPt_meas
    -- Measurability of `eGradNorm` using the explicit formula for each component.
    have heGrad_meas : ∀ i : Fin n, Measurable fun x : GaussianSpaceEuc n => eGrad (ornsteinUhlenbeckEuc n t f) x i := by
      intro i
      let gi : (Fin n → ℝ) → ℝ := fun y : Fin n → ℝ =>
        gradient' (fun z : Fin n → ℝ => f (WithLp.toLp 2 z)) y i
      have hgi_meas : Measurable gi := by
        have hg_smooth : ContDiff ℝ 2 (fun z : Fin n → ℝ => f (WithLp.toLp 2 z)) :=
          hf_smooth2.comp PiLp.contDiff_toLp
        exact (contDiff_one_gradient_component (n := n)
          (f := fun z : Fin n → ℝ => f (WithLp.toLp 2 z)) i hg_smooth).continuous.measurable
      have hPtgi_meas : Measurable (ornsteinUhlenbeck' n t gi) := by
        change Measurable (gaussianNoiseOp n (Real.exp (-t)) gi)
        exact (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t)) gi hgi_meas).measurable
      have hPtgi_meas' : Measurable fun x : GaussianSpaceEuc n => ornsteinUhlenbeck' n t gi x.ofLp :=
        hPtgi_meas.comp (WithLp.measurable_ofLp 2 (Fin n → ℝ))
      have hEq := eGrad_ou_eq (n := n) (f := f) hf_smooth2 hf_range hf_eGrad_bdd' ht
      rw [show (fun x => eGrad (ornsteinUhlenbeckEuc n t f) x i) =
          fun x => Real.exp (-t) * ornsteinUhlenbeck' n t gi x.ofLp by
        funext x
        exact hEq x i]
      change Measurable
        ((fun _ : GaussianSpaceEuc n => Real.exp (-t)) *
          fun x => ornsteinUhlenbeck' n t gi x.ofLp)
      exact measurable_const.mul hPtgi_meas'
    have hgradNorm_meas : Measurable fun x : GaussianSpaceEuc n => eGradNorm (ornsteinUhlenbeckEuc n t f) x := by
      unfold eGradNorm
      have hsum : Measurable fun x : GaussianSpaceEuc n =>
          ∑ i : Fin n, (eGrad (ornsteinUhlenbeckEuc n t f) x i) ^ 2 := by
        simpa using (Finset.measurable_fun_sum (s := (Finset.univ : Finset (Fin n)))
          (f := fun i x => (eGrad (ornsteinUhlenbeckEuc n t f) x i) ^ 2)
          (fun i _ => (heGrad_meas i).pow_const 2))
      exact continuous_sqrt.measurable.comp hsum
    have hsum_meas : Measurable fun x =>
        (gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x)) ^ 2 +
          (eGradNorm (ornsteinUhlenbeckEuc n t f) x) ^ 2 :=
      (hI_meas.pow_const 2).add (hgradNorm_meas.pow_const 2)
    exact (continuous_sqrt.measurable.comp hsum_meas).aestronglyMeasurable
  have hbound : ∃ C, ∀ᶠ t in Filter.atTop, (∀ᵐ x ∂μ, ‖F t x‖ ≤ C) := by
    refine ⟨Real.sqrt (1 + (Real.sqrt n * M) ^ 2), ?_⟩
    have htpos : ∀ᶠ t : ℝ in Filter.atTop, 0 < t := Filter.eventually_gt_atTop (0 : ℝ)
    filter_upwards [htpos] with t ht
    refine Filter.Eventually.of_forall ?_
    intro x
    have hI : |gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x)| ≤ 1 :=
      gaussianIsoProfile_abs_le_one
    have h_each : ∀ i : Fin n, |eGrad (ornsteinUhlenbeckEuc n t f) x i| ≤ M := by
      intro i
      have hf_smooth2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
      let gi : (Fin n → ℝ) → ℝ := fun y : Fin n → ℝ =>
        gradient' (fun z : Fin n → ℝ => f (WithLp.toLp 2 z)) y i
      have hgi_bdd : ∀ y, |gi y| ≤ M := by
        intro y
        simpa [gi, eGrad] using (hMbdd i (WithLp.toLp 2 y))
      have hPt_bdd : |ornsteinUhlenbeck' n t gi x.ofLp| ≤ M :=
        abs_ornsteinUhlenbeck'_le (n := n) (t := t) (f := gi) (x := x.ofLp) hM hgi_bdd
      have hρ_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hρ_nn : 0 ≤ Real.exp (-t) := le_of_lt (Real.exp_pos _)
      have hEq := eGrad_ou_eq (n := n) (f := f) hf_smooth2 hf_range hf_eGrad_bdd' ht x i
      have : |Real.exp (-t) * ornsteinUhlenbeck' n t gi x.ofLp| ≤ M := by
        calc
          |Real.exp (-t) * ornsteinUhlenbeck' n t gi x.ofLp|
              = Real.exp (-t) * |ornsteinUhlenbeck' n t gi x.ofLp| := by
                  simp [abs_mul, abs_of_nonneg hρ_nn]
          _ ≤ Real.exp (-t) * M := by gcongr
          _ ≤ 1 * M := by gcongr
          _ = M := by ring
      simpa [gi, hEq, mul_assoc] using this
    have hgrad_le : eGradNorm (ornsteinUhlenbeckEuc n t f) x ≤ Real.sqrt n * M := by
      unfold eGradNorm
      have hsum :
          ∑ i : Fin n, (eGrad (ornsteinUhlenbeckEuc n t f) x i) ^ 2 ≤ n * M ^ 2 := by
        have hterm : ∀ i : Fin n, (eGrad (ornsteinUhlenbeckEuc n t f) x i) ^ 2 ≤ M ^ 2 := by
          intro i
          have hi := h_each i
          have hi' : |eGrad (ornsteinUhlenbeckEuc n t f) x i| ^ 2 ≤ M ^ 2 := by
            simpa [pow_two] using (mul_le_mul hi hi (abs_nonneg _) hM)
          simpa [pow_two, sq_abs] using hi'
        calc
          ∑ i : Fin n, (eGrad (ornsteinUhlenbeckEuc n t f) x i) ^ 2
              ≤ ∑ _ : Fin n, M ^ 2 := Finset.sum_le_sum (fun i _ => hterm i)
          _ = n * M ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      have hsqrt : Real.sqrt (∑ i : Fin n, (eGrad (ornsteinUhlenbeckEuc n t f) x i) ^ 2) ≤
          Real.sqrt (n * M ^ 2) :=
        Real.sqrt_le_sqrt hsum
      -- Rewrite `√(n * M^2)` as `√n * M`.
      have hn : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
      have hM2 : 0 ≤ (M ^ 2 : ℝ) := sq_nonneg M
      have hrewrite : Real.sqrt (n * M ^ 2) = Real.sqrt n * M := by
        have hM' : Real.sqrt (M ^ 2) = M := by
          simpa [abs_of_nonneg hM] using (Real.sqrt_sq_eq_abs M)
        calc
          Real.sqrt (n * M ^ 2) = Real.sqrt (n : ℝ) * Real.sqrt (M ^ 2) := by
            simp [Real.sqrt_mul, hn]
          _ = Real.sqrt n * M := by simp [hM']
      exact (le_trans hsqrt (le_of_eq hrewrite))
    have hI_sq : (gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x)) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x) :=
        gaussianIsoProfile_nonneg _
      have habs : |gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x)| =
          gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x) := by
        simp [abs_of_nonneg h0]
      have : gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x) ≤ 1 := by simpa [habs] using hI
      nlinarith
    have hgrad_sq : (eGradNorm (ornsteinUhlenbeckEuc n t f) x) ^ 2 ≤ (Real.sqrt n * M) ^ 2 :=
      by
        have hnn : 0 ≤ eGradNorm (ornsteinUhlenbeckEuc n t f) x := by simp [eGradNorm]
        have hrhs : 0 ≤ Real.sqrt n * M := mul_nonneg (Real.sqrt_nonneg _) hM
        -- Square is monotone on `ℝ≥0`.
        simpa [pow_two] using (mul_le_mul hgrad_le hgrad_le hnn hrhs)
    have hsum : (gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x)) ^ 2 +
        (eGradNorm (ornsteinUhlenbeckEuc n t f) x) ^ 2 ≤ 1 + (Real.sqrt n * M) ^ 2 := by
      linarith [hI_sq, hgrad_sq]
    have := Real.sqrt_le_sqrt hsum
    simpa [F, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using this
  have hlim : ∀ᵐ x ∂μ, Filter.Tendsto (fun t => F t x) Filter.atTop
      (nhds (gaussianIsoProfile (∫ x, f x ∂μ))) := by
    refine ae_of_all _ ?_
    intro x
    -- Pointwise limit of `P_t f`.
    let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
    have hg_cont : Continuous g :=
      hf_smooth.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ))
    have hg_meas : Measurable g := hg_cont.measurable
    have hg_bdd : ∃ B, ∀ y, |g y| ≤ B := by
      refine ⟨1, fun y => ?_⟩
      have hy := hf_range (WithLp.toLp 2 y)
      simpa [g, abs_of_nonneg hy.1] using hy.2
    have hg_int : MeasureTheory.Integrable g (coordinateGaussian n) := by
      rcases hg_bdd with ⟨B, hB⟩
      refine MeasureTheory.Integrable.of_bound (hg_meas.aestronglyMeasurable) B ?_
      filter_upwards with y
      simpa [Real.norm_eq_abs] using hB y
    have hPt :=
      ornsteinUhlenbeck'_tendsto_mean (n := n) g x.ofLp hg_int hg_meas hg_bdd hg_cont
    have hmean_eq : gaussianMean n g = ∫ x, f x ∂μ := by
      -- Convert the `GaussianSpaceEuc` integral to coordinates using `gaussianMeasureEuc_eq_map`.
      simp [μ, gaussianMeasureEuc_eq_map, coordinateGaussian, euclideanToCoord, g,
        MeasureTheory.integral_map_equiv (euclideanToCoord n)]
    have hPt' :
        Filter.Tendsto (fun t => ornsteinUhlenbeckEuc n t f x) Filter.atTop (nhds (∫ x, f x ∂μ)) := by
      simpa [ornsteinUhlenbeckEuc, g, hmean_eq] using hPt
    rcases hf_uniform_interior with ⟨ε, hεpos, hεhalf, hε⟩
    have hmean_mem : (∫ x, f x ∂μ) ∈ Set.Ioo (0 : ℝ) 1 := by
      have hle : ε ≤ ∫ x, f x ∂μ := by
        have hεle : ∀ x, ε ≤ f x := fun x => (hε x).1
        have hf_int : MeasureTheory.Integrable f μ := by
          have hf_ae : MeasureTheory.AEStronglyMeasurable f μ :=
            (hf_smooth.continuous.measurable.aestronglyMeasurable)
          refine MeasureTheory.Integrable.of_bound hf_ae (1 : ℝ) ?_
          filter_upwards with x
          have hx := hf_range x
          simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
        have h0 : (0 : GaussianSpaceEuc n → ℝ) ≤ᶠ[MeasureTheory.ae μ]
            (fun _ : GaussianSpaceEuc n => (ε : ℝ)) :=
          Filter.Eventually.of_forall (fun _ => by
            simpa using (le_of_lt hεpos))
        have hle' : (fun _ : GaussianSpaceEuc n => (ε : ℝ)) ≤ᶠ[MeasureTheory.ae μ] f :=
          Filter.Eventually.of_forall hεle
        have hmono :=
          MeasureTheory.integral_mono_of_nonneg (μ := μ) (f := fun _ : GaussianSpaceEuc n => (ε : ℝ)) (g := f)
            h0 hf_int hle'
        simpa [MeasureTheory.integral_const, MeasureTheory.probReal_univ] using hmono
      have hge : ∫ x, f x ∂μ ≤ 1 - ε := by
        have hεge : ∀ x, f x ≤ 1 - ε := fun x => (hε x).2
        have := MeasureTheory.integral_mono_of_nonneg (μ := μ)
          (Filter.Eventually.of_forall (fun x => (hf_range x).1))
          (MeasureTheory.integrable_const (1 - ε))
          (Filter.Eventually.of_forall (fun x => by simpa using hεge x))
        simpa [MeasureTheory.integral_const, MeasureTheory.probReal_univ] using this
      refine ⟨lt_of_lt_of_le hεpos hle, ?_⟩
      have : (∫ x, f x ∂μ) < 1 := lt_of_le_of_lt hge (by linarith [hεpos])
      exact this
    have hI_cont : ContinuousAt gaussianIsoProfile (∫ x, f x ∂μ) :=
      (gaussianIsoProfile_hasDerivAt hmean_mem).continuousAt
    have hI_tend :
        Filter.Tendsto (fun t => gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x))
          Filter.atTop (nhds (gaussianIsoProfile (∫ x, f x ∂μ))) :=
      hI_cont.tendsto.comp hPt'
    -- Gradient term tends to 0 by the explicit formula (factor `exp(-t)`).
    have hgrad_tend : Filter.Tendsto (fun t => eGradNorm (ornsteinUhlenbeckEuc n t f) x)
        Filter.atTop (nhds 0) := by
      have htpos : ∀ᶠ t : ℝ in Filter.atTop, 0 < t := Filter.eventually_gt_atTop (0 : ℝ)
      have hf_smooth2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
      have hnonneg : ∀ᶠ t in Filter.atTop, 0 ≤ eGradNorm (ornsteinUhlenbeckEuc n t f) x := by
        exact Filter.Eventually.of_forall (fun _ => by simp [eGradNorm])
      have hupper :
          ∀ᶠ t : ℝ in Filter.atTop,
            eGradNorm (ornsteinUhlenbeckEuc n t f) x ≤ Real.sqrt n * M * Real.exp (-t) := by
        filter_upwards [htpos] with t ht
        -- Bound each gradient' component by `exp(-t) * M`, then sum squares.
        have h_each : ∀ i : Fin n, |eGrad (ornsteinUhlenbeckEuc n t f) x i| ≤ Real.exp (-t) * M := by
          intro i
          let gi : (Fin n → ℝ) → ℝ := fun y : Fin n → ℝ =>
            gradient' (fun z : Fin n → ℝ => f (WithLp.toLp 2 z)) y i
          have hgi_bdd : ∀ y, |gi y| ≤ M := by
            intro y
            simpa [gi, eGrad] using (hMbdd i (WithLp.toLp 2 y))
          have hPt_bdd : |ornsteinUhlenbeck' n t gi x.ofLp| ≤ M :=
            abs_ornsteinUhlenbeck'_le (n := n) (t := t) (f := gi) (x := x.ofLp) hM hgi_bdd
          have hρ_nn : 0 ≤ Real.exp (-t) := le_of_lt (Real.exp_pos _)
          have hEq :=
            eGrad_ou_eq (n := n) (f := f) hf_smooth2 hf_range hf_eGrad_bdd' ht x i
          calc
            |eGrad (ornsteinUhlenbeckEuc n t f) x i|
                = |Real.exp (-t) * ornsteinUhlenbeck' n t gi x.ofLp| := by
                    simp [gi, hEq]
            _ = Real.exp (-t) * |ornsteinUhlenbeck' n t gi x.ofLp| := by
                    simp [abs_mul, abs_of_nonneg hρ_nn]
            _ ≤ Real.exp (-t) * M := by gcongr
        -- Now deduce the L2 bound.
        unfold eGradNorm
        have hterm : ∀ i : Fin n, (eGrad (ornsteinUhlenbeckEuc n t f) x i) ^ 2 ≤ (Real.exp (-t) * M) ^ 2 := by
          intro i
          have hi := h_each i
          have hnm : 0 ≤ Real.exp (-t) * M := mul_nonneg (le_of_lt (Real.exp_pos _)) hM
          have hi' : |eGrad (ornsteinUhlenbeckEuc n t f) x i| ^ 2 ≤ (Real.exp (-t) * M) ^ 2 := by
            simpa [pow_two] using (mul_le_mul hi hi (abs_nonneg _) hnm)
          simpa [pow_two, sq_abs] using hi'
        have hsum :
            ∑ i : Fin n, (eGrad (ornsteinUhlenbeckEuc n t f) x i) ^ 2 ≤ n * (Real.exp (-t) * M) ^ 2 := by
          calc
            ∑ i : Fin n, (eGrad (ornsteinUhlenbeckEuc n t f) x i) ^ 2
                ≤ ∑ _ : Fin n, (Real.exp (-t) * M) ^ 2 := Finset.sum_le_sum (fun i _ => hterm i)
            _ = n * (Real.exp (-t) * M) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        have hsum' := Real.sqrt_le_sqrt hsum
        have hn : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
        have hnm : 0 ≤ Real.exp (-t) * M := mul_nonneg (le_of_lt (Real.exp_pos _)) hM
        have hrewrite :
            Real.sqrt (n * (Real.exp (-t) * M) ^ 2) = Real.sqrt n * (Real.exp (-t) * M) := by
          calc
            Real.sqrt (n * (Real.exp (-t) * M) ^ 2)
                = Real.sqrt (n : ℝ) * Real.sqrt ((Real.exp (-t) * M) ^ 2) := by
                    simp [Real.sqrt_mul, hn]
            _ = Real.sqrt n * |Real.exp (-t) * M| := by simp [Real.sqrt_sq_eq_abs]
            _ = Real.sqrt n * (Real.exp (-t) * M) := by simp [abs_of_nonneg hnm]
        have : Real.sqrt (∑ i : Fin n, (eGrad (ornsteinUhlenbeckEuc n t f) x i) ^ 2) ≤
            Real.sqrt n * (Real.exp (-t) * M) :=
          le_trans hsum' (le_of_eq hrewrite)
        simpa [mul_assoc, mul_left_comm, mul_comm, pow_two] using this
      have hExp : Filter.Tendsto (fun t : ℝ => Real.sqrt n * M * Real.exp (-t)) Filter.atTop (nhds 0) := by
        have hexp : Filter.Tendsto (fun t : ℝ => Real.exp (-t)) Filter.atTop (nhds (0 : ℝ)) := by
          simpa using Real.tendsto_exp_neg_atTop_nhds_zero
        -- multiply by constants
        simpa [mul_assoc] using (tendsto_const_nhds.mul (tendsto_const_nhds.mul hexp))
      exact squeeze_zero' hnonneg hupper hExp
    have hI2 : Filter.Tendsto (fun t => (gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x)) ^ 2)
        Filter.atTop (nhds ((gaussianIsoProfile (∫ x, f x ∂μ)) ^ 2)) := by
      simpa [pow_two] using hI_tend.mul hI_tend
    have hG2 : Filter.Tendsto (fun t => (eGradNorm (ornsteinUhlenbeckEuc n t f) x) ^ 2)
        Filter.atTop (nhds ((0 : ℝ) ^ 2)) := by
      simpa [pow_two] using hgrad_tend.mul hgrad_tend
    have hsum :
        Filter.Tendsto (fun t =>
            (gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x)) ^ 2 +
              (eGradNorm (ornsteinUhlenbeckEuc n t f) x) ^ 2)
          Filter.atTop (nhds ((gaussianIsoProfile (∫ x, f x ∂μ)) ^ 2 + (0 : ℝ) ^ 2)) :=
      hI2.add hG2
    have := (Real.continuous_sqrt.tendsto _).comp hsum
    have hI0 : 0 ≤ gaussianIsoProfile (∫ x, f x ∂μ) := gaussianIsoProfile_nonneg _
    simpa [Function.comp_def, F, pow_two, Real.sqrt_mul_self_eq_abs, abs_of_nonneg hI0] using this
  have hconv :=
    MeasureTheory.tendsto_integral_filter_of_norm_le_const (μ := μ) (F := F)
      (f := fun _ => gaussianIsoProfile (∫ x, f x ∂μ)) hmeas hbound hlim
  change Filter.Tendsto (fun t => ∫ x, F t x ∂μ) Filter.atTop
    (nhds (gaussianIsoProfile (∫ x, f x ∂μ)))
  simpa using hconv

private lemma bobkovSemigroupFunctional_tendsto_nhdsWithin_zero_of_bounded_eGrad {n : ℕ}
    (f : GaussianSpaceEuc n → ℝ)
    (hData : BobkovDifferentiationData f)
    (hf_eGrad_bdd : HasBoundedEGrad (n := n) f) :
    Filter.Tendsto (bobkovSemigroupFunctionalEuc (n := n) f) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((bobkovSemigroupFunctionalEuc (n := n) f) 0)) := by
  classical
  have hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := hData.range01
  have hf_interior : ∀ x, 0 < f x ∧ f x < 1 := hData.interior
  have hf_smooth : ContDiff ℝ 5 f := hData.smooth
  let μ := gaussianMeasureEuc n
  have : MeasureTheory.IsProbabilityMeasure μ := by
    simpa [μ, gaussianMeasureEuc_eq_map] using
      (inferInstance :
        MeasureTheory.IsProbabilityMeasure ((coordinateGaussian n).map (euclideanToCoord n)))
  have : MeasureTheory.IsFiniteMeasure μ := by infer_instance
  rcases hf_eGrad_bdd with ⟨M, hM, hMbdd⟩
  have hf_eGrad_bdd' : HasBoundedEGrad (n := n) f := ⟨M, hM, hMbdd⟩
  let F : ℝ → GaussianSpaceEuc n → ℝ := fun t x =>
    Real.sqrt ((gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x)) ^ 2 +
      (eGradNorm (ornsteinUhlenbeckEuc n t f) x) ^ 2)
  have hmeas : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), MeasureTheory.AEStronglyMeasurable (F t) μ := by
    have htpos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t := by
      simpa [Set.mem_Ioi] using
        (show ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioi 0 from eventually_mem_nhdsWithin)
    filter_upwards [htpos] with t ht
    have hf_smooth2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
    have hf_meas : Measurable f := hf_smooth.continuous.measurable
    let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
    have hg_meas : Measurable g := hf_meas.comp (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable
    have hPtg_meas : Measurable (ornsteinUhlenbeck' n t g) := by
      change Measurable (gaussianNoiseOp n (Real.exp (-t)) g)
      exact (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t)) g hg_meas).measurable
    have hPt_meas : Measurable (ornsteinUhlenbeckEuc n t f) := by
      change Measurable
        ((ornsteinUhlenbeck' n t fun y : Fin n → ℝ => f (WithLp.toLp 2 y)) ∘
          WithLp.ofLp)
      exact hPtg_meas.comp (WithLp.measurable_ofLp 2 (Fin n → ℝ))
    have hI_meas : Measurable fun x => gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x) :=
      measurable_gaussianIsoProfile.comp hPt_meas
    have heGrad_meas : ∀ i : Fin n, Measurable fun x : GaussianSpaceEuc n => eGrad (ornsteinUhlenbeckEuc n t f) x i := by
      intro i
      let gi : (Fin n → ℝ) → ℝ := fun y : Fin n → ℝ =>
        gradient' (fun z : Fin n → ℝ => f (WithLp.toLp 2 z)) y i
      have hgi_meas : Measurable gi := by
        have hg_smooth : ContDiff ℝ 2 (fun z : Fin n → ℝ => f (WithLp.toLp 2 z)) :=
          hf_smooth2.comp PiLp.contDiff_toLp
        exact (contDiff_one_gradient_component (n := n)
          (f := fun z : Fin n → ℝ => f (WithLp.toLp 2 z)) i hg_smooth).continuous.measurable
      have hPtgi_meas : Measurable (ornsteinUhlenbeck' n t gi) := by
        change Measurable (gaussianNoiseOp n (Real.exp (-t)) gi)
        exact (stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t)) gi hgi_meas).measurable
      have hPtgi_meas' : Measurable fun x : GaussianSpaceEuc n => ornsteinUhlenbeck' n t gi x.ofLp :=
        hPtgi_meas.comp (WithLp.measurable_ofLp 2 (Fin n → ℝ))
      have hEq := eGrad_ou_eq (n := n) (f := f) hf_smooth2 hf_range hf_eGrad_bdd' ht
      rw [show (fun x => eGrad (ornsteinUhlenbeckEuc n t f) x i) =
          fun x => Real.exp (-t) * ornsteinUhlenbeck' n t gi x.ofLp by
        funext x
        exact hEq x i]
      change Measurable
        ((fun _ : GaussianSpaceEuc n => Real.exp (-t)) *
          fun x => ornsteinUhlenbeck' n t gi x.ofLp)
      exact measurable_const.mul hPtgi_meas'
    have hgradNorm_meas : Measurable fun x : GaussianSpaceEuc n => eGradNorm (ornsteinUhlenbeckEuc n t f) x := by
      unfold eGradNorm
      have hsum : Measurable fun x : GaussianSpaceEuc n =>
          ∑ i : Fin n, (eGrad (ornsteinUhlenbeckEuc n t f) x i) ^ 2 := by
        simpa using (Finset.measurable_fun_sum (s := (Finset.univ : Finset (Fin n)))
          (f := fun i x => (eGrad (ornsteinUhlenbeckEuc n t f) x i) ^ 2)
          (fun i _ => (heGrad_meas i).pow_const 2))
      exact continuous_sqrt.measurable.comp hsum
    have hsum_meas : Measurable fun x =>
        (gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x)) ^ 2 +
          (eGradNorm (ornsteinUhlenbeckEuc n t f) x) ^ 2 :=
      (hI_meas.pow_const 2).add (hgradNorm_meas.pow_const 2)
    exact (continuous_sqrt.measurable.comp hsum_meas).aestronglyMeasurable
  have hbound : ∃ C, ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (∀ᵐ x ∂μ, ‖F t x‖ ≤ C) := by
    refine ⟨Real.sqrt (1 + (Real.sqrt n * M) ^ 2), ?_⟩
    have htpos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t := by
      simpa [Set.mem_Ioi] using
        (show ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioi 0 from eventually_mem_nhdsWithin)
    filter_upwards [htpos] with t ht
    refine Filter.Eventually.of_forall ?_
    intro x
    have hI : |gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x)| ≤ 1 :=
      gaussianIsoProfile_abs_le_one
    have h_each : ∀ i : Fin n, |eGrad (ornsteinUhlenbeckEuc n t f) x i| ≤ M := by
      intro i
      have hf_smooth2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
      let gi : (Fin n → ℝ) → ℝ := fun y : Fin n → ℝ =>
        gradient' (fun z : Fin n → ℝ => f (WithLp.toLp 2 z)) y i
      have hgi_bdd : ∀ y, |gi y| ≤ M := by
        intro y
        simpa [gi, eGrad] using (hMbdd i (WithLp.toLp 2 y))
      have hPt_bdd : |ornsteinUhlenbeck' n t gi x.ofLp| ≤ M :=
        abs_ornsteinUhlenbeck'_le (n := n) (t := t) (f := gi) (x := x.ofLp) hM hgi_bdd
      have hρ_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hρ_nn : 0 ≤ Real.exp (-t) := le_of_lt (Real.exp_pos _)
      have hEq := eGrad_ou_eq (n := n) (f := f) hf_smooth2 hf_range hf_eGrad_bdd' ht x i
      have : |Real.exp (-t) * ornsteinUhlenbeck' n t gi x.ofLp| ≤ M := by
        calc
          |Real.exp (-t) * ornsteinUhlenbeck' n t gi x.ofLp|
              = Real.exp (-t) * |ornsteinUhlenbeck' n t gi x.ofLp| := by
                  simp [abs_mul, abs_of_nonneg hρ_nn]
          _ ≤ Real.exp (-t) * M := by gcongr
          _ ≤ 1 * M := by gcongr
          _ = M := by ring
      simpa [gi, hEq, mul_assoc] using this
    have hgrad_le : eGradNorm (ornsteinUhlenbeckEuc n t f) x ≤ Real.sqrt n * M := by
      unfold eGradNorm
      have hsum :
          ∑ i : Fin n, (eGrad (ornsteinUhlenbeckEuc n t f) x i) ^ 2 ≤ n * M ^ 2 := by
        have hterm : ∀ i : Fin n, (eGrad (ornsteinUhlenbeckEuc n t f) x i) ^ 2 ≤ M ^ 2 := by
          intro i
          have hi := h_each i
          have hi' : |eGrad (ornsteinUhlenbeckEuc n t f) x i| ^ 2 ≤ M ^ 2 := by
            simpa [pow_two] using (mul_le_mul hi hi (abs_nonneg _) hM)
          simpa [pow_two, sq_abs] using hi'
        calc
          ∑ i : Fin n, (eGrad (ornsteinUhlenbeckEuc n t f) x i) ^ 2
              ≤ ∑ _ : Fin n, M ^ 2 := Finset.sum_le_sum (fun i _ => hterm i)
          _ = n * M ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      have hsqrt : Real.sqrt (∑ i : Fin n, (eGrad (ornsteinUhlenbeckEuc n t f) x i) ^ 2) ≤
          Real.sqrt (n * M ^ 2) :=
        Real.sqrt_le_sqrt hsum
      have hn : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
      have hM2 : 0 ≤ (M ^ 2 : ℝ) := sq_nonneg M
      have hrewrite : Real.sqrt (n * M ^ 2) = Real.sqrt n * M := by
        have hM' : Real.sqrt (M ^ 2) = M := by
          simpa [abs_of_nonneg hM] using (Real.sqrt_sq_eq_abs M)
        calc
          Real.sqrt (n * M ^ 2) = Real.sqrt (n : ℝ) * Real.sqrt (M ^ 2) := by
            simp [Real.sqrt_mul, hn]
          _ = Real.sqrt n * M := by simp [hM']
      exact le_trans hsqrt (le_of_eq hrewrite)
    have hI_sq : (gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x)) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x) :=
        gaussianIsoProfile_nonneg _
      have habs : |gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x)| =
          gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x) := by
        simp [abs_of_nonneg h0]
      have : gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x) ≤ 1 := by simpa [habs] using hI
      nlinarith
    have hgrad_sq : (eGradNorm (ornsteinUhlenbeckEuc n t f) x) ^ 2 ≤ (Real.sqrt n * M) ^ 2 := by
      have hnn : 0 ≤ eGradNorm (ornsteinUhlenbeckEuc n t f) x := by simp [eGradNorm]
      have hrhs : 0 ≤ Real.sqrt n * M := mul_nonneg (Real.sqrt_nonneg _) hM
      simpa [pow_two] using (mul_le_mul hgrad_le hgrad_le hnn hrhs)
    have hsum : (gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x)) ^ 2 +
        (eGradNorm (ornsteinUhlenbeckEuc n t f) x) ^ 2 ≤ 1 + (Real.sqrt n * M) ^ 2 := by
      linarith [hI_sq, hgrad_sq]
    have := Real.sqrt_le_sqrt hsum
    simpa [F, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using this
  have hlim : ∀ᵐ x ∂μ, Filter.Tendsto (fun t => F t x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (F 0 x)) := by
    refine ae_of_all _ ?_
    intro x
    let g : (Fin n → ℝ) → ℝ := fun y => f (WithLp.toLp 2 y)
    have hg_cont : Continuous g :=
      hf_smooth.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ))
    have hg_bdd : ∃ B, ∀ y, |g y| ≤ B := by
      refine ⟨1, fun y => ?_⟩
      have hy := hf_range (WithLp.toLp 2 y)
      simpa [g, abs_of_nonneg hy.1] using hy.2
    have hPt :
        Filter.Tendsto (fun t => ornsteinUhlenbeckEuc n t f x)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (f x)) := by
      simpa [ornsteinUhlenbeckEuc, g] using
        ornsteinUhlenbeck'_tendsto_at_zero_of_bdd_cont (n := n) g hg_cont hg_bdd x.ofLp
    have hf_smooth2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
    have hgrad_comp : ∀ i : Fin n,
        Filter.Tendsto (fun t => eGrad (ornsteinUhlenbeckEuc n t f) x i)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (eGrad f x i)) := by
      intro i
      let gi : (Fin n → ℝ) → ℝ := fun y : Fin n → ℝ =>
        gradient' (fun z : Fin n → ℝ => f (WithLp.toLp 2 z)) y i
      have hgi_cont : Continuous gi :=
        (contDiff_one_gradient_component (n := n)
          (f := fun z : Fin n → ℝ => f (WithLp.toLp 2 z)) i
          (hf_smooth2.comp PiLp.contDiff_toLp)).continuous
      have hgi_bdd : ∃ B, ∀ y, |gi y| ≤ B := by
        refine ⟨M, fun y => ?_⟩
        simpa [gi, eGrad] using (hMbdd i (WithLp.toLp 2 y))
      have hPtgi :
          Filter.Tendsto (fun t => ornsteinUhlenbeck' n t gi x.ofLp)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (gi x.ofLp)) :=
        ornsteinUhlenbeck'_tendsto_at_zero_of_bdd_cont (n := n) gi hgi_cont hgi_bdd x.ofLp
      have hρ :
          Filter.Tendsto (fun t : ℝ => Real.exp (-t))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 : ℝ)) := by
        have hρ0 : Filter.Tendsto (fun t : ℝ => Real.exp (-t)) (nhds (0 : ℝ)) (nhds (1 : ℝ)) := by
          simpa [Function.comp_def] using
            (Real.continuous_exp.tendsto (0 : ℝ)).comp
              (by simpa using (continuous_neg.tendsto (0 : ℝ)))
        exact hρ0.mono_left nhdsWithin_le_nhds
      have htpos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t := by
        simpa [Set.mem_Ioi] using
          (show ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioi 0 from eventually_mem_nhdsWithin)
      have hEq_event :
          ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
            eGrad (ornsteinUhlenbeckEuc n t f) x i =
              Real.exp (-t) * ornsteinUhlenbeck' n t gi x.ofLp := by
        filter_upwards [htpos] with t ht
        simpa [gi] using eGrad_ou_eq (n := n) (f := f) hf_smooth2 hf_range hf_eGrad_bdd' ht x i
      have hmain :
          Filter.Tendsto (fun t => Real.exp (-t) * ornsteinUhlenbeck' n t gi x.ofLp)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (eGrad f x i)) := by
        have hmain0 :
            Filter.Tendsto (fun t => Real.exp (-t) * ornsteinUhlenbeck' n t gi x.ofLp)
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 * gi x.ofLp)) :=
          hρ.mul hPtgi
        simpa [gi, eGrad] using hmain0
      exact Filter.Tendsto.congr' (hEq_event.mono (fun _ ht => ht.symm)) hmain
    have hgradNorm :
        Filter.Tendsto (fun t => eGradNorm (ornsteinUhlenbeckEuc n t f) x)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (eGradNorm f x)) := by
      have hsum :
          Filter.Tendsto
            (fun t => ∑ i : Fin n, (eGrad (ornsteinUhlenbeckEuc n t f) x i) ^ 2)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ i : Fin n, (eGrad f x i) ^ 2)) := by
        classical
        -- Finite sum: induction over `Finset.univ`.
        have hsum' :
            Filter.Tendsto
              (fun t =>
                Finset.sum (Finset.univ : Finset (Fin n))
                  (fun i => (eGrad (ornsteinUhlenbeckEuc n t f) x i) ^ 2))
              (nhdsWithin 0 (Set.Ioi 0))
              (nhds
                (Finset.sum (Finset.univ : Finset (Fin n))
                  (fun i => (eGrad f x i) ^ 2))) := by
          refine Finset.induction_on (s := (Finset.univ : Finset (Fin n))) ?_ ?_
          · simp
          · intro a s ha hs
            have ha_tend :
                Filter.Tendsto (fun t => (eGrad (ornsteinUhlenbeckEuc n t f) x a) ^ 2)
                  (nhdsWithin 0 (Set.Ioi 0)) (nhds ((eGrad f x a) ^ 2)) := by
              -- `u ↦ u^2` is continuous; use `mul` and `pow_two`.
              simpa [pow_two] using (hgrad_comp a).mul (hgrad_comp a)
            simpa [Finset.sum_insert ha] using ha_tend.add hs
        simpa using hsum'
      have := (Real.continuous_sqrt.tendsto _).comp hsum
      simpa [Function.comp_def, eGradNorm] using this
    have hI_cont : ContinuousAt gaussianIsoProfile (f x) := by
      have hx : f x ∈ Set.Ioo (0 : ℝ) 1 := ⟨(hf_interior x).1, (hf_interior x).2⟩
      exact (gaussianIsoProfile_hasDerivAt hx).continuousAt
    have hI_tend :
        Filter.Tendsto (fun t => gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (gaussianIsoProfile (f x))) :=
      hI_cont.tendsto.comp hPt
    have hI2 :
        Filter.Tendsto (fun t => (gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x)) ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((gaussianIsoProfile (f x)) ^ 2)) := by
      simpa [pow_two] using hI_tend.mul hI_tend
    have hG2 :
        Filter.Tendsto (fun t => (eGradNorm (ornsteinUhlenbeckEuc n t f) x) ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((eGradNorm f x) ^ 2)) := by
      simpa [pow_two] using hgradNorm.mul hgradNorm
    have hsum :
        Filter.Tendsto (fun t =>
            (gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x)) ^ 2 +
              (eGradNorm (ornsteinUhlenbeckEuc n t f) x) ^ 2)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((gaussianIsoProfile (f x)) ^ 2 + (eGradNorm f x) ^ 2)) :=
      hI2.add hG2
    have := (Real.continuous_sqrt.tendsto _).comp hsum
    simpa [Function.comp_def, F, ornsteinUhlenbeckEuc_zero] using this
  have hconv :=
    MeasureTheory.tendsto_integral_filter_of_norm_le_const (μ := μ) (F := F) (f := F 0)
      hmeas hbound hlim
  change Filter.Tendsto (fun t => ∫ x, F t x ∂μ) (nhdsWithin 0 (Set.Ioi 0))
    (nhds (∫ x, F 0 x ∂μ))
  exact hconv

/-- **Bobkov's functional inequality** for smooth `f`:
`I(E f) ≤ E √(I(f)² + |∇f|²)`, where `I = gaussianIsoProfile` and the expectations are under
the standard Gaussian measure, for `f` satisfying `BobkovHardAnalysisData f` (uniform interior
bounds, `C⁵` smoothness, polynomial growth of derivatives) and `HasBoundedEGrad f`. -/
theorem bobkov_functional_inequality_smooth_unconditional {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hData : BobkovHardAnalysisData f)
    (hf_eGrad_bdd : HasBoundedEGrad (n := n) f) :
    gaussianIsoProfile (∫ x, f x ∂gaussianMeasureEuc n) ≤
      ∫ x, Real.sqrt ((gaussianIsoProfile (f x))^2 + (eGradNorm f x)^2) ∂gaussianMeasureEuc n := by
  let hDiff : BobkovDifferentiationData f := hData.differentiation
  set F : ℝ → ℝ := bobkovSemigroupFunctionalEuc (n := n) f
  have hanti :
      AntitoneOn F (Set.Ioi 0) :=
    bobkovSemigroupFunctional_antitone_of_iteratedFDeriv (n := n) (f := f)
      hData
  have hlim0 :
      Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds (F 0)) := by
    simpa [F] using
      bobkovSemigroupFunctional_tendsto_nhdsWithin_zero_of_bounded_eGrad (n := n) (f := f)
        hDiff hf_eGrad_bdd
  have hlimInf :
      Filter.Tendsto F Filter.atTop (nhds (gaussianIsoProfile (∫ x, f x ∂gaussianMeasureEuc n))) := by
    simpa [F] using
      bobkovSemigroupFunctional_tendsto_atTop_of_bounded_eGrad (n := n) (f := f)
        hDiff hf_eGrad_bdd
  have h :=
    bobkov_functional_inequality_smooth (n := n) (f := f)
      (by simpa [F] using hanti)
      (by simpa [F] using hlimInf)
      (by simpa [F] using hlim0)
  simpa [F, bobkovSemigroupFunctionalEuc, bobkovOUFunctionalIntegrandEuc,
    bobkovFunctionalIntegrandEuc, bobkovRadicandEuc, ornsteinUhlenbeckEuc_zero] using h

end Gaussian
