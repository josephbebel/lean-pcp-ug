import Gaussian.Isoperimetry.Bobkov.Domination
import Gaussian.Isoperimetry.Bobkov.FunctionalDerivative
import Gaussian.BakryLedoux.CoefficientPointwise
import Gaussian.BakryLedoux.CoefficientIntegrated
import Gaussian.BakryLedoux.CoefficientRegularity
import Gaussian.Isoperimetry.Bobkov.Hypotheses
import Gaussian.CDF.Measurability
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n : ℕ}

/-!
# Measurability and domination for the Bobkov functional

`bobkov_functional_deriv_eq_velocity_integral` (in
`Gaussian.Isoperimetry.Bobkov.FunctionalDerivative`) computes the derivative of the Bobkov
semigroup functional `F(t) = ∫ sqrt(I(P_t f)² + ‖∇P_t f‖²) dγ` under three technical
hypotheses:

- `hG_meas`   : local a.e. strong measurability of the integrand
- `hG'_meas`  : a.e. strong measurability of the time-derivative integrand
- `h_bound`   : a uniform-in-time local domination on a time ball

This file derives the two measurability hypotheses from smoothness and growth of `f`
(`BobkovDifferentiationData`), and the domination from a polynomial bound on the weighted
velocity `bobkovVelocityWeightEuc f s` for `s` near `t`, giving
`bobkov_functional_deriv_eq_velocity_integral_of_polyBound` and
`bobkov_functional_hasDerivAt_velocity_integral_of_polyBound`.
-/

/-- The Gaussian isoperimetric profile `I(u) = φ(Φ⁻¹(u))` on `(0, 1)`, extended by `0`, is
measurable. -/
lemma measurable_gaussianIsoProfile : Measurable gaussianIsoProfile := by
  classical
  unfold gaussianIsoProfile
  refine Measurable.ite ?_ ?_ measurable_const
  · -- measurability of the predicate `0 < u ∧ u < 1`
    have h0 : MeasurableSet (Set.Ioi (0 : ℝ)) := measurableSet_Ioi
    have h1 : MeasurableSet (Set.Iio (1 : ℝ)) := measurableSet_Iio
    have : {u : ℝ | 0 < u ∧ u < 1} = Set.Ioi (0 : ℝ) ∩ Set.Iio (1 : ℝ) := by
      ext u
      simp [Set.mem_Ioi, Set.mem_Iio]
    rw [this]
    exact h0.inter h1
  · -- measurability of `u ↦ stdNormalPDF (stdNormalQuantile u)`
    have hPdf : Continuous stdNormalPDF := by
      unfold stdNormalPDF
      continuity
    exact hPdf.measurable.comp measurable_stdNormalQuantile

/-- For `f` satisfying `BobkovDifferentiationData`, the weighted velocity
`bobkovVelocityWeightEuc f t` (Bobkov velocity times Bobkov weight of `P_t f`) is a.e. strongly
measurable for the Gaussian measure, at every time `t`. -/
lemma aestronglyMeasurable_bobkovVelocityWeight {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hData : BobkovDifferentiationData f)
    (t : ℝ) :
    AEStronglyMeasurable (bobkovVelocityWeightEuc f t) (gaussianMeasureEuc n) := by
  classical
  have hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := hData.range01
  have hf_smooth : ContDiff ℝ 5 f := hData.smooth
  have hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖ ^ m) :=
    hData.grad_growth
  have hf_hess_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j y, ‖eGrad (fun z => eGrad f z i) y j‖ ≤ C * (1 + ‖y.ofLp‖ ^ m) :=
    hData.hess_growth
  have hf_third_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j k y,
          ‖eGrad (fun z => eGrad (fun w => eGrad f w i) z j) y k‖ ≤
            C * (1 + ‖y.ofLp‖ ^ m) :=
    hData.third_growth
  have hf_fourth_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j k l y,
          ‖eGrad (fun z => eGrad (fun w => eGrad (fun v => eGrad f v i) w j) z k) y l‖ ≤
            C * (1 + ‖y.ofLp‖ ^ m) :=
    hData.fourth_growth
  -- Smoothness of `u := P_t f` in x, hence measurability of all derived quantities.
  have hu_smooth : ContDiff ℝ 4 (ornsteinUhlenbeckEuc n t f) :=
    ornsteinUhlenbeckEuc_contDiff_higher (n := n) f hf_smooth hf_grad_growth
      (hf_hess_growth := hf_hess_growth) (hf_third_growth := hf_third_growth)
      (hf_fourth_growth := hf_fourth_growth) (hf_growth := by
        -- `hf_range` gives a trivial polynomial growth bound for `f`.
        refine ⟨1, 0, by norm_num, by norm_num, fun x => ?_⟩
        have hx := hf_range x
        have h_abs : |f x| ≤ 1 := by
          simpa [abs_of_nonneg hx.1] using hx.2
        simpa [Real.rpow_zero] using (show |f x| ≤ (1 : ℝ) + 1 from le_trans h_abs (by linarith)) )
      t
  have hu_meas : Measurable (ornsteinUhlenbeckEuc n t f) := hu_smooth.continuous.measurable
  have hu2 : ContDiff ℝ 2 (ornsteinUhlenbeckEuc n t f) := hu_smooth.of_le (by norm_num)
  have hu3 : ContDiff ℝ 3 (ornsteinUhlenbeckEuc n t f) := hu_smooth.of_le (by norm_num)
  have hLu0 : ContDiff ℝ (0 : ℕ∞) (fun x => ouGeneratorEuc (ornsteinUhlenbeckEuc n t f) x) :=
    ouGeneratorEuc_contDiff (k := (0 : ℕ∞)) (ornsteinUhlenbeckEuc n t f) (by simpa using hu2)
  have hLu1 : ContDiff ℝ (1 : ℕ∞) (fun x => ouGeneratorEuc (ornsteinUhlenbeckEuc n t f) x) :=
    ouGeneratorEuc_contDiff (k := (1 : ℕ∞)) (ornsteinUhlenbeckEuc n t f) (by
      norm_num
      exact hu3)
  have hLu_meas : Measurable (fun x => ouGeneratorEuc (ornsteinUhlenbeckEuc n t f) x) :=
    hLu0.continuous.measurable
  have heGrad_u_meas : ∀ i : Fin n, Measurable fun x => eGrad (ornsteinUhlenbeckEuc n t f) x i := by
    intro i
    have hcd : ContDiff ℝ (0 : ℕ∞) (fun x => eGrad (ornsteinUhlenbeckEuc n t f) x i) := by
      simpa using eGrad_contDiff (n := n) (f := ornsteinUhlenbeckEuc n t f)
        (m := (0 : ℕ∞)) (by simpa using hu2.of_le (by norm_num)) i
    exact hcd.continuous.measurable
  have heGrad_Lu_meas : ∀ i : Fin n, Measurable fun x =>
      eGrad (fun y => ouGeneratorEuc (ornsteinUhlenbeckEuc n t f) y) x i := by
    intro i
    have hcd : ContDiff ℝ (0 : ℕ∞) (fun x =>
        eGrad (fun y => ouGeneratorEuc (ornsteinUhlenbeckEuc n t f) y) x i) := by
      simpa using eGrad_contDiff (n := n) (f := fun y => ouGeneratorEuc (ornsteinUhlenbeckEuc n t f) y)
        (m := (0 : ℕ∞)) (by simpa using hLu1) i
    exact hcd.continuous.measurable
  have hI_meas : Measurable fun x =>
      gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x) :=
    measurable_gaussianIsoProfile.comp hu_meas
  have hq_meas : Measurable fun x =>
      stdNormalQuantile (ornsteinUhlenbeckEuc n t f x) :=
    measurable_stdNormalQuantile.comp hu_meas
  have hgradNorm_meas : Measurable fun x =>
      eGradNorm (ornsteinUhlenbeckEuc n t f) x := by
    unfold eGradNorm
    have hsum : Measurable fun x =>
        ∑ i : Fin n, (eGrad (ornsteinUhlenbeckEuc n t f) x i) ^ 2 := by
      simpa using (Finset.measurable_fun_sum (s := (Finset.univ : Finset (Fin n)))
        (f := fun i x => (eGrad (ornsteinUhlenbeckEuc n t f) x i) ^ 2)
        (fun i _ => (heGrad_u_meas i).pow_const 2))
    exact continuous_sqrt.measurable.comp hsum
  have h_vel_meas : Measurable fun x => bobkovVelocity f t x := by
    have hterm1 :
        Measurable fun x =>
          gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x) *
              (-stdNormalQuantile (ornsteinUhlenbeckEuc n t f x)) *
            ouGeneratorEuc (ornsteinUhlenbeckEuc n t f) x :=
      (hI_meas.mul hq_meas.neg).mul hLu_meas
    have hsum :
        Measurable fun x =>
          ∑ i : Fin n, eGrad (ornsteinUhlenbeckEuc n t f) x i *
            eGrad (fun y => ouGeneratorEuc (ornsteinUhlenbeckEuc n t f) y) x i := by
      simpa using (Finset.measurable_fun_sum (s := (Finset.univ : Finset (Fin n)))
        (f := fun i x =>
          eGrad (ornsteinUhlenbeckEuc n t f) x i *
            eGrad (fun y => ouGeneratorEuc (ornsteinUhlenbeckEuc n t f) y) x i)
        (fun i _ => (heGrad_u_meas i).mul (heGrad_Lu_meas i)))
    unfold bobkovVelocity
    convert hterm1.add hsum using 1
  have h_weight_meas : Measurable (bobkovWeightEuc (ornsteinUhlenbeckEuc n t f)) := by
    let inside : GaussianSpaceEuc n → ℝ := fun x =>
      (gaussianIsoProfile (ornsteinUhlenbeckEuc n t f x)) ^ 2 +
        (eGradNorm (ornsteinUhlenbeckEuc n t f) x) ^ 2
    have h_inside_meas : Measurable inside :=
      (hI_meas.pow_const 2).add (hgradNorm_meas.pow_const 2)
    have hcond :
        MeasurableSet {x | inside x > 0} := by
      simpa [inside, Set.preimage, Set.mem_Ioi] using (h_inside_meas measurableSet_Ioi)
    have hthen : Measurable fun x =>
        1 / Real.sqrt (inside x) := by
      exact (measurable_const.div (continuous_sqrt.measurable.comp h_inside_meas))
    let dec : DecidablePred (fun x : GaussianSpaceEuc n => inside x > 0) :=
      fun x => (inferInstance : Decidable (inside x > 0))
    have hite :
        Measurable fun x => if inside x > 0 then 1 / Real.sqrt (inside x) else 0 := by
      -- Provide the (implicit, non-typeclass) decidability argument explicitly.
      exact
        (@Measurable.ite (GaussianSpaceEuc n) ℝ
          (inferInstance : MeasurableSpace (GaussianSpaceEuc n))
          (inferInstance : MeasurableSpace ℝ)
          (f := fun x => 1 / Real.sqrt (inside x)) (g := fun _ => (0 : ℝ))
          (p := fun x : GaussianSpaceEuc n => inside x > 0)
          dec hcond hthen measurable_const)
    change Measurable (fun x => if inside x > 0 then 1 / Real.sqrt (inside x) else 0)
    exact hite
  change AEStronglyMeasurable
    (fun x => bobkovVelocity f t x * bobkovWeightEuc (ornsteinUhlenbeckEuc n t f) x)
    (gaussianMeasureEuc n)
  exact (h_vel_meas.mul h_weight_meas).aestronglyMeasurable

/-- Derivative of the Bobkov semigroup functional `F = bobkovSemigroupFunctionalEuc f` at
`t > 0`: if `‖bobkovVelocityWeightEuc f s x‖ ≤ C (1 + ‖x‖^m)` for all `x` and all
`s ∈ ball t (t/2)`, then `F'(t) = ∫ bobkovVelocity f t x · w_t(x) dγ(x)`, where
`w_t = 1 / sqrt(I(P_t f)² + ‖∇P_t f‖²)` (and `0` where the radicand vanishes). -/
lemma bobkov_functional_deriv_eq_velocity_integral_of_polyBound {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hData : BobkovDifferentiationData f)
    (t : ℝ) (ht : 0 < t)
    (C m : ℝ) (hC : 0 < C) (hm : 0 ≤ m)
    (h_poly :
      ∀ x : GaussianSpaceEuc n, ∀ s ∈ Metric.ball t (t / 2),
        ‖bobkovVelocityWeightEuc f s x‖ ≤ C * (1 + ‖x.ofLp‖ ^ m)) :
    let F : ℝ → ℝ := bobkovSemigroupFunctionalEuc (n := n) f
    deriv F t =
      ∫ x,
        bobkovVelocity f t x *
          (let u := ornsteinUhlenbeckEuc n t f
           let I := gaussianIsoProfile (u x)
           let gradNorm := eGradNorm u x
           if I^2 + gradNorm^2 > 0 then 1 / Real.sqrt (I^2 + gradNorm^2) else 0)
        ∂gaussianMeasureEuc n := by
  classical
  intro F
  have hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := hData.range01
  have hf_interior : ∀ x, 0 < f x ∧ f x < 1 := hData.interior
  have hf_smooth : ContDiff ℝ 5 f := hData.smooth
  have hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖ ^ m) :=
    hData.grad_growth
  have hf_hess_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j y, ‖eGrad (fun z => eGrad f z i) y j‖ ≤ C * (1 + ‖y.ofLp‖ ^ m) :=
    hData.hess_growth
  have hf_third_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j k y,
          ‖eGrad (fun z => eGrad (fun w => eGrad f w i) z j) y k‖ ≤
            C * (1 + ‖y.ofLp‖ ^ m) :=
    hData.third_growth
  have hf_fourth_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j k l y,
          ‖eGrad (fun z => eGrad (fun w => eGrad (fun v => eGrad f v i) w j) z k) y l‖ ≤
            C * (1 + ‖y.ofLp‖ ^ m) :=
    hData.fourth_growth
  -- `hG_meas`: from integrability of the Bobkov integrand at times near `t`.
  have hG_meas :
      ∀ᶠ s in nhds t,
        AEStronglyMeasurable
          (fun x =>
            Real.sqrt ((gaussianIsoProfile (ornsteinUhlenbeckEuc n s f x))^2 +
              (eGradNorm (ornsteinUhlenbeckEuc n s f) x)^2))
          (gaussianMeasureEuc n) := by
    have hs_pos : ∀ᶠ s in nhds t, 0 < s := by
      change Set.Ioi (0 : ℝ) ∈ nhds t
      exact Ioi_mem_nhds ht
    filter_upwards [hs_pos] with s hs
    have hf2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
    exact (bobkovIntegrand_integrable (n := n) (f := f) hf2 hf_range hf_grad_growth s hs).aestronglyMeasurable
  -- `hG'_meas`: a.e. strong measurability of velocity × weight at time t.
  have hG'_meas :
      AEStronglyMeasurable (fun x =>
        bobkovVelocity f t x *
          (let u := ornsteinUhlenbeckEuc n t f
           let I := gaussianIsoProfile (u x)
           let gradNorm := eGradNorm u x
           if I^2 + gradNorm^2 > 0 then 1 / Real.sqrt (I^2 + gradNorm^2) else 0))
        (gaussianMeasureEuc n) := by
    change AEStronglyMeasurable (bobkovVelocityWeightEuc f t) (gaussianMeasureEuc n)
    exact aestronglyMeasurable_bobkovVelocityWeight (n := n) f hData t
  -- `h_bound`: turn the local uniform polynomial bound into an integrable dominator.
  obtain ⟨bound, hbound_int, hbound_le⟩ :=
    bobkovVelocityWeight_bound_on_ball (n := n) (f := f) t ht C m hC hm h_poly
  have h_bound :
      ∃ bound : GaussianSpaceEuc n → ℝ,
        Integrable bound (gaussianMeasureEuc n) ∧
          (∀ᵐ x ∂gaussianMeasureEuc n, ∀ s ∈ Metric.ball t (t / 2),
            ‖bobkovVelocity f s x *
                (let u := ornsteinUhlenbeckEuc n s f
                 let I := gaussianIsoProfile (u x)
                 let gradNorm := eGradNorm u x
                 if I ^ 2 + gradNorm ^ 2 > 0 then 1 / Real.sqrt (I ^ 2 + gradNorm ^ 2) else 0)‖ ≤
              bound x) := by
    refine ⟨bound, hbound_int, ?_⟩
    filter_upwards [hbound_le] with x hx
    intro s hs
    change ‖bobkovVelocityWeightEuc f s x‖ ≤ bound x
    exact hx s hs
  simpa [F, bobkovSemigroupFunctionalEuc, bobkovOUFunctionalIntegrandEuc,
    bobkovFunctionalIntegrandEuc, bobkovRadicandEuc] using
    (bobkov_functional_deriv_eq_velocity_integral (n := n) (f := f) hData
        t ht hG_meas hG'_meas h_bound)

/-- The `HasDerivAt` form of `bobkov_functional_deriv_eq_velocity_integral_of_polyBound`: under
the same hypotheses, `F` has derivative `∫ bobkovVelocity f t x · w_t(x) dγ(x)` at `t`. -/
lemma bobkov_functional_hasDerivAt_velocity_integral_of_polyBound {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hData : BobkovDifferentiationData f)
    (t : ℝ) (ht : 0 < t)
    (C m : ℝ) (hC : 0 < C) (hm : 0 ≤ m)
    (h_poly :
      ∀ x : GaussianSpaceEuc n, ∀ s ∈ Metric.ball t (t / 2),
        ‖bobkovVelocityWeightEuc f s x‖ ≤ C * (1 + ‖x.ofLp‖ ^ m)) :
    let F : ℝ → ℝ := bobkovSemigroupFunctionalEuc (n := n) f
    HasDerivAt F
      (∫ x,
        bobkovVelocity f t x *
          (let u := ornsteinUhlenbeckEuc n t f
           let I := gaussianIsoProfile (u x)
           let gradNorm := eGradNorm u x
           if I^2 + gradNorm^2 > 0 then 1 / Real.sqrt (I^2 + gradNorm^2) else 0)
        ∂gaussianMeasureEuc n) t := by
  classical
  intro F
  have hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := hData.range01
  have hf_interior : ∀ x, 0 < f x ∧ f x < 1 := hData.interior
  have hf_smooth : ContDiff ℝ 5 f := hData.smooth
  have hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖ ^ m) :=
    hData.grad_growth
  have hf_hess_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j y, ‖eGrad (fun z => eGrad f z i) y j‖ ≤ C * (1 + ‖y.ofLp‖ ^ m) :=
    hData.hess_growth
  have hf_third_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j k y,
          ‖eGrad (fun z => eGrad (fun w => eGrad f w i) z j) y k‖ ≤
            C * (1 + ‖y.ofLp‖ ^ m) :=
    hData.third_growth
  have hf_fourth_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i j k l y,
          ‖eGrad (fun z => eGrad (fun w => eGrad (fun v => eGrad f v i) w j) z k) y l‖ ≤
            C * (1 + ‖y.ofLp‖ ^ m) :=
    hData.fourth_growth
  -- `hG_meas`: from integrability of the Bobkov integrand at times near `t`.
  have hG_meas :
      ∀ᶠ s in nhds t,
        AEStronglyMeasurable
          (fun x =>
            Real.sqrt ((gaussianIsoProfile (ornsteinUhlenbeckEuc n s f x))^2 +
              (eGradNorm (ornsteinUhlenbeckEuc n s f) x)^2))
          (gaussianMeasureEuc n) := by
    have hs_pos : ∀ᶠ s in nhds t, 0 < s := by
      change Set.Ioi (0 : ℝ) ∈ nhds t
      exact Ioi_mem_nhds ht
    filter_upwards [hs_pos] with s hs
    have hf2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
    exact (bobkovIntegrand_integrable (n := n) (f := f) hf2 hf_range hf_grad_growth s hs).aestronglyMeasurable
  -- `hG'_meas`: a.e. strong measurability of velocity × weight at time t.
  have hG'_meas :
      AEStronglyMeasurable (fun x =>
        bobkovVelocity f t x *
          (let u := ornsteinUhlenbeckEuc n t f
           let I := gaussianIsoProfile (u x)
           let gradNorm := eGradNorm u x
           if I^2 + gradNorm^2 > 0 then 1 / Real.sqrt (I^2 + gradNorm^2) else 0))
        (gaussianMeasureEuc n) := by
    change AEStronglyMeasurable (bobkovVelocityWeightEuc f t) (gaussianMeasureEuc n)
    exact aestronglyMeasurable_bobkovVelocityWeight (n := n) f hData t
  -- `h_bound`: turn the local uniform polynomial bound into an integrable dominator.
  obtain ⟨bound, hbound_int, hbound_le⟩ :=
    bobkovVelocityWeight_bound_on_ball (n := n) (f := f) t ht C m hC hm h_poly
  have h_bound :
      ∃ bound : GaussianSpaceEuc n → ℝ,
        Integrable bound (gaussianMeasureEuc n) ∧
          (∀ᵐ x ∂gaussianMeasureEuc n, ∀ s ∈ Metric.ball t (t / 2),
            ‖bobkovVelocity f s x *
                (let u := ornsteinUhlenbeckEuc n s f
                 let I := gaussianIsoProfile (u x)
                 let gradNorm := eGradNorm u x
                 if I^2 + gradNorm^2 > 0 then 1 / Real.sqrt (I^2 + gradNorm^2) else 0)‖ ≤
              bound x) := by
    refine ⟨bound, hbound_int, ?_⟩
    filter_upwards [hbound_le] with x hx
    intro s hs
    change ‖bobkovVelocityWeightEuc f s x‖ ≤ bound x
    exact hx s hs
  simpa [F, bobkovSemigroupFunctionalEuc, bobkovOUFunctionalIntegrandEuc,
    bobkovFunctionalIntegrandEuc, bobkovRadicandEuc] using
    (bobkov_functional_hasDerivAt_velocity_integral (n := n) (f := f) hData
        t ht hG_meas hG'_meas h_bound)

end Gaussian
