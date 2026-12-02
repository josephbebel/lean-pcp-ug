import Gaussian.Isoperimetry.Bobkov.PolynomialGrowth
import Gaussian.Isoperimetry.Bobkov.VelocitySign
import Gaussian.Isoperimetry.Bobkov.Hypotheses
open Finset

/-!
# Derivative and monotonicity of the Bobkov functional

For the Bobkov semigroup functional `F(t) = ∫ √(I(P_t f)² + ‖∇P_t f‖²) dγ`, where `I` is the
Gaussian isoperimetric profile and `P_t` the Ornstein–Uhlenbeck semigroup, this file proves the
derivative identity `F'(t) = ∫ bobkovVelocity f t · weight dγ`
(`bobkov_functional_hasDerivAt_velocity_integral`), the sign `F'(t) ≤ 0` given that identity
(`bobkov_functional_deriv_nonpos`), antitonicity of `F` from differentiability and the sign
(`bobkov_functional_antitone`), and the resulting Bobkov inequality
`I(∫ f dγ) ≤ ∫ √(I(f)² + ‖∇f‖²) dγ` from antitonicity and the endpoint limits
(`bobkov_functional_inequality_smooth`). This is the Bakry–Ledoux semigroup proof.
-/

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-- `HasDerivAt F t` for the Bobkov functional: the derivative is the weighted velocity integral.

This is the analytic identity in the Bakry–Ledoux argument: it computes the time
derivative of

`F(t) = ∫ √(I(P_t f)² + ‖∇P_t f‖²) dγ`

as

`F'(t) = ∫ bobkovVelocity f t x * weight x dγ`,

where `weight x = 1 / √(I(u(x))² + ‖∇u(x)‖²)` with `u = P_t f`.

Under the stated differentiation data, measurability, and local integrable domination
hypotheses, the proof differentiates under the integral and uses the pointwise velocity identity. -/
lemma bobkov_functional_hasDerivAt_velocity_integral {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hData : BobkovDifferentiationData f)
    (t : ℝ) (ht : 0 < t)
    (hG_meas :
      ∀ᶠ s in nhds t,
        AEStronglyMeasurable (fun x =>
          Real.sqrt ((gaussianIsoProfile (ornsteinUhlenbeckEuc n s f x))^2 +
            (eGradNorm (ornsteinUhlenbeckEuc n s f) x)^2)) (gaussianMeasureEuc n))
    (hG'_meas :
      AEStronglyMeasurable (fun x =>
        bobkovVelocity f t x *
          (let u := ornsteinUhlenbeckEuc n t f
           let I := gaussianIsoProfile (u x)
           let gradNorm := eGradNorm u x
           if I^2 + gradNorm^2 > 0 then 1 / Real.sqrt (I^2 + gradNorm^2) else 0))
        (gaussianMeasureEuc n))
    (h_bound : ∃ bound : GaussianSpaceEuc n → ℝ,
      Integrable bound (gaussianMeasureEuc n) ∧
        (∀ᵐ x ∂gaussianMeasureEuc n, ∀ s ∈ Metric.ball t (t / 2),
          ‖bobkovVelocity f s x *
              (let u := ornsteinUhlenbeckEuc n s f
               let I := gaussianIsoProfile (u x)
               let gradNorm := eGradNorm u x
               if I^2 + gradNorm^2 > 0 then 1 / Real.sqrt (I^2 + gradNorm^2) else 0)‖ ≤ bound x)) :
    let F : ℝ → ℝ := bobkovSemigroupFunctionalEuc (n := n) f
    let u := ornsteinUhlenbeckEuc n t f
    let weight := fun x =>
      let I := gaussianIsoProfile (u x)
      let gradNorm := eGradNorm u x
      if I^2 + gradNorm^2 > 0 then 1 / Real.sqrt (I^2 + gradNorm^2) else 0
    HasDerivAt F (∫ x, bobkovVelocity f t x * weight x ∂gaussianMeasureEuc n) t := by
  intro F u weight
  classical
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
  let μ := gaussianMeasureEuc n
  let G : ℝ → GaussianSpaceEuc n → ℝ := fun s x =>
    Real.sqrt ((gaussianIsoProfile (ornsteinUhlenbeckEuc n s f x))^2 +
      (eGradNorm (ornsteinUhlenbeckEuc n s f) x)^2)
  let G' : ℝ → GaussianSpaceEuc n → ℝ := fun s x =>
    bobkovVelocity f s x *
      (let u := ornsteinUhlenbeckEuc n s f
       let I := gaussianIsoProfile (u x)
       let gradNorm := eGradNorm u x
       if I^2 + gradNorm^2 > 0 then 1 / Real.sqrt (I^2 + gradNorm^2) else 0)

  have hε : 0 < t / 2 := by linarith

  have h_diff :
      ∀ᵐ x ∂μ, ∀ s ∈ Metric.ball t (t / 2), HasDerivAt (G · x) (G' s x) s := by
    refine Filter.Eventually.of_forall (fun x => ?_)
    intro s hs
    have hs' : |s - t| < t / 2 := Metric.mem_ball.mp hs
    have hs_pos : 0 < s := by
      have hs'' : s - t < t / 2 ∧ t - s < t / 2 := abs_sub_lt_iff.mp hs'
      have hs_half : t / 2 < s := by linarith [hs''.2]
      exact lt_trans hε hs_half
    simpa [G, G'] using
      (bobkovIntegrand_hasDerivAt (n := n) (f := f) hf_range hf_interior hf_smooth
        hf_grad_growth hf_hess_growth hf_third_growth hf_fourth_growth s hs_pos x)

  have h_int : Integrable (G t) μ := by
    have hf_smooth2 : ContDiff ℝ 2 f := hf_smooth.of_le (by norm_num)
    exact bobkovIntegrand_integrable (n := n) (f := f) hf_smooth2 hf_range hf_grad_growth t ht

  rcases h_bound with ⟨bound, hbound_int, hbound⟩

  have h_hasDerivAt :
      HasDerivAt (fun s => ∫ x, G s x ∂μ) (∫ x, G' t x ∂μ) t := by
    have h_main :=
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := μ) (F := fun s x => G s x) (s := Metric.ball t (t / 2)) (bound := bound)
        (hs := Metric.ball_mem_nhds t hε) (hF_meas := hG_meas) (hF_int := h_int)
        (hF'_meas := by
          -- `G' t` matches the `weight` defined in the statement.
          simpa [G', u, weight] using hG'_meas)
        (h_bound := hbound) (bound_integrable := hbound_int) (h_diff := h_diff)).2
    have h_int_eq :
        (∫ a : GaussianSpaceEuc n,
            if 0 < gaussianIsoProfile (ornsteinUhlenbeckEuc n t f a) ^ 2 +
                eGradNorm (ornsteinUhlenbeckEuc n t f) a ^ 2 then
              bobkovVelocity f t a *
                (Real.sqrt
                      (gaussianIsoProfile (ornsteinUhlenbeckEuc n t f a) ^ 2 +
                        eGradNorm (ornsteinUhlenbeckEuc n t f) a ^ 2))⁻¹
            else 0 ∂μ) =
          ∫ a : GaussianSpaceEuc n, G' t a ∂μ := by
      refine MeasureTheory.integral_congr_ae ?_
      refine ae_of_all _ (fun a => ?_)
      by_cases hpos :
          0 < gaussianIsoProfile (ornsteinUhlenbeckEuc n t f a) ^ 2 +
              eGradNorm (ornsteinUhlenbeckEuc n t f) a ^ 2
      · simp [G', hpos, gt_iff_lt, one_div]
      · simp [G', hpos, gt_iff_lt, one_div]
    simpa [h_int_eq] using h_main

  have hG'_eq :
      (∫ x : GaussianSpaceEuc n, G' t x ∂μ) =
        ∫ x : GaussianSpaceEuc n, bobkovVelocity f t x * weight x ∂μ := by
    refine MeasureTheory.integral_congr_ae ?_
    refine ae_of_all _ (fun x => ?_)
    simp [G', u, weight]

  change HasDerivAt
      (fun s => ∫ x : GaussianSpaceEuc n,
        Real.sqrt (gaussianIsoProfile (ornsteinUhlenbeckEuc n s f x) ^ 2 +
          eGradNorm (ornsteinUhlenbeckEuc n s f) x ^ 2) ∂gaussianMeasureEuc n)
      (∫ x : GaussianSpaceEuc n, bobkovVelocity f t x * weight x ∂gaussianMeasureEuc n) t
  simpa [μ, hG'_eq] using h_hasDerivAt

/-- `deriv F t` for the Bobkov functional is the weighted velocity integral: the `deriv` form
of `bobkov_functional_hasDerivAt_velocity_integral`, under the same hypotheses. -/
lemma bobkov_functional_deriv_eq_velocity_integral {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hData : BobkovDifferentiationData f)
    (t : ℝ) (ht : 0 < t)
    (hG_meas :
      ∀ᶠ s in nhds t,
        AEStronglyMeasurable (fun x =>
          Real.sqrt ((gaussianIsoProfile (ornsteinUhlenbeckEuc n s f x))^2 +
            (eGradNorm (ornsteinUhlenbeckEuc n s f) x)^2)) (gaussianMeasureEuc n))
    (hG'_meas :
      AEStronglyMeasurable (fun x =>
        bobkovVelocity f t x *
          (let u := ornsteinUhlenbeckEuc n t f
           let I := gaussianIsoProfile (u x)
           let gradNorm := eGradNorm u x
           if I^2 + gradNorm^2 > 0 then 1 / Real.sqrt (I^2 + gradNorm^2) else 0))
        (gaussianMeasureEuc n))
    (h_bound : ∃ bound : GaussianSpaceEuc n → ℝ,
      Integrable bound (gaussianMeasureEuc n) ∧
        (∀ᵐ x ∂gaussianMeasureEuc n, ∀ s ∈ Metric.ball t (t / 2),
          ‖bobkovVelocity f s x *
              (let u := ornsteinUhlenbeckEuc n s f
               let I := gaussianIsoProfile (u x)
               let gradNorm := eGradNorm u x
               if I^2 + gradNorm^2 > 0 then 1 / Real.sqrt (I^2 + gradNorm^2) else 0)‖ ≤ bound x)) :
    let F : ℝ → ℝ := bobkovSemigroupFunctionalEuc (n := n) f
    let u := ornsteinUhlenbeckEuc n t f
    let weight := fun x =>
      let I := gaussianIsoProfile (u x)
      let gradNorm := eGradNorm u x
      if I^2 + gradNorm^2 > 0 then 1 / Real.sqrt (I^2 + gradNorm^2) else 0
    deriv F t = ∫ x, bobkovVelocity f t x * weight x ∂gaussianMeasureEuc n := by
  intro F u weight
  have h_has :
      HasDerivAt F (∫ x, bobkovVelocity f t x * weight x ∂gaussianMeasureEuc n) t := by
    simpa [F, u, weight] using
      (bobkov_functional_hasDerivAt_velocity_integral (n := n) (f := f)
        hData t ht hG_meas hG'_meas h_bound)
  exact h_has.deriv

/-- **Derivative sign for the Bobkov functional** (Bakry–Ledoux).

For `f` satisfying `BobkovDifferentiationData` and `t > 0`: if
`deriv F t = ∫ bobkovVelocity f t x * weight x dγ` (the identity of
`bobkov_functional_deriv_eq_velocity_integral`), then `deriv F t ≤ 0`, where
`F(t) = ∫ √(I(P_t f)² + ‖∇P_t f‖²) dγ`. The proof applies
`bobkov_functional_deriv_nonpos_of_deriv_eq_velocity`, which rests on the sign bound
`bobkov_velocity_integral_nonpos`. -/
lemma bobkov_functional_deriv_nonpos {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hData : BobkovDifferentiationData f)
    (t : ℝ) (ht : 0 < t) :
    let F : ℝ → ℝ := bobkovSemigroupFunctionalEuc (n := n) f
    let u := ornsteinUhlenbeckEuc n t f
    let weight : GaussianSpaceEuc n → ℝ := fun x =>
      let I := gaussianIsoProfile (u x)
      let gradNorm := eGradNorm u x
      if I ^ 2 + gradNorm ^ 2 > 0 then 1 / Real.sqrt (I ^ 2 + gradNorm ^ 2) else 0
    (h_deriv_eq : deriv F t = ∫ x, bobkovVelocity f t x * weight x ∂gaussianMeasureEuc n) →
      deriv F t ≤ 0 := by
  intro F u weight h_deriv_eq
  have hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := hData.range01
  have hf_interior : ∀ x, 0 < f x ∧ f x < 1 := hData.interior
  have hf_uniform_interior :
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε :=
    hData.exists_uniform
  have hf_smooth : ContDiff ℝ 5 f := hData.smooth
  have hf_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y.ofLp‖ ^ m) :=
    hData.growth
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
  change deriv
      (fun s => ∫ x : GaussianSpaceEuc n, bobkovOUFunctionalIntegrandEuc f s x ∂gaussianMeasureEuc n)
      t ≤ 0
  simpa [bobkovOUFunctionalIntegrandEuc, bobkovFunctionalIntegrandEuc, bobkovRadicandEuc, u, weight] using
    (bobkov_functional_deriv_nonpos_of_deriv_eq_velocity (n := n) (f := f) hf_range hf_interior
        hf_uniform_interior hf_smooth t ht hf_growth hf_grad_growth hf_hess_growth hf_third_growth
        hf_fourth_growth h_deriv_eq)

/-- If `F` is antitone on `(0, ∞)`, tends to `L` at `∞` and to `L'` as `t → 0⁺`, then
`L ≤ L'`.

For every `t > 0`, `F(s) ≤ F(t)` for `s ≥ t`, so `L ≤ F(t)`; letting `t → 0⁺` gives `L ≤ L'`. -/
lemma le_of_antitoneOn_tendsto_atTop_tendsto_nhdsWithin_zero {F : ℝ → ℝ} {L L' : ℝ}
    (h_anti : AntitoneOn F (Set.Ioi 0))
    (h_limit_infty : Filter.Tendsto F Filter.atTop (nhds L))
    (h_limit_zero : Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds L')) :
    L ≤ L' := by
  -- Step 1: For any t > 0, show L ≤ F(t)
  have h_L_le_F : ∀ t, 0 < t → L ≤ F t := by
    intro t ht
    -- Eventually atTop, s ≥ t, so F(s) ≤ F(t)
    have h_eventually : ∀ᶠ s in Filter.atTop, F s ≤ F t := by
      filter_upwards [Filter.eventually_ge_atTop t] with s hs
      have hs_pos : 0 < s := lt_of_lt_of_le ht hs
      exact h_anti (Set.mem_Ioi.mpr ht) (Set.mem_Ioi.mpr hs_pos) hs
    -- Since F(s) → L and eventually F(s) ≤ F(t), we have L ≤ F(t)
    exact le_of_tendsto h_limit_infty h_eventually
  -- Step 2: Since ∀ t > 0, L ≤ F(t), this holds eventually in nhdsWithin 0 (Ioi 0)
  have h_eventually_L_le : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), L ≤ F t := by
    exact eventually_nhdsWithin_of_forall (fun t ht => h_L_le_F t ht)
  -- Step 3: Since F(t) → L' as t → 0+ and eventually L ≤ F(t), we have L ≤ L'
  exact ge_of_tendsto h_limit_zero h_eventually_L_le

/-- **Bakry–Ledoux monotonicity for the Bobkov functional**.

If the Bobkov functional `F(t) = ∫ √(I(P_t f)² + ‖∇P_t f‖²) dγ` is differentiable on `t > 0`
with nonpositive derivative there, it is nonincreasing on `t > 0` (mean value theorem). This
lemma is only that calculus step; the sign of the derivative is
`bobkov_functional_deriv_nonpos`.

Background on the sign (Bakry–Ledoux method, proved in `bobkov_velocity_integral_nonpos`). It
uses the carré du champ calculus:

1. the generator identity `∂_t P_t f = L P_t f`, where `L = Δ - x·∇` is the Ornstein–Uhlenbeck
   generator;
2. the chain rule `L(Φ(v)) = Φ'(v) Lv + Φ''(v) |∇v|²` for smooth `Φ`;
3. Gaussian integration by parts `∫ f · Lg dγ = -∫ ∇f · ∇g dγ`;
4. the curvature bound `Γ₂(f) ≥ Γ(f)` (the condition `CD(1,∞)`), where `Γ` is the carré du
   champ and `Γ₂` its iterate.

Combining these gives `dF/dt ≤ 0`.

## References

- Bakry, D. and Ledoux, M. "Lévy-Gromov's isoperimetric inequality for an
  infinite-dimensional diffusion generator" (1996)
- Ledoux, M. "The Concentration of Measure Phenomenon" (2001), Chapter 8
- Bobkov, S. "An isoperimetric inequality on the discrete cube" (1997)
-/
lemma bobkov_functional_antitone {n : ℕ} (f : GaussianSpaceEuc n → ℝ) :
    let F : ℝ → ℝ := bobkovSemigroupFunctionalEuc (n := n) f
    DifferentiableOn ℝ F (Set.Ioi 0) →
      (∀ t, 0 < t → deriv F t ≤ 0) →
      AntitoneOn F (Set.Ioi 0) := by
  intro F hF_diff hF_deriv_nonpos
  -- Nonpositive derivative on `Set.Ioi 0` implies antitonicity (mean value theorem).
  have hF_cont : ContinuousOn F (Set.Ioi 0) := hF_diff.continuousOn
  have hF_diff' : DifferentiableOn ℝ F (interior (Set.Ioi (0 : ℝ))) := by
    simpa [interior_Ioi] using hF_diff
  have hF_deriv_nonpos' : ∀ t ∈ interior (Set.Ioi (0 : ℝ)), deriv F t ≤ 0 := by
    intro t ht
    have ht' : 0 < t := by
      have : t ∈ Set.Ioi (0 : ℝ) := by simpa [interior_Ioi] using ht
      simpa [Set.mem_Ioi] using this
    exact hF_deriv_nonpos t ht'
  exact antitoneOn_of_deriv_nonpos (D := Set.Ioi (0 : ℝ)) (convex_Ioi 0) hF_cont hF_diff' hF_deriv_nonpos'

/-- **Bobkov functional inequality from semigroup monotonicity and endpoint limits**.

If the semigroup functional `F(t) = ∫ √(I(P_t f)² + ‖∇P_t f‖²) dγ` is antitone on `(0,∞)`,
tends to `I(∫ f dγ)` as `t → ∞`, and tends to `F 0` as `t → 0⁺`, then

`I(∫ f dγ) ≤ ∫ √(I(f)^2 + ‖∇f‖²) dγ`.

The three properties of `F` are hypotheses of this theorem.
-/
theorem bobkov_functional_inequality_smooth {n : ℕ} (f : GaussianSpaceEuc n → ℝ) :
    let F : ℝ → ℝ := bobkovSemigroupFunctionalEuc (n := n) f
    AntitoneOn F (Set.Ioi 0) →
      Filter.Tendsto F Filter.atTop (nhds (gaussianIsoProfile (∫ x, f x ∂gaussianMeasureEuc n))) →
      Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds (F 0)) →
    gaussianIsoProfile (∫ x, f x ∂gaussianMeasureEuc n) ≤
      ∫ x, Real.sqrt ((gaussianIsoProfile (f x))^2 + (eGradNorm f x)^2) ∂gaussianMeasureEuc n := by
  intro F hF_antitone hF_limit_infty hF_limit_zero
  have hF_zero_eq : F 0 =
      ∫ x, Real.sqrt ((gaussianIsoProfile (f x))^2 + (eGradNorm f x)^2) ∂gaussianMeasureEuc n := by
    simp [F, bobkovSemigroupFunctionalEuc, bobkovOUFunctionalIntegrandEuc,
      bobkovFunctionalIntegrandEuc, bobkovRadicandEuc, ornsteinUhlenbeckEuc_zero]
  have hF_mono_limit : gaussianIsoProfile (∫ x, f x ∂gaussianMeasureEuc n) ≤ F 0 :=
    le_of_antitoneOn_tendsto_atTop_tendsto_nhdsWithin_zero hF_antitone hF_limit_infty hF_limit_zero
  simpa [hF_zero_eq] using hF_mono_limit

/-- The Bobkov functional inequality `I(∫ f dγ) ≤ ∫ √(I(f)^2 + ‖∇f‖²) dγ` from antitonicity of
the semigroup functional on `(0,∞)` and its endpoint limits; the same statement as
`bobkov_functional_inequality_smooth`. -/
theorem bobkov_functional_inequality_lipschitz {n : ℕ} (f : GaussianSpaceEuc n → ℝ) :
    let F : ℝ → ℝ := bobkovSemigroupFunctionalEuc (n := n) f
    AntitoneOn F (Set.Ioi 0) →
      Filter.Tendsto F Filter.atTop (nhds (gaussianIsoProfile (∫ x, f x ∂gaussianMeasureEuc n))) →
      Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds (F 0)) →
    gaussianIsoProfile (∫ x, f x ∂gaussianMeasureEuc n) ≤
      ∫ x, Real.sqrt ((gaussianIsoProfile (f x))^2 + (eGradNorm f x)^2) ∂gaussianMeasureEuc n := by
  intro F hF_antitone hF_limit_infty hF_limit_zero
  -- Same statement as `bobkov_functional_inequality_smooth`, with the semigroup properties
  -- (`AntitoneOn` and endpoint limits) as hypotheses.
  exact (bobkov_functional_inequality_smooth (n := n) (f := f))
    hF_antitone hF_limit_infty hF_limit_zero



end Gaussian
