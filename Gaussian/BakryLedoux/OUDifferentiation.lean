import Gaussian.BakryLedoux.Growth.Integrability
import Gaussian.BakryLedoux.AffineTransport

/-!
# Differentiating the Ornstein-Uhlenbeck integral

For `f : (Fin n → ℝ) → ℝ` whose derivatives of order `j ≤ k` are dominated, uniformly on a unit
ball, by integrable polynomials `C (1 + ‖z‖^m)`, the `k`-th iterated Fréchet derivative commutes
with the Ornstein-Uhlenbeck (O-U) integral:
`iteratedFDeriv ℝ k (y ↦ ∫ f(ρy + σz) dγ) = ∫ iteratedFDeriv ℝ k (y ↦ f(ρy + σz)) dγ`.
This is `iteratedFDeriv_ou_integral_CMM_eq`, an equality of continuous multilinear maps (CMM),
and its evaluated form `iteratedFDeriv_ou_integral_apply_eq`. The single differentiation step is
`hasFDerivAt_integral_cmm_ou`.

The file also bounds the sup norm of `gradient'` by the norms of `fderiv` and
`iteratedFDeriv ℝ 1`, and the `k`-th derivative of a `gradient'` component by the `(k+1)`-th
derivative of the function (`norm_iteratedFDeriv_gradient_le_iteratedFDeriv_succ`).
-/

open Finset

namespace Gaussian

open OUParameterHelpers

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

set_option maxHeartbeats 1000000

/-! ### Continuity and integrability of the differentiated O-U integrand -/

/-- The function `z ↦ iteratedFDeriv ℝ k (y ↦ f(ρy + σz))(x)` is continuous in z.

This follows from the chain rule: D^k_x[f(ρx + σz)] = D^k f(ρx + σz) ∘ (ρ•id)^⊗k,
which is continuous in z when f is C^k (since D^k f is continuous). -/
lemma continuous_iteratedFDeriv_ou_integrand {n : ℕ} (k : ℕ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ k f)
    (ρ σ : ℝ) (x : Fin n → ℝ) :
    Continuous (fun (z : Fin n → ℝ) =>
      iteratedFDeriv ℝ k (fun (y : Fin n → ℝ) => f (fun i => ρ * y i + σ * z i)) x) := by
  -- Chain rule: `D^k_x[f(ρx + σz)] = (D^k f)(ρx + σz) ∘ (ρ•id)^⊗k`, and
  -- `z ↦ (D^k f)(ρx + σz)` is continuous because `f` is `C^k`.

  have h_Dk_cont : Continuous (iteratedFDeriv ℝ k f) :=
    hf.continuous_iteratedFDeriv le_rfl
  have h_affine_map : ∀ z : Fin n → ℝ, (fun i => ρ * x i + σ * z i) = ρ • x + σ • z := by
    intro z; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h_point_cont : Continuous (fun z : Fin n → ℝ => ρ • x + σ • z) := by
    have hconst : Continuous fun _z : Fin n → ℝ => ρ • x := continuous_const
    have hlin : Continuous fun z : Fin n → ℝ => σ • z := by
      change Continuous ((fun _ : Fin n → ℝ => σ) • fun z : Fin n → ℝ => z)
      exact continuous_const.smul continuous_id
    exact (hconst.add hlin).congr (by
      intro z
      rfl)
  have h_Dk_at_point : Continuous (fun z : Fin n → ℝ => iteratedFDeriv ℝ k f (ρ • x + σ • z)) :=
    h_Dk_cont.comp h_point_cont
  have h_chain_eq : ∀ z : Fin n → ℝ,
      iteratedFDeriv ℝ k (fun (y : Fin n → ℝ) => f (fun i => ρ * y i + σ * z i)) x =
      (iteratedFDeriv ℝ k f (ρ • x + σ • z)).compContinuousLinearMap
        (fun _ => ρ • ContinuousLinearMap.id ℝ (Fin n → ℝ)) := by
    intro z
    have h_fn_eq : (fun (y : Fin n → ℝ) => f (fun i => ρ * y i + σ * z i)) =
        (fun y => f (ρ • y + σ • z)) := by
      ext y; congr 1
    rw [h_fn_eq]
    have hf_translate : ContDiff ℝ k (fun y => f (y + σ • z)) :=
      hf.comp (contDiff_id.add contDiff_const)
    have h_chain := ContinuousLinearMap.iteratedFDeriv_comp_right
      (ρ • ContinuousLinearMap.id ℝ (Fin n → ℝ)) hf_translate x le_rfl
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply] at h_chain
    convert h_chain using 2
    · funext y
      rfl
    · rw [iteratedFDeriv_comp_add_right]
  simp_rw [h_chain_eq]
  -- Precomposition with the fixed maps `ρ • id` is a continuous linear map on multilinear maps.
  have h_compCLM_cont : Continuous (fun m : ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin n → ℝ) ℝ =>
      m.compContinuousLinearMap (fun _ => ρ • ContinuousLinearMap.id ℝ (Fin n → ℝ))) :=
    (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin k => ρ • ContinuousLinearMap.id ℝ (Fin n → ℝ))).continuous
  exact h_compCLM_cont.comp h_Dk_at_point

/-- The function `z ↦ ‖iteratedFDeriv ℝ k (y ↦ f(ρy + σz))(x)‖` is a.e. strongly measurable,
because it is continuous (`continuous_iteratedFDeriv_ou_integrand`). -/
lemma aestronglyMeasurable_norm_iteratedFDeriv_ou_integrand {n : ℕ} (k : ℕ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ k f)
    (ρ σ : ℝ) (x : Fin n → ℝ)
    (γn : MeasureTheory.Measure (Fin n → ℝ)) :
    AEStronglyMeasurable (fun (z : Fin n → ℝ) =>
      ‖iteratedFDeriv ℝ k (fun (y : Fin n → ℝ) => f (fun i => ρ * y i + σ * z i)) x‖) γn := by
  exact (continuous_iteratedFDeriv_ou_integrand k f hf ρ σ x).norm.aestronglyMeasurable

/-- For `k = 0`: the norm of the 0-th iterated derivative of the O-U integral is at most the
integral of the norms, by `norm_integral_le_integral_norm`. -/
lemma norm_iteratedFDeriv_zero_integral_le {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (ρ σ : ℝ) (x : Fin n → ℝ)
    (γn : MeasureTheory.Measure (Fin n → ℝ)) :
    ‖iteratedFDeriv ℝ 0 (fun (y : Fin n → ℝ) => ∫ z, f (fun i => ρ * y i + σ * z i) ∂γn) x‖ ≤
    ∫ z, ‖iteratedFDeriv ℝ 0 (fun (y : Fin n → ℝ) => f (fun i => ρ * y i + σ * z i)) x‖ ∂γn := by
  have h_lhs : ‖iteratedFDeriv ℝ 0 (fun (y : Fin n → ℝ) => ∫ z, f (fun i => ρ * y i + σ * z i) ∂γn) x‖ =
      ‖∫ z, f (fun i => ρ * x i + σ * z i) ∂γn‖ := norm_iteratedFDeriv_zero
  have h_rhs : ∫ z, ‖iteratedFDeriv ℝ 0 (fun (y : Fin n → ℝ) => f (fun i => ρ * y i + σ * z i)) x‖ ∂γn =
      ∫ z, ‖f (fun i => ρ * x i + σ * z i)‖ ∂γn := by
    congr 1; ext z
    exact norm_iteratedFDeriv_zero
  rw [h_lhs, h_rhs]
  exact MeasureTheory.norm_integral_le_integral_norm _

/-! ### Differentiation under the O-U integral

The identity
  `iteratedFDeriv ℝ k (∫ F dγ) = ∫ iteratedFDeriv ℝ k F dγ`
for the O-U integrand `F(y,z) = f(ρy + σz)` is proved by induction on `k` in the next section.
This section supplies the case `k = 0` and the step `k → k+1`, which applies
`hasFDerivAt_integral_of_dominated_of_fderiv_le` (`hasFDerivAt_integral_cmm_ou`).
-/

/-- Case `k = 0` of the commutation, as continuous multilinear maps: the 0-th iterated derivative
of the O-U integral equals the integral of the 0-th iterated derivatives. It follows from
`iteratedFDeriv_zero_eq_comp` and `ContinuousLinearEquiv.integral_comp_comm`. -/
lemma iteratedFDeriv_ou_integral_CMM_zero {n : ℕ}
    (f : (Fin n → ℝ) → ℝ) (_hf : Continuous f)
    (ρ σ : ℝ) (x : Fin n → ℝ)
    (γn : MeasureTheory.Measure (Fin n → ℝ))
    [_hγn : MeasureTheory.IsProbabilityMeasure γn]
    (_h_int : Integrable (fun z => f (fun i => ρ * x i + σ * z i)) γn) :
    iteratedFDeriv ℝ 0 (fun y => ∫ z, f (fun i => ρ * y i + σ * z i) ∂γn) x =
    ∫ z, iteratedFDeriv ℝ 0 (fun y => f (fun i => ρ * y i + σ * z i)) x ∂γn := by
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
  let L := (continuousMultilinearCurryFin0 ℝ (Fin n → ℝ) ℝ).symm.toContinuousLinearEquiv
  let φ : (Fin n → ℝ) → ℝ := fun w => f (fun i => ρ * x i + σ * w i)
  exact (ContinuousLinearEquiv.integral_comp_comm L φ).symm

/-- The multilinear-map-valued function `z ↦ iteratedFDeriv ℝ k (y ↦ f(ρy + σz)) x` is
integrable when `f` is `C^k` and its norm is integrable. -/
lemma integrable_iteratedFDeriv_ou_integrand_cmm {n : ℕ} (k : ℕ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ k f)
    (ρ σ : ℝ) (x : Fin n → ℝ)
    (γn : MeasureTheory.Measure (Fin n → ℝ))
    [_hγn : MeasureTheory.IsProbabilityMeasure γn]
    (h_norm_int : Integrable (fun z =>
      ‖iteratedFDeriv ℝ k (fun y => f (fun i => ρ * y i + σ * z i)) x‖) γn) :
    Integrable (fun z =>
      iteratedFDeriv ℝ k (fun y => f (fun i => ρ * y i + σ * z i)) x) γn := by
  have h_cont := continuous_iteratedFDeriv_ou_integrand k f hf ρ σ x
  exact Integrable.mono' h_norm_int h_cont.aestronglyMeasurable (ae_of_all _ (fun _ => le_refl _))

/-- Differentiation under the integral for the multilinear-map-valued integrand
`z ↦ D^k_y[f(ρy + σz)]`.

Let `f` be `C^{k+2}`, let the `k`-th derivative integrand be integrable at `x`, and let the
`(k+1)`-th derivatives satisfy `‖D^{k+1}_y[f(ρy + σz)]‖ ≤ C (1 + ‖z‖^m)` for all `z` and all
`y ∈ ball x R`, with an integrable dominator. Then
`y ↦ ∫ z, iteratedFDeriv ℝ k (u ↦ f(ρu + σz)) y ∂γ` has derivative
`∫ z, fderiv ℝ (iteratedFDeriv ℝ k (u ↦ f(ρu + σz))) x ∂γ` at `x`. The proof applies
`hasFDerivAt_integral_of_dominated_of_fderiv_le` on `ball x R`. -/
lemma hasFDerivAt_integral_cmm_ou {n : ℕ} (k : ℕ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ (k + 2) f)
    (ρ σ : ℝ) (x : Fin n → ℝ)
    (γn : MeasureTheory.Measure (Fin n → ℝ))
    [_hγn : MeasureTheory.IsProbabilityMeasure γn]
    (R : ℝ) (hR : 0 < R)
    (h_Dk_int : Integrable (fun z =>
      iteratedFDeriv ℝ k (fun y => f (fun i => ρ * y i + σ * z i)) x) γn)
    -- Uniform polynomial bound on the next derivative, with an integrable dominator
    (h_bound : ∃ C m : ℝ, 0 ≤ m ∧
      Integrable (fun z : Fin n → ℝ => C * (1 + ‖z‖^m)) γn ∧
      ∀ z : Fin n → ℝ, ∀ y ∈ Metric.ball x R,
        ‖iteratedFDeriv ℝ (k + 1) (fun u => f (fun i => ρ * u i + σ * z i)) y‖ ≤
        C * (1 + ‖z‖^m)) :
    HasFDerivAt (fun y => ∫ z, iteratedFDeriv ℝ k (fun u => f (fun i => ρ * u i + σ * z i)) y ∂γn)
      (∫ z, fderiv ℝ (fun y => iteratedFDeriv ℝ k (fun u => f (fun i => ρ * u i + σ * z i)) y) x ∂γn)
      x := by
  classical
  -- `Continuous.aestronglyMeasurable` needs this instance for the CLM codomain.
  have : TopologicalSpace.PseudoMetrizableSpace
      ((Fin n → ℝ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin n → ℝ) ℝ) := by
    classical
    let : PseudoMetricSpace
        ((Fin n → ℝ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin n → ℝ) ℝ) := by
      infer_instance
    let : Filter.IsCountablyGenerated
        (uniformity
          ((Fin n → ℝ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin n → ℝ) ℝ)) := by
      infer_instance
    infer_instance
  have hε_pos : (0:ℝ) < R := hR
  -- The integrand and its derivative.
  let F : (Fin n → ℝ) → (Fin n → ℝ) →
      ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin n → ℝ) ℝ :=
    fun y z => iteratedFDeriv ℝ k (fun u => f (fun i => ρ * u i + σ * z i)) y
  let F' : (Fin n → ℝ) → (Fin n → ℝ) →
      (Fin n → ℝ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin n → ℝ) ℝ :=
    fun y z =>
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Fin n → ℝ) ℝ)
        (iteratedFDeriv ℝ (k + 1) (fun u => f (fun i => ρ * u i + σ * z i)) y)
  have hF_meas : ∀ᶠ y in nhds x, AEStronglyMeasurable (F y) γn := by
    have hball : ∀ᶠ y in nhds x, y ∈ Metric.ball x R := Metric.ball_mem_nhds x hε_pos
    refine hball.mono ?_
    intro y hy
    have h_cont : Continuous (fun z => F y z) := by
      simpa [F] using
        continuous_iteratedFDeriv_ou_integrand k f (hf.of_le (by simp only [self_le_add_right])) ρ σ y
    -- Be explicit about the measure to avoid defaulting to `volume`.
    have : SecondCountableTopology (Fin n → ℝ) := by infer_instance
    exact (h_cont.aestronglyMeasurable (μ := γn))
  have hF_int : Integrable (F x) γn := by
    simpa [F] using h_Dk_int
  have hF'_meas : AEStronglyMeasurable (F' x) γn := by
    have h_cont' : Continuous (fun z : Fin n → ℝ =>
        iteratedFDeriv ℝ (k + 1) (fun u => f (fun i => ρ * u i + σ * z i)) x) := by
      simpa using
        continuous_iteratedFDeriv_ou_integrand (k + 1) f
          (hf.of_le (by
            have h12 : (1 : WithTop ℕ∞) ≤ (2 : WithTop ℕ∞) := one_le_two
            have h :
                (1 : WithTop ℕ∞) + (↑k : WithTop ℕ∞) ≤ (2 : WithTop ℕ∞) + (↑k : WithTop ℕ∞) :=
              add_le_add_left h12 (↑k : WithTop ℕ∞)
            have h' : (↑k : WithTop ℕ∞) + 1 ≤ (↑k : WithTop ℕ∞) + 2 := by
              simpa [add_comm, add_left_comm, add_assoc] using h
            exact h')) ρ σ x
    have h_cont :
        Continuous (fun z : Fin n → ℝ =>
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Fin n → ℝ) ℝ)
            (iteratedFDeriv ℝ (k + 1) (fun u => f (fun i => ρ * u i + σ * z i)) x)) :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Fin n → ℝ) ℝ).continuous.comp
        h_cont'
    have : SecondCountableTopology (Fin n → ℝ) := by infer_instance
    have :
        SecondCountableTopologyEither (Fin n → ℝ)
          ((Fin n → ℝ) →L[ℝ]
            ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin n → ℝ) ℝ) :=
      ⟨Or.inl (by infer_instance)⟩
    exact (by
      simpa [F'] using (h_cont.aestronglyMeasurable (μ := γn)))
  -- the dominating bound on the derivative
  obtain ⟨C, m, hm_nn, h_bound_int, h_bound'⟩ := h_bound
  have h_bound_ae :
      ∀ᵐ z ∂γn, ∀ y ∈ Metric.ball x R, ‖F' y z‖ ≤ C * (1 + ‖z‖^m) := by
    filter_upwards with z
    intro y hy
    -- `continuousMultilinearCurryLeftEquiv` preserves norms.
    have h_norm :
        ‖F' y z‖ =
          ‖iteratedFDeriv ℝ (k + 1) (fun u => f (fun i => ρ * u i + σ * z i)) y‖ := by
      simp only [Nat.succ_eq_add_one, LinearIsometryEquiv.norm_map, F']
    rw [h_norm]
    exact h_bound' z y hy
  have h_diff_ae :
      ∀ᵐ z ∂γn, ∀ y ∈ Metric.ball x R, HasFDerivAt (F · z) (F' y z) y := by
    filter_upwards with z
    intro y hy
    have h_eq :
        fderiv ℝ (iteratedFDeriv ℝ k (fun u => f (fun i => ρ * u i + σ * z i))) y =
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Fin n → ℝ) ℝ)
            (iteratedFDeriv ℝ (k + 1) (fun u => f (fun i => ρ * u i + σ * z i)) y) := by
      have h := (fderiv_iteratedFDeriv (𝕜 := ℝ)
        (f := fun u : Fin n → ℝ => f (fun i => ρ * u i + σ * z i)) (n := k))
      simpa using congrArg (fun g => g y) h
    have h_diff :
        HasFDerivAt (fun y => F y z)
          ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Fin n → ℝ) ℝ)
            (iteratedFDeriv ℝ (k + 1) (fun u => f (fun i => ρ * u i + σ * z i)) y)) y := by
      -- `iteratedFDeriv` is differentiable (since `hf` provides one extra derivative).
      have h_aff : ContDiff ℝ (k + 2) (fun u : Fin n → ℝ => fun i => ρ * u i + σ * z i) := by
        refine (contDiff_pi).2 ?_
        intro i
        have hproj : ContDiff ℝ (k + 2) (fun u : Fin n → ℝ => u i) := by
          simpa using (contDiff_apply (𝕜 := ℝ) (F' := fun _ => ℝ) (ι := Fin n) (n := (k + 2 : WithTop ℕ∞)) i)
        simpa using (contDiff_const.mul hproj).add contDiff_const
      have h_comp : ContDiff ℝ (k + 2) (fun u : Fin n → ℝ => f (fun i => ρ * u i + σ * z i)) :=
        hf.comp h_aff
      have hdiff : DifferentiableAt ℝ
          (fun y => iteratedFDeriv ℝ k (fun u : Fin n → ℝ => f (fun i => ρ * u i + σ * z i)) y) y := by
        have hk_lt : (k : WithTop ℕ∞) < (k + 2 : WithTop ℕ∞) := by
          refine WithTop.coe_lt_coe.2 ?_
          exact ENat.natCast_lt_natCast.2 (Nat.lt_add_of_pos_right (n := k) (k := 2) (by decide : 0 < (2 : ℕ)))
        exact (h_comp.contDiffAt.differentiableAt_iteratedFDeriv hk_lt)
      have : HasFDerivAt
          (fun y => iteratedFDeriv ℝ k (fun u : Fin n → ℝ => f (fun i => ρ * u i + σ * z i)) y)
          (fderiv ℝ (fun y => iteratedFDeriv ℝ k
              (fun u : Fin n → ℝ => f (fun i => ρ * u i + σ * z i)) y) y) y :=
        hdiff.hasFDerivAt
      simpa [F] using (h_eq ▸ this)
    simpa [F'] using h_diff
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Metric.ball x R)
    (hs := Metric.ball_mem_nhds x hε_pos) hF_meas hF_int hF'_meas
    h_bound_ae h_bound_int h_diff_ae
  have hF'_point :
      ∀ z : Fin n → ℝ,
        F' x z = fderiv ℝ (fun y => F y z) x := by
    intro z
    have h_eq :
        fderiv ℝ (iteratedFDeriv ℝ k
          (fun u : Fin n → ℝ => f (fun i => ρ * u i + σ * z i))) x =
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Fin n → ℝ) ℝ)
            (iteratedFDeriv ℝ (k + 1)
              (fun u : Fin n → ℝ => f (fun i => ρ * u i + σ * z i)) x) := by
      have hfd := (fderiv_iteratedFDeriv (𝕜 := ℝ)
        (f := fun u : Fin n → ℝ => f (fun i => ρ * u i + σ * z i)) (n := k))
      simpa using congrArg (fun g => g x) hfd
    change
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Fin n → ℝ) ℝ)
        (iteratedFDeriv ℝ (k + 1)
          (fun u : Fin n → ℝ => f (fun i => ρ * u i + σ * z i)) x)
        =
      fderiv ℝ
        (fun y => iteratedFDeriv ℝ k
          (fun u : Fin n → ℝ => f (fun i => ρ * u i + σ * z i)) y) x
    exact h_eq.symm
  have h_deriv_int :
      (∫ z : Fin n → ℝ, F' x z ∂γn) =
        ∫ z : Fin n → ℝ, fderiv ℝ (fun y => F y z) x ∂γn := by
    apply integral_congr_ae
    filter_upwards with z
    exact hF'_point z
  change HasFDerivAt (fun y => ∫ z : Fin n → ℝ, F y z ∂γn)
    (∫ z : Fin n → ℝ, fderiv ℝ (fun y => F y z) x ∂γn) x
  simpa [h_deriv_int] using h

/-! ### Iterated differentiation under the O-U integral

The commutation is proved on a ball, so that `fderiv` of the induction hypothesis can be taken
via `Filter.EventuallyEq.fderiv_eq`. -/

/-- Commutation on a ball: if `f` is `C^{k+1}` and the derivatives of order `j ≤ k` of
`y ↦ f(ρy + σz)` are bounded on `ball x 1` by integrable polynomials `C (1 + ‖z‖^m)`, then for
every `y ∈ ball x 1` the `k`-th iterated derivative of the O-U integral at `y` is the integral of
the `k`-th iterated derivatives. Proved by induction on `k`. -/
lemma iteratedFDeriv_ou_integral_CMM_eqOn_ball {n : ℕ} (k : ℕ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ (k + 1) f)
    (ρ σ : ℝ) (x : Fin n → ℝ)
    (γn : MeasureTheory.Measure (Fin n → ℝ))
    [_hγn : MeasureTheory.IsProbabilityMeasure γn]
    -- Polynomial bounds for all orders up to `k`, with integrable dominators
    (h_bound : ∀ j ≤ k, ∃ C m : ℝ, 0 ≤ m ∧
      Integrable (fun z : Fin n → ℝ => C * (1 + ‖z‖^m)) γn ∧
      ∀ z : Fin n → ℝ, ∀ y ∈ Metric.ball x 1,
        ‖iteratedFDeriv ℝ j (fun u => f (fun i => ρ * u i + σ * z i)) y‖ ≤
        C * (1 + ‖z‖^m)) :
    ∀ y ∈ Metric.ball x 1,
      iteratedFDeriv ℝ k (fun y => ∫ z, f (fun i => ρ * y i + σ * z i) ∂γn) y =
      ∫ z, iteratedFDeriv ℝ k (fun y => f (fun i => ρ * y i + σ * z i)) y ∂γn := by
  classical
  induction k with
  | zero =>
    intro y hy
    obtain ⟨C, m, hm_nn, hC_int, hC_bound⟩ := h_bound 0 (le_rfl)
    have hf0 : ContDiff ℝ 0 f := hf.of_le (by norm_num : (0 : WithTop ℕ∞) ≤ 1)
    have h0_meas :
        AEStronglyMeasurable
            (fun z : Fin n → ℝ =>
              iteratedFDeriv ℝ 0 (fun u => f (fun i => ρ * u i + σ * z i)) y) γn := by
      have h_cont : Continuous (fun z : Fin n → ℝ =>
          iteratedFDeriv ℝ 0 (fun u => f (fun i => ρ * u i + σ * z i)) y) := by
        simpa using continuous_iteratedFDeriv_ou_integrand 0 f hf0 ρ σ y
      exact h_cont.aestronglyMeasurable
    have h0_int :
        Integrable (fun z : Fin n → ℝ =>
          iteratedFDeriv ℝ 0 (fun u => f (fun i => ρ * u i + σ * z i)) y) γn := by
      refine Integrable.mono' hC_int h0_meas ?_
      filter_upwards with z
      exact hC_bound z y hy
    have h_f_int : Integrable (fun z => f (fun i => ρ * y i + σ * z i)) γn := by
      have h0_int' := h0_int
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply] at h0_int'
      exact (LinearIsometryEquiv.integrable_comp_iff
        (continuousMultilinearCurryFin0 ℝ (Fin n → ℝ) ℝ).symm).mp h0_int'
    have hf_cont : Continuous f := hf.continuous
    simpa using iteratedFDeriv_ou_integral_CMM_zero f hf_cont ρ σ y γn h_f_int
  | succ k' IH =>
    intro y hy
    -- Choose a small radius so that `ball y ε ⊆ ball x 1`.
    have hy_lt : dist y x < 1 := hy
    let ε : ℝ := (1 - dist y x) / 2
    have hε_pos : 0 < ε := by
      have hnum : 0 < 1 - dist y x := sub_pos.mpr hy_lt
      have : 0 < (1 - dist y x) / 2 := div_pos hnum (by norm_num)
      simpa [ε] using this
    have hball : Metric.ball y ε ⊆ Metric.ball x 1 := by
      have h_le : ε + dist y x ≤ (1:ℝ) := by
        have hdx : dist y x ≤ (1:ℝ) := le_of_lt hy_lt
        have hsum : 1 + dist y x ≤ 2 := by
          calc
            1 + dist y x ≤ 1 + 1 := add_le_add_right hdx 1
            _ = 2 := by ring
        have hhalf : (1 + dist y x) / 2 ≤ 1 := by
          have hhalf_nonneg : 0 ≤ (1 / 2 : ℝ) := by norm_num
          have hmul : (1 / 2 : ℝ) * (1 + dist y x) ≤ (1 / 2 : ℝ) * 2 :=
            mul_le_mul_of_nonneg_left hsum hhalf_nonneg
          simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hmul
        have hε_eq : ε + dist y x = (1 + dist y x) / 2 := by
          dsimp [ε]
          ring
        rw [hε_eq]
        exact hhalf
      exact Metric.ball_subset_ball' h_le
    -- Eventual equality near y from the induction hypothesis on `ball x 1`.
    have h_event :
        (fun u =>
          iteratedFDeriv ℝ k' (fun y => ∫ z, f (fun i => ρ * y i + σ * z i) ∂γn) u) =ᶠ[nhds y]
        (fun u =>
          ∫ z, iteratedFDeriv ℝ k' (fun y => f (fun i => ρ * y i + σ * z i)) u ∂γn) := by
      filter_upwards [Metric.ball_mem_nhds y hε_pos] with u hu
      have hf' : ContDiff ℝ (k' + 1) f := hf.of_le (by simp only [Nat.cast_add, Nat.cast_one,
        self_le_add_right])
      have h_bound' : ∀ j ≤ k', ∃ C m : ℝ, 0 ≤ m ∧
          Integrable (fun z : Fin n → ℝ => C * (1 + ‖z‖^m)) γn ∧
          ∀ z : Fin n → ℝ, ∀ y ∈ Metric.ball x 1,
            ‖iteratedFDeriv ℝ j (fun u => f (fun i => ρ * u i + σ * z i)) y‖ ≤
              C * (1 + ‖z‖^m) :=
        fun j hj => h_bound j (Nat.le_succ_of_le hj)
      exact IH hf' h_bound' u (hball hu)
    have h_fderiv_eq :
        fderiv ℝ
            (fun u =>
              iteratedFDeriv ℝ k' (fun y => ∫ z, f (fun i => ρ * y i + σ * z i) ∂γn) u) y =
          fderiv ℝ
            (fun u => ∫ z, iteratedFDeriv ℝ k' (fun y => f (fun i => ρ * y i + σ * z i)) u ∂γn) y :=
      Filter.EventuallyEq.fderiv_eq h_event
    -- Differentiate the right-hand integral at `y` (`hasFDerivAt_integral_cmm_ou` on `ball y ε`).
    have h_Dk_int_y : Integrable (fun z : Fin n → ℝ =>
        iteratedFDeriv ℝ k' (fun u => f (fun i => ρ * u i + σ * z i)) y) γn := by
      obtain ⟨Ck, mk, hmk_nn, hCk_int, hCk_bound⟩ := h_bound k' (Nat.le_succ k')
      have hfk : ContDiff ℝ k' f :=
        hf.of_le (by
          -- `k' ≤ k' + 2` (in `WithTop ℕ∞`), via the corresponding `Nat` inequality.
          refine WithTop.coe_le_coe.2 ?_
          exact (ENat.natCast_le_natCast).2 (Nat.le_add_right k' 2))
      have h_meas :
          AEStronglyMeasurable
              (fun z : Fin n → ℝ =>
                iteratedFDeriv ℝ k' (fun u => f (fun i => ρ * u i + σ * z i)) y) γn := by
        have h_cont : Continuous (fun z : Fin n → ℝ =>
            iteratedFDeriv ℝ k' (fun u => f (fun i => ρ * u i + σ * z i)) y) := by
          simpa using continuous_iteratedFDeriv_ou_integrand k' f hfk ρ σ y
        exact h_cont.aestronglyMeasurable
      refine Integrable.mono' hCk_int h_meas ?_
      filter_upwards with z
      exact hCk_bound z y hy
    obtain ⟨C, m, hm_nn, hC_int, hC_bound⟩ := h_bound (k' + 1) (le_rfl)
    have h_bound_yε :
        ∃ C m : ℝ, 0 ≤ m ∧
          Integrable (fun z : Fin n → ℝ => C * (1 + ‖z‖^m)) γn ∧
          ∀ z : Fin n → ℝ, ∀ u ∈ Metric.ball y ε,
            ‖iteratedFDeriv ℝ (k' + 1) (fun v => f (fun i => ρ * v i + σ * z i)) u‖ ≤
              C * (1 + ‖z‖^m) := by
      refine ⟨C, m, hm_nn, hC_int, ?_⟩
      intro z u hu
      exact hC_bound z u (hball hu)
    have h_hasFDerivAt :
        HasFDerivAt
          (fun u => ∫ z, iteratedFDeriv ℝ k' (fun v => f (fun i => ρ * v i + σ * z i)) u ∂γn)
          (∫ z, fderiv ℝ (fun u =>
              iteratedFDeriv ℝ k' (fun v => f (fun i => ρ * v i + σ * z i)) u) y ∂γn) y := by
      simpa using hasFDerivAt_integral_cmm_ou (k := k') f hf
        ρ σ y γn ε hε_pos h_Dk_int_y h_bound_yε
    have h_fderiv_rhs :
        fderiv ℝ
            (fun u => ∫ z, iteratedFDeriv ℝ k' (fun v => f (fun i => ρ * v i + σ * z i)) u ∂γn) y =
          ∫ z, fderiv ℝ (fun u =>
              iteratedFDeriv ℝ k' (fun v => f (fun i => ρ * v i + σ * z i)) u) y ∂γn :=
      h_hasFDerivAt.fderiv
    -- Rewrite both sides with `iteratedFDeriv_succ_eq_comp_left`.
    let Lₗᵢ :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k' + 1) => Fin n → ℝ) ℝ).symm
    have h_left :
        iteratedFDeriv ℝ (k' + 1) (fun y => ∫ z, f (fun i => ρ * y i + σ * z i) ∂γn) y =
          Lₗᵢ (fderiv ℝ (fun u =>
              iteratedFDeriv ℝ k' (fun y => ∫ z, f (fun i => ρ * y i + σ * z i) ∂γn) u) y) := by
      -- `iteratedFDeriv (k'+1) = L ∘ fderiv (iteratedFDeriv k')`
      have h :=
        congrArg (fun g => g y)
          (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ)
            (f := fun y => ∫ z, f (fun i => ρ * y i + σ * z i) ∂γn) (n := k'))
      simpa [Lₗᵢ, Function.comp_apply] using h
    have h_right_int :
        Lₗᵢ
            (∫ z, fderiv ℝ (fun u =>
                iteratedFDeriv ℝ k' (fun v => f (fun i => ρ * v i + σ * z i)) u) y ∂γn) =
          ∫ z, iteratedFDeriv ℝ (k' + 1) (fun v => f (fun i => ρ * v i + σ * z i)) y ∂γn := by
      -- commute `Lₗᵢ` with the integral, then use the succ formula for the integrand
      let L := Lₗᵢ.toContinuousLinearEquiv
      have h_comm :
          L (∫ z, fderiv ℝ (fun u =>
                iteratedFDeriv ℝ k' (fun v => f (fun i => ρ * v i + σ * z i)) u) y ∂γn) =
            ∫ z, L (fderiv ℝ (fun u =>
                iteratedFDeriv ℝ k' (fun v => f (fun i => ρ * v i + σ * z i)) u) y) ∂γn := by
        simpa using
          (ContinuousLinearEquiv.integral_comp_comm (μ := γn) (𝕜 := ℝ) L
            (fun z : Fin n → ℝ =>
              fderiv ℝ (fun u =>
                iteratedFDeriv ℝ k' (fun v => f (fun i => ρ * v i + σ * z i)) u) y)).symm
      have h_comm' :
          Lₗᵢ (∫ z, fderiv ℝ (fun u =>
                iteratedFDeriv ℝ k' (fun v => f (fun i => ρ * v i + σ * z i)) u) y ∂γn) =
            ∫ z, Lₗᵢ (fderiv ℝ (fun u =>
                iteratedFDeriv ℝ k' (fun v => f (fun i => ρ * v i + σ * z i)) u) y) ∂γn := by
        simpa [L] using h_comm
      refine h_comm'.trans ?_
      refine MeasureTheory.integral_congr_ae ?_
      refine ae_of_all _ (fun z => ?_)
      have hz :=
        congrArg (fun g => g y)
          (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ)
            (f := fun v => f (fun i => ρ * v i + σ * z i)) (n := k'))
      simpa [Lₗᵢ, Function.comp_apply] using hz.symm
    calc
      iteratedFDeriv ℝ (k' + 1) (fun y => ∫ z, f (fun i => ρ * y i + σ * z i) ∂γn) y
          = Lₗᵢ (fderiv ℝ (fun u =>
                iteratedFDeriv ℝ k' (fun y => ∫ z, f (fun i => ρ * y i + σ * z i) ∂γn) u) y) := h_left
      _ = Lₗᵢ (fderiv ℝ (fun u => ∫ z, iteratedFDeriv ℝ k' (fun y => f (fun i => ρ * y i + σ * z i)) u ∂γn) y) := by
            simp only [Nat.succ_eq_add_one, h_fderiv_eq]
      _ = Lₗᵢ (∫ z, fderiv ℝ (fun u =>
                iteratedFDeriv ℝ k' (fun v => f (fun i => ρ * v i + σ * z i)) u) y ∂γn) := by
            simp only [Nat.succ_eq_add_one, h_fderiv_rhs]
      _ = ∫ z, iteratedFDeriv ℝ (k' + 1) (fun v => f (fun i => ρ * v i + σ * z i)) y ∂γn := by
            simpa using h_right_int

/-- **Iterated derivatives commute with the O-U integral.** If `f` is `C^{k+1}` and the
derivatives of order `j ≤ k` of `y ↦ f(ρy + σz)` are bounded on `ball x 1` by integrable
polynomials `C (1 + ‖z‖^m)`, then
  `iteratedFDeriv ℝ k (∫ f(ρ· + σz) dγ) x = ∫ iteratedFDeriv ℝ k f(ρ· + σz) x dγ`
as continuous multilinear maps.

This is `iteratedFDeriv_ou_integral_CMM_eqOn_ball` at the centre of the ball. -/
lemma iteratedFDeriv_ou_integral_CMM_eq {n : ℕ} (k : ℕ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ (k + 1) f)
    (ρ σ : ℝ) (x : Fin n → ℝ)
    (γn : MeasureTheory.Measure (Fin n → ℝ))
    [_hγn : MeasureTheory.IsProbabilityMeasure γn]
    -- Polynomial bounds for all orders up to `k`, with integrable dominators
    (h_bound : ∀ j ≤ k, ∃ C m : ℝ, 0 ≤ m ∧
      Integrable (fun z : Fin n → ℝ => C * (1 + ‖z‖^m)) γn ∧
      ∀ z : Fin n → ℝ, ∀ y ∈ Metric.ball x 1,
        ‖iteratedFDeriv ℝ j (fun u => f (fun i => ρ * u i + σ * z i)) y‖ ≤
        C * (1 + ‖z‖^m)) :
    iteratedFDeriv ℝ k (fun y => ∫ z, f (fun i => ρ * y i + σ * z i) ∂γn) x =
    ∫ z, iteratedFDeriv ℝ k (fun y => f (fun i => ρ * y i + σ * z i)) x ∂γn := by
  have hx : x ∈ Metric.ball x (1:ℝ) := by simp only [Metric.mem_ball, dist_self, zero_lt_one]
  simpa using iteratedFDeriv_ou_integral_CMM_eqOn_ball k f hf ρ σ x γn h_bound x hx

/-- Evaluated form of `iteratedFDeriv_ou_integral_CMM_eq`: under the same bounds, and with the
derivative integrands integrable at `x`, evaluating at `m : Fin k → (Fin n → ℝ)` gives
  `(iteratedFDeriv ℝ k G x) m = ∫ (iteratedFDeriv ℝ k F_z x) m dγ`.
Evaluation commutes with the integral by `ContinuousMultilinearMap.integral_apply`. -/
lemma iteratedFDeriv_ou_integral_apply_eq {n : ℕ} (k : ℕ)
    (f : (Fin n → ℝ) → ℝ) (hf : ContDiff ℝ (k + 1) f)
    (ρ σ : ℝ) (x : Fin n → ℝ)
    (γn : MeasureTheory.Measure (Fin n → ℝ))
    [hγn : MeasureTheory.IsProbabilityMeasure γn]
    (m : Fin k → (Fin n → ℝ))
    -- Integrability and polynomial bounds for all orders up to `k`
    (h_int : ∀ j ≤ k, Integrable (fun z =>
      iteratedFDeriv ℝ j (fun y => f (fun i => ρ * y i + σ * z i)) x) γn)
    (h_bound : ∀ j ≤ k, ∃ C m : ℝ, 0 ≤ m ∧
      Integrable (fun z : Fin n → ℝ => C * (1 + ‖z‖^m)) γn ∧
      ∀ z : Fin n → ℝ, ∀ y ∈ Metric.ball x 1,
        ‖iteratedFDeriv ℝ j (fun u => f (fun i => ρ * u i + σ * z i)) y‖ ≤
        C * (1 + ‖z‖^m)) :
    iteratedFDeriv ℝ k (fun y => ∫ z, f (fun i => ρ * y i + σ * z i) ∂γn) x m =
    ∫ z, iteratedFDeriv ℝ k (fun y => f (fun i => ρ * y i + σ * z i)) x m ∂γn := by
  have h_cmm := iteratedFDeriv_ou_integral_CMM_eq k f hf ρ σ x γn h_bound
  rw [h_cmm]
  have h_k_int : Integrable (fun z =>
      iteratedFDeriv ℝ k (fun y => f (fun i => ρ * y i + σ * z i)) x) γn :=
    h_int k (le_refl k)
  exact ContinuousMultilinearMap.integral_apply h_k_int m

/-! ### Norms of `gradient'` and of iterated derivatives -/

/-- The sup norm of `gradient'` is bounded by the operator norm of `fderiv`.

For a `C¹` function `g : (Fin n → ℝ) → ℝ`, each component of `gradient' g y` equals
`fderiv ℝ g y (Pi.single i 1)`. Each `Pi.single i 1` has sup norm 1, so
`‖gradient' g y i‖ = ‖fderiv ℝ g y (Pi.single i 1)‖ ≤ ‖fderiv ℝ g y‖`.
Taking the sup over `i` gives `‖gradient' g y‖_∞ ≤ ‖fderiv ℝ g y‖`. -/
lemma norm_gradient_le_norm_fderiv {n : ℕ} (g : (Fin n → ℝ) → ℝ)
    (hg : ContDiff ℝ 1 g) (y : Fin n → ℝ) :
    ‖gradient' g y‖ ≤ ‖fderiv ℝ g y‖ := by
  apply pi_norm_le_iff_of_nonneg (norm_nonneg _) |>.mpr
  intro i
  let e_i : Fin n → ℝ := Pi.single i 1
  have h_eq : gradient' g y i = fderiv ℝ g y e_i :=
    gradient'_apply_eq_fderiv_pi_single g y (hg.differentiable one_ne_zero).differentiableAt i
  have h_single_norm : ‖e_i‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
    intro k
    simp only [e_i, Pi.single_apply]
    split_ifs <;> norm_num
  rw [h_eq]
  calc ‖fderiv ℝ g y e_i‖
      ≤ ‖fderiv ℝ g y‖ * ‖e_i‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℝ g y‖ * 1 := by gcongr
    _ = ‖fderiv ℝ g y‖ := mul_one _

/-- The sup norm of `gradient'` is bounded by the norm of `iteratedFDeriv ℝ 1`.

This follows from `norm_gradient_le_norm_fderiv` and `norm_iteratedFDeriv_one`. -/
lemma norm_gradient_le_norm_iteratedFDeriv_one {n : ℕ} (g : (Fin n → ℝ) → ℝ)
    (hg : ContDiff ℝ 1 g) (y : Fin n → ℝ) :
    ‖gradient' g y‖ ≤ ‖iteratedFDeriv ℝ 1 g y‖ := by
  calc ‖gradient' g y‖ ≤ ‖fderiv ℝ g y‖ := norm_gradient_le_norm_fderiv g hg y
    _ = ‖iteratedFDeriv ℝ 1 g y‖ := by rw [norm_iteratedFDeriv_one]

/-- `ContDiff` at a natural-number order `k` means the same whether the order is written
`(k : ℕ∞)` or `k`. -/
lemma contDiff_nat_coe {n k : ℕ} (f : (Fin n → ℝ) → ℝ) :
    ContDiff ℝ (k : ℕ∞) f ↔ ContDiff ℝ k f := by
  constructor
  · intro h; exact h
  · intro h; exact h

/-- The `k`-th iterated derivative of the `i`-th component of `gradient' g` has norm at most that of
the `(k+1)`-th iterated derivative of `g`, for `g` of class `C^{k+2}`. -/
lemma norm_iteratedFDeriv_gradient_le_iteratedFDeriv_succ {n k : ℕ}
    (g : (Fin n → ℝ) → ℝ) (hg : ContDiff ℝ (k + 2) g)
    (y : Fin n → ℝ) (i : Fin n) :
    ‖iteratedFDeriv ℝ k (fun x => gradient' g x i) y‖ ≤ ‖iteratedFDeriv ℝ (k + 1) g y‖ := by
  classical
  let v : Fin n → ℝ := Pi.single i 1
  have hv_norm : ‖v‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
    intro j
    simp only [v, Pi.single_apply]
    split_ifs <;> norm_num
  have hg_fderiv : ContDiff ℝ (k + 1) (fderiv ℝ g) :=
    hg.fderiv_right (by
      change (((k + 1 + 1 : ℕ) : WithTop ℕ∞) ≤ ((k + 2 : ℕ) : WithTop ℕ∞))
      simp [Nat.add_assoc])
  have hfun_eq :
      (fun x => gradient' g x i) = fun x => (ContinuousLinearMap.apply ℝ ℝ v) (fderiv ℝ g x) := by
    ext x
    have hg_c1 : ContDiff ℝ 1 g :=
      hg.of_le (by
        -- `1 ≤ k + 2` (in `WithTop ℕ∞`), proved via the corresponding `Nat` inequality.
        refine WithTop.coe_le_coe.2 ?_
        have hNat : (1 : ℕ) ≤ k + 2 := Nat.succ_le_succ (Nat.zero_le (k + 1))
        have hENat : (1 : ℕ∞) ≤ (k + 2 : ℕ∞) := (ENat.natCast_le_natCast).2 hNat
        simpa using hENat)
    simpa [v] using gradient'_apply_eq_fderiv_pi_single g x (hg_c1.differentiable one_ne_zero).differentiableAt i
  have h_iter_eq :
      iteratedFDeriv ℝ k (fun x => gradient' g x i) y =
        (ContinuousLinearMap.apply ℝ ℝ v).compContinuousMultilinearMap
          (iteratedFDeriv ℝ k (fderiv ℝ g) y) := by
    rw [hfun_eq]
    have h_cont : ContDiffAt ℝ (k + 1) (fun x => fderiv ℝ g x) y :=
      hg_fderiv.contDiffAt
    have hk_le : (k : WithTop ℕ∞) ≤ k + 1 := by simp only [self_le_add_right]
    change iteratedFDeriv ℝ k
        ((ContinuousLinearMap.apply ℝ ℝ v) ∘ fun x => fderiv ℝ g x) y =
      ((ContinuousLinearMap.apply ℝ ℝ v).compContinuousMultilinearMap
        (iteratedFDeriv ℝ k (fun x => fderiv ℝ g x) y))
    exact ContinuousLinearMap.iteratedFDeriv_comp_left
      (g := ContinuousLinearMap.apply ℝ ℝ v)
      (f := fun x => fderiv ℝ g x) h_cont hk_le
  have h_apply_bound : ‖ContinuousLinearMap.apply ℝ ℝ v‖ ≤ ‖v‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro L
    simp only [ContinuousLinearMap.apply_apply]
    calc ‖L v‖ ≤ ‖L‖ * ‖v‖ := ContinuousLinearMap.le_opNorm L v
      _ = ‖v‖ * ‖L‖ := mul_comm _ _
  have h_comp_bound :
      ‖(ContinuousLinearMap.apply ℝ ℝ v).compContinuousMultilinearMap
        (iteratedFDeriv ℝ k (fderiv ℝ g) y)‖
        ≤ ‖iteratedFDeriv ℝ k (fderiv ℝ g) y‖ := by
    have h1 := (ContinuousLinearMap.norm_compContinuousMultilinearMap_le
      (ContinuousLinearMap.apply ℝ ℝ v) (iteratedFDeriv ℝ k (fderiv ℝ g) y))
    have hv1 : ‖ContinuousLinearMap.apply ℝ ℝ v‖ ≤ 1 := le_trans h_apply_bound hv_norm
    have h1' : ‖ContinuousLinearMap.apply ℝ ℝ v‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ g) y‖
        ≤ ‖iteratedFDeriv ℝ k (fderiv ℝ g) y‖ := by
      have h_nn : 0 ≤ ‖iteratedFDeriv ℝ k (fderiv ℝ g) y‖ := norm_nonneg _
      calc ‖ContinuousLinearMap.apply ℝ ℝ v‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ g) y‖
          ≤ 1 * ‖iteratedFDeriv ℝ k (fderiv ℝ g) y‖ := by gcongr
        _ = ‖iteratedFDeriv ℝ k (fderiv ℝ g) y‖ := one_mul _
    exact h1.trans h1'
  have h_norm_fderiv :
      ‖iteratedFDeriv ℝ k (fderiv ℝ g) y‖ = ‖iteratedFDeriv ℝ (k + 1) g y‖ := by
    simpa using (norm_iteratedFDeriv_fderiv (f := g) (x := y) (n := k))
  calc
    ‖iteratedFDeriv ℝ k (fun x => gradient' g x i) y‖
        = ‖(ContinuousLinearMap.apply ℝ ℝ v).compContinuousMultilinearMap
            (iteratedFDeriv ℝ k (fderiv ℝ g) y)‖ := by rw [h_iter_eq]
    _ ≤ ‖iteratedFDeriv ℝ k (fderiv ℝ g) y‖ := h_comp_bound
    _ = ‖iteratedFDeriv ℝ (k + 1) g y‖ := h_norm_fderiv



end Gaussian
