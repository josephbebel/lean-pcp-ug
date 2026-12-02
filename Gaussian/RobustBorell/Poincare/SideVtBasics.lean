import Gaussian.RobustBorell.Poincare.SideHermiteGrowth

/-!
# Basic regularity of `v_t` under a uniform interior hypothesis

For `v_t = Φ⁻¹ ∘ P_t f` with `f` smooth and uniformly bounded away from `0` and `1`: `v_t` and its
coordinate derivatives are in `L²(γ)`, `v_t` is `C¹`, and the affine approximation
`affineOfExpectedGradient v` is in `L²(γ)`.
-/

namespace Gaussian.RobustBorell

open Classical
open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- If `ε ≤ f ≤ 1 - ε` with `0 < ε ≤ 1/2`, then `v_t t f` takes values in
`[Φ⁻¹(ε), Φ⁻¹(1 - ε)]` and so is in `L²(γ)`. -/
lemma memLp_v_t_two_of_uniformInterior
    (t : ℝ) (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (ε : ℝ) (hε : 0 < ε) (_hε_half : ε ≤ 1 / 2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε) :
    MemLp (v_t t f) 2 (gaussianPi n) := by
  classical
  -- Pointwise bound: `P_t f ∈ [ε, 1-ε]`.
  have hPt : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Icc ε (1 - ε) := by
    intro x
    have hx := ornsteinUhlenbeck'_mem_Icc (n := n) (t := t) (f := f) (a := ε) (b := 1 - ε)
      (hf := hf_uniform_interior) (hf_meas := hf_meas) x
    exact ⟨hx.1, hx.2⟩

  have hε_lt1 : ε < 1 := uniformInterior_eps_lt_one hε _hε_half
  have h1mε_pos : 0 < 1 - ε := uniformInterior_one_sub_pos hε _hε_half
  have h1mε_lt1 : 1 - ε < 1 := uniformInterior_one_sub_lt_one hε

  have hv_bdd : ∀ x, v_t t f x ∈ Set.Icc (stdNormalQuantile ε) (stdNormalQuantile (1 - ε)) := by
    intro x
    have hx := hPt x
    have hp0 : 0 < ornsteinUhlenbeck' n t f x := by
      exact lt_of_lt_of_le hε hx.1
    have hp1 : ornsteinUhlenbeck' n t f x < 1 := by
      exact lt_of_le_of_lt hx.2 h1mε_lt1
    have hqε0 : 0 < ε := hε
    have hqε1 : ε < 1 := hε_lt1
    have hq1mε0 : 0 < 1 - ε := h1mε_pos
    have hq1mε1 : 1 - ε < 1 := h1mε_lt1

    have hlow : stdNormalQuantile ε ≤ stdNormalQuantile (ornsteinUhlenbeck' n t f x) := by
      refine stdNormalQuantile_monotone_on ε (ornsteinUhlenbeck' n t f x)
        hqε0 hqε1 hp0 hp1 ?_
      exact hx.1
    have hupp : stdNormalQuantile (ornsteinUhlenbeck' n t f x) ≤ stdNormalQuantile (1 - ε) := by
      refine stdNormalQuantile_monotone_on (ornsteinUhlenbeck' n t f x) (1 - ε)
        hp0 hp1 hq1mε0 hq1mε1 ?_
      exact hx.2
    simpa [v_t, v_t', Function.comp_apply] using ⟨hlow, hupp⟩

  have hv_meas : Measurable (v_t t f) :=
    DerivativeLowerBound.measurable_v_t (n := n) t f hf_meas

  have hv_ae : ∀ᵐ x ∂gaussianPi n,
      v_t t f x ∈ Set.Icc (stdNormalQuantile ε) (stdNormalQuantile (1 - ε)) :=
    Filter.Eventually.of_forall hv_bdd

  exact MeasureTheory.memLp_of_bounded (μ := gaussianPi n) (a := stdNormalQuantile ε)
      (b := stdNormalQuantile (1 - ε)) hv_ae hv_meas.aestronglyMeasurable 2

/-- For `t > 0` and `f` that is `C²`, `[0,1]`-valued, uniformly interior and has polynomially
growing gradient, each `∂ᵢ(v_t t f)` is in `L²(γ)`; indeed `|∂ᵢ v_t| ≤ k_t`. -/
lemma memLp_grad_v_t_two_of_uniformInterior
    (t : ℝ) (ht : 0 < t) (f : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (ε : ℝ) (hε : 0 < ε) (_hε_half : ε ≤ 1 / 2)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε)
    (i : Fin n) :
    MemLp (fun x => gradient' (v_t t f) x i) 2 (gaussianPi n) := by
  classical
  -- `P_t f` takes values in `(0,1)`, as the gradient bound `|∂ᵢ v_t| ≤ k_t` requires.
  have hPt_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo (0 : ℝ) 1 :=
    ornsteinUhlenbeck'_mem_Ioo_of_uniformInterior (n := n) (t := t) (f := f)
      hf_meas (ε := ε) (hε := hε) hf_uniform_interior
  have hf_interior : ∀ x, 0 < f x ∧ f x < 1 :=
    strictInterior_of_uniformInterior (n := n) (f := f) (ε := ε) hε hf_uniform_interior

  have habs : ∀ x j, |gradient' (v_t t f) x j| ≤ k_t t :=
    abs_gradient_v_t_le_k_t_of_halfspace_extremality_smooth (n := n) (t := t) ht (f := f)
      (hf_smooth := hf_smooth) (hf_bound := fun x => ⟨(hf_range x).1, (hf_range x).2⟩)
      (hf_grad_growth := hf_grad_growth) (hf_interior := hPt_interior)

  have hmeas : Measurable (fun x => gradient' (v_t t f) x i) :=
    measurable_gradient_v_t (n := n) (f := f) (t := t)
      (hf := hf_range)
      (hf_interior := hf_interior)
      (ht := ht)
      (hf_smooth := hf_smooth)
      (hf_meas := hf_meas)
      (hf_grad_growth := hf_grad_growth)
      (i := i)

  refine MeasureTheory.MemLp.of_bound (μ := gaussianPi n) (p := (2 : ENNReal))
      hmeas.aestronglyMeasurable (k_t t) ?_
  refine Filter.Eventually.of_forall (fun x => ?_)
  -- `‖∂ᵢ v_t‖ ≤ k_t t` from `|∂ᵢ v_t| ≤ k_t t`.
  simpa [Real.norm_eq_abs] using (habs x i)

/-- `v_t t f` is `C¹` under the standard smoothness, range, and uniform interior hypotheses. -/
lemma contDiff_v_t_of_uniformInterior
    (t : ℝ) (ht : 0 < t) (f : (Fin n → ℝ) → ℝ)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (ε : ℝ) (hε : 0 < ε)
    (hf_uniform_interior : ∀ x, ε ≤ f x ∧ f x ≤ 1 - ε) :
    ContDiff ℝ 1 (v_t t f) := by
  exact contDiff_v_t (n := n) (f := f) (t := t) (hf := hf_range)
    (hf_interior := strictInterior_of_uniformInterior (n := n) (f := f) (ε := ε) hε hf_uniform_interior)
    (ht := ht) (hf_smooth := hf_smooth) (hf_grad_growth := hf_grad_growth)

/-- `x ↦ affineOfExpectedGradient v(x)` is in `L^2(γ)` for every `v`, since it is affine. -/
lemma memLp_affineOfExpectedGradient_two (v : (Fin n → ℝ) → ℝ) :
    MemLp (affineOfExpectedGradient (n := n) v) 2 (gaussianPi n) := by
  classical
  have hcoord (i : Fin n) : MemLp (fun x : Fin n → ℝ => x i) 2 (gaussianPi n) :=
    memLp_coord_gaussianPi (n := n) i
  have hsum : MemLp (fun x : Fin n → ℝ => ∑ i : Fin n, x i * expectedGradient (n := n) v i)
      2 (gaussianPi n) := by
    refine MeasureTheory.memLp_finsetSum (p := (2 : ENNReal)) (μ := gaussianPi n) Finset.univ ?_
    intro i hi
    have hi' : MemLp (fun x : Fin n → ℝ => (expectedGradient (n := n) v i) * x i)
        2 (gaussianPi n) := (hcoord i).const_smul (expectedGradient (n := n) v i)
    simpa [smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using hi'
  have hconst : MemLp (fun _ : Fin n → ℝ => expectedValue (n := n) v) 2 (gaussianPi n) := by
    simpa using
      (MeasureTheory.memLp_const (p := (2 : ENNReal)) (μ := gaussianPi n) (expectedValue (n := n) v))
  change MemLp
    (fun x : Fin n → ℝ =>
      (∑ i : Fin n, x i * expectedGradient (n := n) v i) + expectedValue (n := n) v)
    2 (gaussianPi n)
  refine MemLp.ae_eq ?_ (hsum.add hconst)
  exact Filter.Eventually.of_forall (fun x => by simp [Pi.add_apply])

/-- Integrability of the squared deviation from the affine approximation, derived from `L^2`. -/
lemma integrable_sq_sub_affineOfExpectedGradient
    (v : (Fin n → ℝ) → ℝ) (hv_L2 : MemLp v 2 (gaussianPi n)) :
    Integrable
      (fun x : Fin n → ℝ => (v x - affineOfExpectedGradient (n := n) v x) ^ 2)
      (gaussianPi n) := by
  have h_aff : MemLp (affineOfExpectedGradient (n := n) v) 2 (gaussianPi n) :=
    memLp_affineOfExpectedGradient_two (n := n) v
  have hsub : MemLp (fun x => v x - affineOfExpectedGradient (n := n) v x) 2 (gaussianPi n) :=
    hv_L2.sub h_aff
  -- Convert `L^2` to integrability of the square.
  simpa [sub_eq_add_neg] using (MeasureTheory.MemLp.integrable_sq (μ := gaussianPi n) hsub)


end

end Gaussian.RobustBorell
