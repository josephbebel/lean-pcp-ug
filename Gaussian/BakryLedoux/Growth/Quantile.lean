import Gaussian.Isoperimetry.Euclidean.Space
import Gaussian.Isoperimetry.StdNormalQuantile
import Gaussian.BakryLedoux.WeightedQuantile

/-!
# Growth of the Gaussian quantile transform

For `u : GaussianSpaceEuc n → ℝ` with uniform interior bounds `ε ≤ u ≤ 1 - ε`, the function
`v = Φ⁻¹ ∘ u` (with `Φ⁻¹ = stdNormalQuantile`) inherits polynomial growth of its value, gradient
and Hessian from those of `u`. These bounds feed the integrability estimates of the
Bakry–Ledoux argument.

## Main results

* `stdNormalQuantile_comp_polynomial_growth`: `v` is bounded.
* `stdNormalQuantile_comp_fderiv_polynomial_growth`: polynomial growth of `∇v`.
* `norm_iteratedFDeriv_two_stdNormalQuantile`: `‖D²Φ⁻¹(p)‖ ≤ |v| / φ(v)²` with `v = Φ⁻¹(p)`.
* `norm_iteratedFDeriv_two_comp_le`: the second-order chain-rule bound for `D²(g ∘ f)`.
* `stdNormalQuantile_comp_hess_polynomial_growth`: polynomial growth of `∇²v`.
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-- If `ε ≤ u x ≤ 1 - ε` for all `x`, with `0 < ε ≤ 1/2`, then `v = Φ⁻¹ ∘ u` satisfies a
polynomial growth bound `‖v x‖ ≤ C (1 + ‖x‖^m)`; in fact `v` is bounded, since
`|Φ⁻¹(u x)| ≤ |Φ⁻¹(ε)|`, and the proof takes `m = 0`. No smoothness of `u` is needed. -/
lemma stdNormalQuantile_comp_polynomial_growth {n : ℕ}
    (u : GaussianSpaceEuc n → ℝ)
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ 1/2)
    (hu_uniform_interior : ∀ x, ε ≤ u x ∧ u x ≤ 1 - ε) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖stdNormalQuantile (u x)‖ ≤ C * (1 + ‖x‖^m) := by
  -- With uniform interior bounds, |v| = |Φ⁻¹(u)| ≤ |Φ⁻¹(ε)| (a constant)
  let v_bound := |stdNormalQuantile ε| + 1
  refine ⟨v_bound + 1, 0, by positivity, le_refl 0, fun x => ?_⟩
  have hux := hu_uniform_interior x
  have hε_in : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε, by linarith⟩
  have hu_in : u x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hux.1], by linarith [hux.2]⟩
  have h1mε_in : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h_mono := stdNormalQuantile_strictMono_on
  have h_lower : stdNormalQuantile ε ≤ stdNormalQuantile (u x) :=
    h_mono.monotoneOn hε_in hu_in hux.1
  have h_upper : stdNormalQuantile (u x) ≤ stdNormalQuantile (1 - ε) :=
    h_mono.monotoneOn hu_in h1mε_in hux.2
  have h_sym : stdNormalQuantile (1 - ε) = -stdNormalQuantile ε :=
    stdNormalQuantile_one_sub ε hε (by linarith)
  rw [h_sym] at h_upper
  rw [Real.norm_eq_abs]
  have hv_abs : |stdNormalQuantile (u x)| ≤ |stdNormalQuantile ε| := by
    rw [abs_le]; constructor
    · calc -|stdNormalQuantile ε| ≤ stdNormalQuantile ε := neg_abs_le _
        _ ≤ stdNormalQuantile (u x) := h_lower
    · calc stdNormalQuantile (u x) ≤ -stdNormalQuantile ε := h_upper
        _ ≤ |stdNormalQuantile ε| := neg_le_abs _
  calc |stdNormalQuantile (u x)| ≤ |stdNormalQuantile ε| := hv_abs
    _ ≤ v_bound := by simp only [v_bound]; linarith
    _ ≤ v_bound + 1 := by linarith
    _ = (v_bound + 1) * 1 := by ring
    _ ≤ (v_bound + 1) * (1 + ‖x‖^(0 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simp only [rpow_zero, le_add_iff_nonneg_right, zero_le_one]

/-- If `u` is `C⁴`, `ε ≤ u ≤ 1 - ε` with `0 < ε ≤ 1/2`, and `‖∇u x‖ ≤ C (1 + ‖x‖^m)`, then
`∇v` has polynomial growth, where `v = Φ⁻¹ ∘ u`.

The chain rule gives `∇v = (1/φ(v)) · ∇u`, and `1/φ(v) ≤ √(2π) exp(Φ⁻¹(ε)²/2)` because
`|v| ≤ |Φ⁻¹(ε)|`. -/
lemma stdNormalQuantile_comp_fderiv_polynomial_growth {n : ℕ}
    (u : GaussianSpaceEuc n → ℝ)
    (hu_smooth : ContDiff ℝ 4 u)
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ 1/2)
    (hu_uniform_interior : ∀ x, ε ≤ u x ∧ u x ≤ 1 - ε)
    (hu_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖fderiv ℝ u x‖ ≤ C * (1 + ‖x‖^m)) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖fderiv ℝ (fun y => stdNormalQuantile (u y)) x‖ ≤ C * (1 + ‖x‖^m) := by
  -- With uniform interior, |v| ≤ |Φ⁻¹(ε)|, so 1/φ(v) ≤ √(2π)exp((Φ⁻¹(ε))²/2) = B
  obtain ⟨Cu, mu, hCu, hmu, hu_grad_bd⟩ := hu_grad_growth
  let v_max := |stdNormalQuantile ε|
  let inv_pdf_bound := Real.sqrt (2 * Real.pi) * Real.exp (v_max^2 / 2)
  refine ⟨inv_pdf_bound * Cu + 1, mu, by positivity, hmu, fun x => ?_⟩
  let v := fun y => stdNormalQuantile (u y)
  have hv_smooth : ContDiff ℝ 3 v := by
    rw [contDiff_iff_contDiffAt]; intro y
    have huy_in : u y ∈ Set.Ioo (0 : ℝ) 1 := by
      have huy := hu_uniform_interior y
      exact ⟨by linarith [huy.1], by linarith [huy.2]⟩
    have hq_at : ContDiffAt ℝ 3 stdNormalQuantile (u y) := stdNormalQuantile_contDiffAt huy_in 3
    have hu_at : ContDiffAt ℝ 3 u y := by
      have h3le4 : (3 : WithTop ℕ∞) ≤ (4 : WithTop ℕ∞) := by
        change @LE.le (WithTop ℕ∞) WithTop.instLE (3 : WithTop ℕ∞) (4 : WithTop ℕ∞)
        rw [WithTop.le_def]
        refine Or.inr ?_
        exact ⟨(3 : ℕ∞), (4 : ℕ∞), (by decide), rfl, rfl⟩
      exact hu_smooth.contDiffAt.of_le h3le4
    exact hq_at.comp y hu_at
  -- The inverse PDF factor is uniformly bounded
  have h_inv_pdf_bounded : ∀ y, (stdNormalPDF (v y))⁻¹ ≤ inv_pdf_bound := fun y => by
    -- |v y| ≤ v_max since u y ∈ [ε, 1-ε]
    have huy := hu_uniform_interior y
    have hε_in : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε, by linarith⟩
    have hu_in : u y ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [huy.1], by linarith [huy.2]⟩
    have h1mε_in : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h_mono := stdNormalQuantile_strictMono_on
    have h_lower : stdNormalQuantile ε ≤ v y := h_mono.monotoneOn hε_in hu_in huy.1
    have h_upper : v y ≤ stdNormalQuantile (1 - ε) := h_mono.monotoneOn hu_in h1mε_in huy.2
    have h_sym : stdNormalQuantile (1 - ε) = -stdNormalQuantile ε :=
      stdNormalQuantile_one_sub ε hε (by linarith)
    rw [h_sym] at h_upper
    have hv_abs : |v y| ≤ v_max := by
      rw [abs_le]; constructor
      · calc -v_max ≤ stdNormalQuantile ε := neg_abs_le _
          _ ≤ v y := h_lower
      · calc v y ≤ -stdNormalQuantile ε := h_upper
          _ ≤ |stdNormalQuantile ε| := neg_le_abs _
    -- (stdNormalPDF z)⁻¹ = √(2π) exp(z²/2), increasing in |z|
    simp only [stdNormalPDF]
    have h_sqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have h_exp_pos : 0 < Real.exp (-(v y)^2 / 2) := Real.exp_pos _
    rw [mul_inv, inv_inv]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt h_sqrt_pos)
    rw [← Real.exp_neg]
    simp only [neg_div, neg_neg]
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
    calc (v y)^2 = |v y|^2 := by rw [sq_abs]
      _ ≤ v_max^2 := sq_le_sq' (by linarith [abs_nonneg (v y)]) hv_abs
  -- Chain rule bound: ‖fderiv v x‖ ≤ (stdNormalPDF (v x))⁻¹ * ‖fderiv u x‖
  have h_chain : ‖fderiv ℝ v x‖ ≤ (stdNormalPDF (v x))⁻¹ * ‖fderiv ℝ u x‖ := by
    -- |deriv Φ⁻¹ (u x)| = 1/φ(Φ⁻¹(u x)) = 1/φ(v x) = (stdNormalPDF (v x))⁻¹
    have hux : u x ∈ Set.Ioo (0 : ℝ) 1 := by
      have hux_bd := hu_uniform_interior x
      exact ⟨by linarith [hux_bd.1], by linarith [hux_bd.2]⟩
    have hq_diff : DifferentiableAt ℝ stdNormalQuantile (u x) :=
      (stdNormalQuantile_contDiffAt hux 1).differentiableAt one_ne_zero
    have hu_diff : DifferentiableAt ℝ u x := hu_smooth.differentiable (by decide : (4 : WithTop ℕ∞) ≠ 0) x
    -- Chain rule: fderiv (g ∘ f) x = fderiv g (f x) ∘L fderiv f x
    have h_comp : fderiv ℝ v x = (fderiv ℝ stdNormalQuantile (u x)).comp (fderiv ℝ u x) :=
      fderiv_comp x hq_diff hu_diff
    rw [h_comp]
    calc ‖(fderiv ℝ stdNormalQuantile (u x)).comp (fderiv ℝ u x)‖
        ≤ ‖fderiv ℝ stdNormalQuantile (u x)‖ * ‖fderiv ℝ u x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ = (stdNormalPDF (stdNormalQuantile (u x)))⁻¹ * ‖fderiv ℝ u x‖ := by
          -- ‖fderiv stdNormalQuantile (u x)‖ = |deriv stdNormalQuantile (u x)| = (stdNormalPDF (v x))⁻¹
          congr 1
          rw [← toSpanSingleton_deriv, ContinuousLinearMap.norm_toSpanSingleton]
          rw [stdNormalQuantile_deriv_eq hux.1 hux.2]
          rw [Real.norm_eq_abs, abs_of_pos]
          · simp only [stdNormalPDF, mul_inv, inv_inv, neg_div, Real.exp_neg, inv_inv]
          · positivity
  calc ‖fderiv ℝ v x‖ ≤ (stdNormalPDF (v x))⁻¹ * ‖fderiv ℝ u x‖ := h_chain
    _ ≤ inv_pdf_bound * ‖fderiv ℝ u x‖ := by
        apply mul_le_mul_of_nonneg_right (h_inv_pdf_bounded x) (norm_nonneg _)
    _ ≤ inv_pdf_bound * (Cu * (1 + ‖x‖^mu)) := by
        apply mul_le_mul_of_nonneg_left (hu_grad_bd x); positivity
    _ = inv_pdf_bound * Cu * (1 + ‖x‖^mu) := by ring
    _ ≤ (inv_pdf_bound * Cu + 1) * (1 + ‖x‖^mu) := by
        nlinarith [Real.rpow_nonneg (norm_nonneg x) mu]

/-- `‖fderiv ℝ f x‖ = ‖iteratedFDeriv ℝ 1 f x‖`. -/
lemma norm_fderiv_eq_norm_iteratedFDeriv_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) :
    ‖fderiv ℝ f x‖ = ‖iteratedFDeriv ℝ 1 f x‖ := by
  simp

/-- For `p ∈ (0,1)`, `‖DΦ⁻¹(p)‖ = 1/φ(Φ⁻¹(p))`. -/
lemma norm_fderiv_stdNormalQuantile_eq (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ‖iteratedFDeriv ℝ 1 stdNormalQuantile p‖ = (stdNormalPDF (stdNormalQuantile p))⁻¹ := by
  rw [← norm_fderiv_eq_norm_iteratedFDeriv_one]
  -- fderiv of scalar function ℝ → ℝ: ‖fderiv f p‖ = |deriv f p|
  have hq_diff : DifferentiableAt ℝ stdNormalQuantile p :=
    (stdNormalQuantile_contDiffAt hp 1).differentiableAt one_ne_zero
  rw [← toSpanSingleton_deriv, ContinuousLinearMap.norm_toSpanSingleton]
  rw [stdNormalQuantile_deriv_eq hp.1 hp.2]
  -- `stdNormalQuantile_deriv_eq` gives `√(2π) exp(v²/2)`, which is `(stdNormalPDF v)⁻¹`.
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  simp only [stdNormalPDF, mul_inv, inv_inv]
  rw [neg_div, Real.exp_neg, inv_inv]

/-- For `p ∈ (0,1)` and `v = Φ⁻¹(p)`: `‖D²Φ⁻¹(p)‖ ≤ |v| · φ(v)⁻²`.

The second derivative is `(Φ⁻¹)''(p) = d/dp[1/φ(v)] = v/φ(v)²`, by the chain rule and
`φ'(v) = -v φ(v)`. -/
lemma norm_iteratedFDeriv_two_stdNormalQuantile (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ‖iteratedFDeriv ℝ 2 stdNormalQuantile p‖ ≤
      |stdNormalQuantile p| * (stdNormalPDF (stdNormalQuantile p))⁻¹^2 := by
  have hq_smooth := stdNormalQuantile_contDiffAt hp 2
  let v := stdNormalQuantile p
  have hpdf_pos := stdNormalPDF_pos v
  have hpdf_nz : stdNormalPDF v ≠ 0 := ne_of_gt hpdf_pos
  -- `(Φ⁻¹)'' = d/dp[1/φ(v)] = -φ(v)⁻² · φ'(v) · v'(p) = -φ(v)⁻² · (-v φ(v)) · φ(v)⁻¹ = v/φ(v)²`.
  have h_second_deriv_eq : deriv (fun q => (stdNormalPDF (stdNormalQuantile q))⁻¹) p =
      stdNormalQuantile p * (stdNormalPDF (stdNormalQuantile p))⁻¹^2 := by
    have hq_diff : DifferentiableAt ℝ stdNormalQuantile p :=
      (stdNormalQuantile_contDiffAt hp 2).differentiableAt (by norm_cast)
    have hpdf_diff : DifferentiableAt ℝ stdNormalPDF (stdNormalQuantile p) :=
      (stdNormalPDF_hasDerivAt (stdNormalQuantile p)).differentiableAt
    have hcomp_diff : DifferentiableAt ℝ (fun q => stdNormalPDF (stdNormalQuantile q)) p :=
      hpdf_diff.comp p hq_diff
    have hfunc_eq : (fun q => (stdNormalPDF (stdNormalQuantile q))⁻¹) =
        (fun q => stdNormalPDF (stdNormalQuantile q))⁻¹ := rfl
    rw [hfunc_eq]
    rw [deriv_inv'' hcomp_diff (ne_of_gt (stdNormalPDF_pos _))]
    have hcomp_eq : (fun q => stdNormalPDF (stdNormalQuantile q)) = stdNormalPDF ∘ stdNormalQuantile := rfl
    rw [hcomp_eq, deriv_comp p hpdf_diff hq_diff]
    rw [(stdNormalPDF_hasDerivAt (stdNormalQuantile p)).deriv]
    -- Convert stdNormalQuantile_deriv_eq to our form: deriv Φ⁻¹ p = (stdNormalPDF (Φ⁻¹ p))⁻¹
    have hderiv_eq : deriv stdNormalQuantile p = (stdNormalPDF (stdNormalQuantile p))⁻¹ := by
      rw [stdNormalQuantile_deriv_eq hp.1 hp.2]
      simp only [stdNormalPDF, mul_inv, inv_inv, neg_div, Real.exp_neg]
    rw [hderiv_eq]
    field_simp [hpdf_nz]
  apply ContinuousMultilinearMap.opNorm_le_bound
  · positivity
  intro m
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  simp only [smul_eq_mul, Real.norm_eq_abs]
  rw [abs_mul]
  -- The second derivative is v/φ(v)², so |iteratedDeriv 2 Φ⁻¹ p| = |v|/φ(v)²
  have h_itderiv : iteratedDeriv 2 stdNormalQuantile p =
      stdNormalQuantile p * (stdNormalPDF (stdNormalQuantile p))⁻¹^2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    -- deriv (deriv Φ⁻¹) = deriv (1/φ(Φ⁻¹(·)))
    have h_eq : ∀ᶠ q in nhds p, deriv stdNormalQuantile q =
        (stdNormalPDF (stdNormalQuantile q))⁻¹ := by
      filter_upwards [Ioo_mem_nhds hp.1 hp.2] with q hq
      -- Convert from √(2π) * exp(v²/2) to (stdNormalPDF v)⁻¹
      rw [stdNormalQuantile_deriv_eq hq.1 hq.2]
      simp only [stdNormalPDF, mul_inv, inv_inv, neg_div, Real.exp_neg]
    rw [Filter.EventuallyEq.deriv_eq h_eq]
    exact h_second_deriv_eq
  rw [h_itderiv, abs_mul]
  have hpow_nonneg : 0 ≤ (stdNormalPDF (stdNormalQuantile p))⁻¹^2 := sq_nonneg _
  rw [abs_of_nonneg hpow_nonneg]
  have hprod_eq : |∏ i : Fin 2, m i| = ∏ i : Fin 2, |m i| := Finset.abs_prod Finset.univ m
  rw [hprod_eq]
  have h_eq : (∏ i : Fin 2, |m i|) * (|stdNormalQuantile p| * (stdNormalPDF (stdNormalQuantile p))⁻¹^2) =
      |stdNormalQuantile p| * (stdNormalPDF (stdNormalQuantile p))⁻¹^2 * ∏ i : Fin 2, |m i| := by ring
  linarith [h_eq]

/-- Evaluation of a `Fin.cases` term at `1 : Fin 2`. -/
private lemma fin_cases_one_const : Fin.cases (1 : ℕ) (fun _ : Fin 1 => 1) (1 : Fin 2) = 1 := rfl

/-- Evaluation of a `dite` on `(0 : Fin 1) = default`. -/
private lemma dite_fin_default : (if _ : (0 : Fin 1) = default then 2 else 1) = 2 := rfl

/-- Second-order chain rule bound: for `g`, `f` that are `C²` at `f x` and `x`,
`‖D²(g∘f)(x)‖ ≤ ‖D²g(f x)‖ · ‖Df(x)‖² + ‖Dg(f x)‖ · ‖D²f(x)‖`.

This follows from the Faà di Bruno formula (`iteratedFDeriv_comp`) at order 2:
`D²(g∘f)(x)[m₀,m₁] = D²g(f x)[Df(x) m₀, Df(x) m₁] + Dg(f x)[D²f(x)[m₀,m₁]]`, one term for each
of the two ordered partitions of a two-element set. -/
lemma norm_iteratedFDeriv_two_comp_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {f : E → F} {x : E}
    (hg : ContDiffAt ℝ 2 g (f x)) (hf : ContDiffAt ℝ 2 f x) :
    ‖iteratedFDeriv ℝ 2 (g ∘ f) x‖ ≤
      ‖iteratedFDeriv ℝ 2 g (f x)‖ * ‖fderiv ℝ f x‖^2 +
      ‖fderiv ℝ g (f x)‖ * ‖iteratedFDeriv ℝ 2 f x‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound
  · apply add_nonneg
    · apply mul_nonneg (norm_nonneg _) (sq_nonneg _)
    · apply mul_nonneg (norm_nonneg _) (norm_nonneg _)
  intro m
  -- Faà di Bruno: `D²(g∘f)(x)[m] = D²g(f x)[Df x m₀, Df x m₁] + Dg(f x)[D²f x m]`.
  rw [iteratedFDeriv_comp hg hf (le_refl 2)]
  simp only [FormalMultilinearSeries.taylorComp, _root_.sum_apply]
  -- Triangle inequality over the two ordered partitions `{{0},{1}}` and `{{0,1}}`.
  calc ‖∑ c : OrderedFinpartition 2,
         (ftaylorSeries ℝ g (f x)).compAlongOrderedFinpartition (ftaylorSeries ℝ f x) c m‖
      ≤ ∑ c : OrderedFinpartition 2,
         ‖(ftaylorSeries ℝ g (f x)).compAlongOrderedFinpartition (ftaylorSeries ℝ f x) c m‖ :=
        norm_sum_le _ _
    _ ≤ ∑ c : OrderedFinpartition 2,
         (‖(ftaylorSeries ℝ g (f x)).compAlongOrderedFinpartition (ftaylorSeries ℝ f x) c‖ *
          ∏ i : Fin 2, ‖m i‖) := by
        apply Finset.sum_le_sum
        intro c _
        exact ((ftaylorSeries ℝ g (f x)).compAlongOrderedFinpartition (ftaylorSeries ℝ f x) c).le_opNorm m
    _ ≤ ∑ c : OrderedFinpartition 2,
         ((‖ftaylorSeries ℝ g (f x) c.length‖ * ∏ j : Fin c.length, ‖ftaylorSeries ℝ f x (c.partSize j)‖) *
          ∏ i : Fin 2, ‖m i‖) := by
        apply Finset.sum_le_sum
        intro c _
        have hprod : 0 ≤ ∏ i : Fin 2, ‖m i‖ := Finset.prod_nonneg (fun i _ => norm_nonneg (m i))
        apply mul_le_mul_of_nonneg_right _ hprod
        exact c.norm_compAlongOrderedFinpartition_le
          (ftaylorSeries ℝ g (f x) c.length) (fun m => ftaylorSeries ℝ f x (c.partSize m))
    _ = (‖iteratedFDeriv ℝ 2 g (f x)‖ * ‖fderiv ℝ f x‖^2 +
         ‖fderiv ℝ g (f x)‖ * ‖iteratedFDeriv ℝ 2 f x‖) * ∏ i : Fin 2, ‖m i‖ := by
        -- There are exactly 2 ordered partitions of 2:
        -- 1. extendLeft of atomic 1: length=2, partSize=[1,1]
        -- 2. extendMiddle 0 of atomic 1: length=1, partSize=[2]
        simp only [ftaylorSeries]
        let fDerivNorm (k : ℕ) : ℝ := ‖iteratedFDeriv ℝ k f x‖
        let gDerivNorm (k : ℕ) : ℝ := ‖iteratedFDeriv ℝ k g (f x)‖
        let partitionBound (c : OrderedFinpartition 2) : ℝ :=
          (gDerivNorm c.length *
              ∏ j : Fin c.length, fDerivNorm (c.partSize j)) *
            ∏ i : Fin 2, ‖m i‖
        change (∑ c : OrderedFinpartition 2, partitionBound c) =
          (‖iteratedFDeriv ℝ 2 g (f x)‖ * ‖fderiv ℝ f x‖ ^ 2 +
            ‖fderiv ℝ g (f x)‖ * ‖iteratedFDeriv ℝ 2 f x‖) *
              ∏ i : Fin 2, ‖m i‖
        rw [← (OrderedFinpartition.extendEquiv 1).sum_comp]
        let : Unique (Fin (OrderedFinpartition.atomic 1).length) := by
          rw [OrderedFinpartition.atomic_length]
          infer_instance
        simp only [Fintype.sum_sigma, Fintype.sum_unique,
          OrderedFinpartition.default_eq, Fintype.sum_option]
        have hprod :
            (∏ x_1 : Fin 2,
                ‖iteratedFDeriv ℝ (Fin.cases (motive := fun _ : Fin 2 => ℕ) 1 (fun _ : Fin 1 => 1) x_1) f x‖) =
              ‖fderiv ℝ f x‖ ^ 2 := by
          simp [Fin.prod_univ_two, pow_two]
          have hcases :
              Fin.cases (motive := fun _ : Fin 2 => ℕ) 1 (fun _ : Fin 1 => 1) (1 : Fin 2) = 1 := by
            simpa using
              (Fin.cases_succ' (motive := fun _ : Fin 2 => ℕ)
                (zero := (1 : ℕ)) (succ := fun _ : Fin 1 => (1 : ℕ)) (i := 0) (h := by decide))
          have hn : ‖iteratedFDeriv ℝ 1 f x‖ = ‖fderiv ℝ f x‖ :=
            norm_iteratedFDeriv_one (f := f) (x := x)
          rw [hcases]
          calc
            ‖iteratedFDeriv ℝ 1 f x‖ * ‖iteratedFDeriv ℝ 1 f x‖
                = ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 1 f x‖ := by rw [hn]
            _ = ‖fderiv ℝ f x‖ * ‖fderiv ℝ f x‖ := by rw [hn]
        have hng : ‖iteratedFDeriv ℝ 1 g (f x)‖ = ‖fderiv ℝ g (f x)‖ :=
          norm_iteratedFDeriv_one (f := g) (x := f x)
        simp
        have hprod' :
            (∏ x_1 : Fin 2,
                ‖iteratedFDeriv ℝ (Fin.cases (motive := fun _ : Fin 2 => ℕ) 1 (fun _ : Fin 1 => 1) x_1) f x‖) =
              ‖fderiv ℝ f x‖ ^ 2 := by
          exact hprod
        have hng' : ‖iteratedFDeriv ℝ 1 g (f x)‖ = ‖fderiv ℝ g (f x)‖ := by
          exact hng
        have hupd : (Function.update (fun _ : Fin 2 => (1 : ℕ)) 0 2) 0 = 2 := by simp
        have hmulprod :
            ‖iteratedFDeriv ℝ 2 g (f x)‖ *
                (∏ x_1 : Fin 2, ‖iteratedFDeriv ℝ (Fin.cases 1 (fun x => 1) x_1) f x‖) =
              ‖iteratedFDeriv ℝ 2 g (f x)‖ * ‖fderiv ℝ f x‖ ^ 2 := by
          rw [hprod']
        have hmulprodX :
            (‖iteratedFDeriv ℝ 2 g (f x)‖ *
                  (∏ x_1 : Fin 2, ‖iteratedFDeriv ℝ (Fin.cases 1 (fun x => 1) x_1) f x‖)) *
                (‖m 0‖ * ‖m 1‖) =
              (‖iteratedFDeriv ℝ 2 g (f x)‖ * ‖fderiv ℝ f x‖ ^ 2) * (‖m 0‖ * ‖m 1‖) := by
          exact congrArg (fun (t : ℝ) => t * (‖m 0‖ * ‖m 1‖)) hmulprod
        have hngX :
            ‖iteratedFDeriv ℝ 1 g (f x)‖ * ‖iteratedFDeriv ℝ (Function.update (fun x => 1) 0 2 0) f x‖ *
                (‖m 0‖ * ‖m 1‖) =
              ‖fderiv ℝ g (f x)‖ * ‖iteratedFDeriv ℝ (Function.update (fun x => 1) 0 2 0) f x‖ *
                (‖m 0‖ * ‖m 1‖) := by
          exact
            congrArg
              (fun (t : ℝ) =>
                t * ‖iteratedFDeriv ℝ (Function.update (fun x => 1) 0 2 0) f x‖ * (‖m 0‖ * ‖m 1‖))
              hng'
        have hsum :
            ( (‖iteratedFDeriv ℝ 2 g (f x)‖ *
                    (∏ x_1 : Fin 2, ‖iteratedFDeriv ℝ (Fin.cases 1 (fun x => 1) x_1) f x‖)) *
                  (‖m 0‖ * ‖m 1‖) +
                ‖iteratedFDeriv ℝ 1 g (f x)‖ *
                    ‖iteratedFDeriv ℝ (Function.update (fun x => 1) 0 2 0) f x‖ *
                  (‖m 0‖ * ‖m 1‖) ) =
              ( ‖iteratedFDeriv ℝ 2 g (f x)‖ * ‖fderiv ℝ f x‖ ^ 2 * (‖m 0‖ * ‖m 1‖) +
                ‖fderiv ℝ g (f x)‖ *
                    ‖iteratedFDeriv ℝ (Function.update (fun x => 1) 0 2 0) f x‖ *
                  (‖m 0‖ * ‖m 1‖) ) := by
          exact congrArg₂ (· + ·) hmulprodX hngX
        simp only [partitionBound]
        unfold OrderedFinpartition.extendLeft
          OrderedFinpartition.extendMiddle OrderedFinpartition.atomic
        simp only [Nat.reduceAdd, Fin.prod_univ_one,
          Fin.prod_univ_two, Fin.cons_zero, Fin.cons_one]
        have hupdateAny (j : Fin 1) :
            (Function.update (fun _ : Fin 1 => (1 : ℕ)) j 2) 0 = 2 := by
          have hj : j = 0 := Subsingleton.elim _ _
          subst j
          exact Function.update_self 0 2 (fun _ : Fin 1 => (1 : ℕ))
        rw [hupdateAny]
        simp only [fDerivNorm, gDerivNorm]
        have hprodPair :
            ‖iteratedFDeriv ℝ 1 f x‖ * ‖iteratedFDeriv ℝ 1 f x‖ =
              ‖fderiv ℝ f x‖ ^ 2 := by
          have hn : ‖iteratedFDeriv ℝ 1 f x‖ = ‖fderiv ℝ f x‖ :=
            norm_iteratedFDeriv_one (f := f) (x := x)
          calc
            _ = ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 1 f x‖ := by rw [hn]
            _ = ‖fderiv ℝ f x‖ * ‖fderiv ℝ f x‖ := by rw [hn]
            _ = ‖fderiv ℝ f x‖ ^ 2 := by ring
        rw [hprodPair, hng]
        ring

/-- `(1 + t^a)² ≤ 4(1 + t^(2a))` for `t ≥ 0`, `a ≥ 0`. -/
lemma sq_one_add_rpow_le (t a : ℝ) (ht : 0 ≤ t) (ha : 0 ≤ a) :
    (1 + t^a)^2 ≤ 4 * (1 + t^(2*a)) := by
  by_cases ht1 : t ≤ 1
  · -- When t ≤ 1: t^a ≤ 1, so (1 + t^a)² ≤ 4 ≤ 4(1 + t^(2a))
    have hta : t^a ≤ 1 := Real.rpow_le_one ht ht1 ha
    have h1 : (1 + t^a)^2 ≤ 4 := by nlinarith [Real.rpow_nonneg ht a]
    have h2 : 0 ≤ t^(2*a) := Real.rpow_nonneg ht (2*a)
    linarith
  · -- When t > 1: (1 + t^a)² ≤ (2t^a)² = 4t^(2a) ≤ 4(1 + t^(2a))
    push Not at ht1
    have hta_ge : 1 ≤ t^a := Real.one_le_rpow (le_of_lt ht1) ha
    have h1 : (1 + t^a)^2 ≤ (2 * t^a)^2 := by nlinarith
    have h2 : (2 * t^a)^2 = 4 * (t^a)^2 := by ring
    have h3 : (t^a)^2 = t^(2*a) := by
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_of_lt ht1)
      rw [sq, ← Real.rpow_add ht_pos]
      ring_nf
    have h4 : 0 ≤ t^(2*a) := Real.rpow_nonneg ht (2*a)
    linarith

/-- `(Cu (1 + ‖x‖^mu))² ≤ 8 Cu² (1 + ‖x‖^m)` when `0 ≤ mu` and `2 mu ≤ m`. -/
private lemma sq_growth_absorb
    {α : Type*} [SeminormedAddCommGroup α]
    (x : α) (Cu mu m : ℝ)
    (hmu : 0 ≤ mu) (h_2mu_le_m : 2 * mu ≤ m) :
    (Cu * (1 + ‖x‖^mu))^2 ≤ 8 * Cu^2 * (1 + ‖x‖^m) := by
  have h1 : (1 + ‖x‖^mu)^2 ≤ 4 * (1 + ‖x‖^(2*mu)) :=
    sq_one_add_rpow_le ‖x‖ mu (norm_nonneg _) hmu
  have h2 : 1 + ‖x‖^(2*mu) ≤ 2 * (1 + ‖x‖^m) :=
    one_add_rpow_le_two_mul (norm_nonneg _) (by linarith) h_2mu_le_m
  calc
    (Cu * (1 + ‖x‖^mu))^2 = Cu^2 * (1 + ‖x‖^mu)^2 := by ring
    _ ≤ Cu^2 * (4 * (1 + ‖x‖^(2*mu))) := by nlinarith
    _ ≤ Cu^2 * (4 * (2 * (1 + ‖x‖^m))) := by nlinarith
    _ = 8 * Cu^2 * (1 + ‖x‖^m) := by ring

/-- `Cu2 (1 + ‖x‖^mu2) ≤ 2 Cu2 (1 + ‖x‖^m)` when `0 ≤ mu2 ≤ m` and `Cu2 > 0`. -/
private lemma lin_growth_absorb
    {α : Type*} [SeminormedAddCommGroup α]
    (x : α) (Cu2 mu2 m : ℝ)
    (hCu2 : 0 < Cu2) (hmu2 : 0 ≤ mu2) (h_mu2_le_m : mu2 ≤ m) :
    Cu2 * (1 + ‖x‖^mu2) ≤ 2 * Cu2 * (1 + ‖x‖^m) := by
  have h3 : 1 + ‖x‖^mu2 ≤ 2 * (1 + ‖x‖^m) :=
    one_add_rpow_le_two_mul (norm_nonneg _) hmu2 h_mu2_le_m
  calc
    Cu2 * (1 + ‖x‖^mu2) ≤ Cu2 * (2 * (1 + ‖x‖^m)) :=
      mul_le_mul_of_nonneg_left h3 (le_of_lt hCu2)
    _ = 2 * Cu2 * (1 + ‖x‖^m) := by ring

/-- `(8A + 2B) t ≤ (8(A + B) + 1) t` for `t ≥ 0`, `B ≥ 0`. -/
private lemma coeff_absorb_with_plus_one
    (A B t : ℝ) (ht : 0 ≤ t) (hB : 0 ≤ B) :
    (8 * A + 2 * B) * t ≤ (8 * (A + B) + 1) * t := by
  have hcoef : 8 * A + 2 * B ≤ 8 * (A + B) + 1 := by nlinarith
  exact mul_le_mul_of_nonneg_right hcoef ht

/-- If `u` is `C⁴`, `ε ≤ u ≤ 1 - ε` with `0 < ε ≤ 1/2`, and both `‖∇u‖` and `‖∇²u‖` have
polynomial growth, then `∇²v` has polynomial growth, where `v = Φ⁻¹ ∘ u`.

By `norm_iteratedFDeriv_two_comp_le`,
`‖∇²v‖ ≤ |(Φ⁻¹)''(u)| · ‖∇u‖² + |(Φ⁻¹)'(u)| · ‖∇²u‖`, and both derivative factors of `Φ⁻¹` are
uniformly bounded because `|v| ≤ |Φ⁻¹(ε)|`. -/
lemma stdNormalQuantile_comp_hess_polynomial_growth {n : ℕ}
    (u : GaussianSpaceEuc n → ℝ)
    (hu_smooth : ContDiff ℝ 4 u)
    (ε : ℝ) (hε : 0 < ε) (hε_half : ε ≤ 1/2)
    (hu_uniform_interior : ∀ x, ε ≤ u x ∧ u x ≤ 1 - ε)
    (hu_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖fderiv ℝ u x‖ ≤ C * (1 + ‖x‖^m))
    (hu_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (1 + ‖x‖^m)) :
    ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ 2 (fun y => stdNormalQuantile (u y)) x‖ ≤ C * (1 + ‖x‖^m) := by
  -- `‖∇²v‖ ≤ |(Φ⁻¹)''(u)| ‖∇u‖² + |(Φ⁻¹)'(u)| ‖∇²u‖`, with `(Φ⁻¹)'' = v/φ(v)²` and
  -- `(Φ⁻¹)' = 1/φ(v)`, both bounded since `|v| ≤ |Φ⁻¹(ε)|`.
  obtain ⟨Cu, mu, hCu, hmu, hu_grad_bd⟩ := hu_grad_growth
  obtain ⟨Cu2, mu2, hCu2, hmu2, hu_hess_bd⟩ := hu_hess_growth
  let v_max := |stdNormalQuantile ε|
  let inv_pdf_bound := Real.sqrt (2 * Real.pi) * Real.exp (v_max^2 / 2)
  -- Second derivative of Φ⁻¹ is bounded by v_max * inv_pdf_bound² when |v| ≤ v_max
  let second_deriv_bound := v_max * inv_pdf_bound^2
  -- The exponent `2 max(mu, mu2)` absorbs the squared gradient term.
  let m := 2 * max mu mu2
  refine ⟨8 * (second_deriv_bound * Cu^2 + inv_pdf_bound * Cu2) + 1, m, by positivity,
          by linarith [hmu, hmu2, le_max_left mu mu2, le_max_right mu mu2], fun x => ?_⟩

  -- Get bounds on v using uniform interior
  let v : GaussianSpaceEuc n → ℝ := fun y => stdNormalQuantile (u y)
  have hux := hu_uniform_interior x
  have hε_in : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε, by linarith⟩
  have hu_in : u x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hux.1], by linarith [hux.2]⟩
  have h1mε_in : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h_mono := stdNormalQuantile_strictMono_on
  have h_lower : stdNormalQuantile ε ≤ v x := h_mono.monotoneOn hε_in hu_in hux.1
  have h_upper : v x ≤ stdNormalQuantile (1 - ε) := h_mono.monotoneOn hu_in h1mε_in hux.2
  have h_sym : stdNormalQuantile (1 - ε) = -stdNormalQuantile ε :=
    stdNormalQuantile_one_sub ε hε (by linarith)
  rw [h_sym] at h_upper
  have hv_abs : |v x| ≤ v_max := by
    rw [abs_le]; constructor
    · calc -v_max ≤ stdNormalQuantile ε := neg_abs_le _
        _ ≤ v x := h_lower
    · calc v x ≤ -stdNormalQuantile ε := h_upper
        _ ≤ |stdNormalQuantile ε| := neg_le_abs _

  -- The first derivative 1/φ(v) is bounded by inv_pdf_bound
  have h_first_deriv_bd : (stdNormalPDF (v x))⁻¹ ≤ inv_pdf_bound := by
    simp only [stdNormalPDF]
    have h_sqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    rw [mul_inv, inv_inv]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt h_sqrt_pos)
    rw [← Real.exp_neg]
    simp only [neg_div, neg_neg]
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
    calc (v x)^2 = |v x|^2 := by rw [sq_abs]
      _ ≤ v_max^2 := sq_le_sq' (by linarith [abs_nonneg (v x)]) hv_abs

  -- The second derivative |v|/φ(v)² is bounded by second_deriv_bound
  have h_inv_pdf_nonneg : 0 ≤ (stdNormalPDF (v x))⁻¹ := inv_nonneg.mpr (stdNormalPDF_nonneg _)
  have h_inv_pdf_bound_nonneg : 0 ≤ inv_pdf_bound := by
    simp only [inv_pdf_bound]
    apply mul_nonneg (Real.sqrt_nonneg _) (Real.exp_nonneg _)
  have h_second_deriv_bd : |v x| * (stdNormalPDF (v x))⁻¹^2 ≤ second_deriv_bound := by
    calc |v x| * (stdNormalPDF (v x))⁻¹^2
        ≤ v_max * (stdNormalPDF (v x))⁻¹^2 := by
            apply mul_le_mul_of_nonneg_right hv_abs (sq_nonneg _)
      _ ≤ v_max * inv_pdf_bound^2 := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            apply sq_le_sq.mpr
            rw [abs_of_nonneg h_inv_pdf_nonneg, abs_of_nonneg h_inv_pdf_bound_nonneg]
            exact h_first_deriv_bd

  -- Bound on ‖∇u x‖ using growth hypothesis
  have h_grad_u_bd : ‖fderiv ℝ u x‖ ≤ Cu * (1 + ‖x‖^mu) := hu_grad_bd x

  -- Bound on ‖∇²u x‖ using growth hypothesis
  have h_hess_u_bd : ‖iteratedFDeriv ℝ 2 u x‖ ≤ Cu2 * (1 + ‖x‖^mu2) := hu_hess_bd x

  -- Second-order chain rule for `Φ⁻¹ ∘ u` (`norm_iteratedFDeriv_two_comp_le`).
  have h_chain_hess : ‖iteratedFDeriv ℝ 2 (fun y => stdNormalQuantile (u y)) x‖ ≤
      |v x| * (stdNormalPDF (v x))⁻¹^2 * ‖fderiv ℝ u x‖^2 +
      (stdNormalPDF (v x))⁻¹ * ‖iteratedFDeriv ℝ 2 u x‖ := by
    have hq_smooth : ContDiffAt ℝ 2 stdNormalQuantile (u x) :=
      stdNormalQuantile_contDiffAt hu_in 2
    have hu_smooth_at : ContDiffAt ℝ 2 u x := hu_smooth.contDiffAt.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)
    calc ‖iteratedFDeriv ℝ 2 (fun y => stdNormalQuantile (u y)) x‖
        ≤ ‖iteratedFDeriv ℝ 2 stdNormalQuantile (u x)‖ * ‖fderiv ℝ u x‖^2 +
          ‖fderiv ℝ stdNormalQuantile (u x)‖ * ‖iteratedFDeriv ℝ 2 u x‖ := by
            apply norm_iteratedFDeriv_two_comp_le hq_smooth hu_smooth_at
      _ ≤ (|v x| * (stdNormalPDF (v x))⁻¹^2) * ‖fderiv ℝ u x‖^2 +
          (stdNormalPDF (v x))⁻¹ * ‖iteratedFDeriv ℝ 2 u x‖ := by
            apply add_le_add
            · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
              exact norm_iteratedFDeriv_two_stdNormalQuantile (u x) hu_in
            · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
              -- ‖fderiv stdNormalQuantile (u x)‖ = 1/φ(v x)
              have h := norm_fderiv_stdNormalQuantile_eq (u x) hu_in
              rw [norm_fderiv_eq_norm_iteratedFDeriv_one, h]

  -- Combine with the growth bounds on `∇u`, `∇²u` and the bounds on the derivatives of `Φ⁻¹`.


  calc ‖iteratedFDeriv ℝ 2 (fun y => stdNormalQuantile (u y)) x‖
      ≤ |v x| * (stdNormalPDF (v x))⁻¹^2 * ‖fderiv ℝ u x‖^2 +
        (stdNormalPDF (v x))⁻¹ * ‖iteratedFDeriv ℝ 2 u x‖ := h_chain_hess
    _ ≤ second_deriv_bound * ‖fderiv ℝ u x‖^2 +
        inv_pdf_bound * ‖iteratedFDeriv ℝ 2 u x‖ := by
          apply add_le_add
          · apply mul_le_mul_of_nonneg_right h_second_deriv_bd (sq_nonneg _)
          · apply mul_le_mul_of_nonneg_right h_first_deriv_bd (norm_nonneg _)
    _ ≤ second_deriv_bound * (Cu * (1 + ‖x‖^mu))^2 +
        inv_pdf_bound * (Cu2 * (1 + ‖x‖^mu2)) := by
          apply add_le_add
          · apply mul_le_mul_of_nonneg_left _ (by positivity)
            have h_grad_nonneg : 0 ≤ ‖fderiv ℝ u x‖ := norm_nonneg _
            apply sq_le_sq.mpr
            rw [abs_of_nonneg h_grad_nonneg, abs_of_nonneg]
            · exact h_grad_u_bd
            · nlinarith [Real.rpow_nonneg (norm_nonneg x) mu]
          · apply mul_le_mul_of_nonneg_left h_hess_u_bd (by positivity)
    _ ≤ (8 * (second_deriv_bound * Cu^2 + inv_pdf_bound * Cu2) + 1) * (1 + ‖x‖^m) := by
            have h_2mu_le_m : 2 * mu ≤ m := by simp only [m]; nlinarith [le_max_left mu mu2]
            have h_mu2_le_m : mu2 ≤ m := by
              simp only [m]; have := le_max_right mu mu2; linarith
            have h_sq : (Cu * (1 + ‖x‖^mu))^2 ≤ 8 * Cu^2 * (1 + ‖x‖^m) := by
              exact sq_growth_absorb x Cu mu m hmu h_2mu_le_m
            have h_lin : Cu2 * (1 + ‖x‖^mu2) ≤ 2 * Cu2 * (1 + ‖x‖^m) := by
              exact lin_growth_absorb x Cu2 mu2 m hCu2 hmu2 h_mu2_le_m
            have hm_pos : 0 ≤ 1 + ‖x‖^m := by linarith [Real.rpow_nonneg (norm_nonneg x) m]
            have hB_nonneg : 0 ≤ inv_pdf_bound * Cu2 := by
              exact mul_nonneg (by positivity) (le_of_lt hCu2)
            have hcoef_eq :
                8 * second_deriv_bound * Cu^2 + 2 * inv_pdf_bound * Cu2 =
                  8 * (second_deriv_bound * Cu^2) + 2 * (inv_pdf_bound * Cu2) := by ring
            calc second_deriv_bound * (Cu * (1 + ‖x‖^mu))^2 +
                   inv_pdf_bound * (Cu2 * (1 + ‖x‖^mu2))
                ≤ second_deriv_bound * (8 * Cu^2 * (1 + ‖x‖^m)) +
                 inv_pdf_bound * (2 * Cu2 * (1 + ‖x‖^m)) := by
                    apply add_le_add
                    · exact mul_le_mul_of_nonneg_left h_sq (by positivity)
                    · exact mul_le_mul_of_nonneg_left h_lin (by positivity)
              _ = (8 * second_deriv_bound * Cu^2 + 2 * inv_pdf_bound * Cu2) * (1 + ‖x‖^m) := by ring
              _ ≤ (8 * (second_deriv_bound * Cu^2 + inv_pdf_bound * Cu2) + 1) * (1 + ‖x‖^m) := by
                    simpa [hcoef_eq] using
                      (coeff_absorb_with_plus_one
                        (A := second_deriv_bound * Cu^2) (B := inv_pdf_bound * Cu2)
                        (t := 1 + ‖x‖^m) hm_pos hB_nonneg)

end Gaussian
