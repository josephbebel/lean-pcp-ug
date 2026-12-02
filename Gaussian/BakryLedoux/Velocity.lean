import Gaussian.BakryLedoux.CoefficientPointwise
import Gaussian.BakryLedoux.CoefficientIntegrated
import Gaussian.BakryLedoux.CoefficientRegularity
import Gaussian.BakryLedoux.WeightedQuantile
import Gaussian.Isoperimetry.Profile
import Gaussian.Isoperimetry.StdNormalQuantile
import Gaussian.Borell.GradientBounds.DifferentialRules

/-!
# The velocity term of the Bobkov functional

For `u = P_t f`, the time derivative of the Bobkov integrand `√(I(u)² + |∇u|²)` has numerator
`bobkovVelocity f t = I(u)·I'(u)·Lu + ⟨∇u, ∇Lu⟩`. This file rewrites the weighted term
`I·I'·Lu / √(I² + |∇u|²)` in the quantile variable `v = Φ⁻¹(u)` as `-v·Lu / √(1 + |∇v|²)`
(`weighted_velocity_term_eq`) and turns its integral into a carré du champ by Gaussian
integration by parts (`weighted_velocity_ibp`).
-/

open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

/-- Algebraic form of `weighted_velocity_term_eq`. For `0 < u < 1`, `v = Φ⁻¹(u)`, `I = I(u)`,
`I' = -v` and `W = 1/√(I² + |∇u|²)` (set to `0` when `I² + |∇u|² ≤ 0`), the relation
`|∇u|² = φ(v)²·|∇v|²` (a hypothesis here) gives
  `I * I' * Lu * W = -v·Lu / √(1 + |∇v|²)`. -/
lemma weighted_velocity_term_eq_of_grad_rel (ux : ℝ) (vx : ℝ) (Lu : ℝ)
    (gradNorm_sq : ℝ) (gradV_sq : ℝ)
    (hu_interior : 0 < ux ∧ ux < 1)
    (hv_def : vx = stdNormalQuantile ux)
    (hgrad_rel : gradNorm_sq = (stdNormalPDF vx)^2 * gradV_sq)
    (hgradV_nonneg : 0 ≤ gradV_sq) :
    let I := gaussianIsoProfile ux
    let I' := -vx
    let W := if I^2 + gradNorm_sq > 0 then 1 / Real.sqrt (I^2 + gradNorm_sq) else 0
    I * I' * Lu * W = -vx * Lu / Real.sqrt (1 + gradV_sq) := by
  intro I I' W

  -- Step 1: I = φ(v) where φ = stdNormalPDF
  have hu_mem : ux ∈ Set.Ioo 0 1 := ⟨hu_interior.1, hu_interior.2⟩
  have hI_eq : I = stdNormalPDF vx := by
    rw [hv_def]
    exact gaussianIsoProfile_of_mem_Ioo hu_mem

  -- Step 2: φ(v) > 0
  have hφ_pos : stdNormalPDF vx > 0 := stdNormalPDF_pos vx
  have hφ_ne : stdNormalPDF vx ≠ 0 := ne_of_gt hφ_pos

  -- Step 3: I² + gradNorm_sq = φ²·(1 + gradV_sq) > 0
  have hsum_eq : I^2 + gradNorm_sq = (stdNormalPDF vx)^2 * (1 + gradV_sq) := by
    rw [hI_eq, hgrad_rel]
    ring

  have h1_plus_pos : 0 < 1 + gradV_sq := by linarith

  have hsum_pos : I^2 + gradNorm_sq > 0 := by
    rw [hsum_eq]
    exact mul_pos (sq_pos_of_pos hφ_pos) h1_plus_pos

  -- Step 4: W = 1/(φ(v)·√(1 + gradV_sq))
  have hW_eq : W = 1 / (stdNormalPDF vx * Real.sqrt (1 + gradV_sq)) := by
    simp only [W]
    rw [ite_eq_left hsum_pos, hsum_eq]
    rw [Real.sqrt_mul (sq_nonneg _)]
    rw [Real.sqrt_sq (le_of_lt hφ_pos)]

  calc I * I' * Lu * W
      = stdNormalPDF vx * (-vx) * Lu * (1 / (stdNormalPDF vx * Real.sqrt (1 + gradV_sq))) := by
        rw [hI_eq, hW_eq]
    _ = -vx * Lu / Real.sqrt (1 + gradV_sq) := by field_simp

/-- The weighted velocity term in the quantile variable.

Let `f` be `C⁵` with polynomially growing derivatives up to order 4, `u = P_t f`, and assume
`0 < u(x) < 1`. With `v = Φ⁻¹ ∘ u` and `W = 1/√(I(u)² + |∇u|²)` (set to `0` when that sum is not
positive), the term `I(u)·I'(u)·Lu·W` at `x` equals `-v·Lu / √(1 + |∇v|²)`. The proof uses
`I(u) = φ(v)`, `I'(u) = -v` and `|∇u|² = φ(v)²·|∇v|²`. -/
lemma weighted_velocity_term_eq {n : ℕ} (f : GaussianSpaceEuc n → ℝ) (t : ℝ)
    (x : GaussianSpaceEuc n)
    (hf_smooth : ContDiff ℝ 5 f)
    (hf_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖eGrad f y i‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j y, ‖eGrad (fun z => eGrad f z i) y j‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_third_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k y, ‖eGrad (fun z => eGrad (fun w => eGrad f w i) z j) y k‖ ≤ C * (1 + ‖y.ofLp‖^m))
    (hf_fourth_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ i j k l y, ‖eGrad (fun z => eGrad (fun w => eGrad (fun v => eGrad f v i) w j) z k) y l‖ ≤
        C * (1 + ‖y.ofLp‖^m))
    (hu_interior : 0 < ornsteinUhlenbeckEuc n t f x ∧
      ornsteinUhlenbeckEuc n t f x < 1) :
    let u := ornsteinUhlenbeckEuc n t f
    let v := fun y => stdNormalQuantile (u y)
    let I := gaussianIsoProfile (u x)
    let I' := -v x
    let Lu := ouGeneratorEuc u x
    let gradNorm_sq := ∑ i : Fin n, (eGrad u x i)^2
    let W := if I^2 + gradNorm_sq > 0 then 1 / Real.sqrt (I^2 + gradNorm_sq) else 0
    let gradV_sq := ∑ i : Fin n, (eGrad v x i)^2
    I * I' * Lu * W = -v x * Lu / Real.sqrt (1 + gradV_sq) := by
  intro u v I I' Lu gradNorm_sq W gradV_sq

  -- gradV_sq is a sum of squares, hence ≥ 0
  have hgradV_nonneg : 0 ≤ gradV_sq := Finset.sum_nonneg (fun i _ => sq_nonneg _)

  -- `|∇u|² = φ(v)²·|∇v|²`, from the chain rule for `v = Φ⁻¹ ∘ u` and
  -- `(Φ⁻¹)'(p) = 1/φ(Φ⁻¹(p))` for `p ∈ (0,1)`.
  have hgrad_rel : gradNorm_sq = (stdNormalPDF (v x))^2 * gradV_sq := by

    -- The derivative of `stdNormalQuantile` at `u x`
    have hu_mem : u x ∈ Set.Ioo 0 1 := ⟨hu_interior.1, hu_interior.2⟩
    have hderiv_quant : deriv stdNormalQuantile (u x) =
        Real.sqrt (2 * Real.pi) * Real.exp ((stdNormalQuantile (u x))^2 / 2) :=
      stdNormalQuantile_deriv_eq hu_interior.1 hu_interior.2

    -- This equals 1/stdNormalPDF(v x)
    have hφ_pos : stdNormalPDF (v x) > 0 := stdNormalPDF_pos (v x)
    have hφ_ne : stdNormalPDF (v x) ≠ 0 := ne_of_gt hφ_pos
    have hderiv_eq_inv : deriv stdNormalQuantile (u x) = 1 / stdNormalPDF (v x) := by
      rw [hderiv_quant]
      simp only [stdNormalPDF]
      -- v x = stdNormalQuantile (u x), so the exponents cancel
      have hv_eq : v x = stdNormalQuantile (u x) := rfl
      rw [← hv_eq]
      rw [one_div, inv_eq_one_div]
      field_simp
      rw [← Real.exp_add]
      norm_num

    -- Chain rule, rearranged: `eGrad u x i = φ(v x) * eGrad v x i`
    have hegrad_rel : ∀ i, eGrad u x i = stdNormalPDF (v x) * eGrad v x i := by
      intro i
      -- `u` is `C⁴` and `Φ⁻¹` is smooth on `(0,1)`, so the chain rule applies at `x`.
      have hu_c4 : ContDiff ℝ 4 u :=
        ornsteinUhlenbeckEuc_contDiff_higher f hf_smooth hf_growth hf_grad_growth
          hf_hess_growth hf_third_growth hf_fourth_growth t
      have hu_c1 : ContDiff ℝ 1 u := hu_c4.of_le (by norm_num)
      have hquant_diffAt : DifferentiableAt ℝ stdNormalQuantile (u x) :=
        (stdNormalQuantile_contDiffAt hu_mem 1).differentiableAt (by simp)
      have h_toLp_smooth : ContDiff ℝ ⊤ (WithLp.toLp (p := 2) (V := Fin n → ℝ)) :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff
      have hg_c1 : ContDiff ℝ 1 (fun y : Fin n → ℝ => u (WithLp.toLp 2 y)) :=
        hu_c1.comp (h_toLp_smooth.of_le (withTopNatInf_le_top (1 : WithTop ℕ∞)))
      have hg_diffAt : DifferentiableAt ℝ (fun y : Fin n → ℝ => u (WithLp.toLp 2 y)) x.ofLp :=
        (hg_c1.differentiable (by simp)) x.ofLp
      have hchain_grad :
          gradient' (fun y : Fin n → ℝ => stdNormalQuantile (u (WithLp.toLp 2 y))) x.ofLp i =
            deriv stdNormalQuantile (u x) *
              gradient' (fun y : Fin n → ℝ => u (WithLp.toLp 2 y)) x.ofLp i := by
        -- Chain rule for the coordinate gradient' at `x.ofLp`
        change gradient' (stdNormalQuantile ∘ fun y : Fin n → ℝ => u (WithLp.toLp 2 y))
            x.ofLp i =
          deriv stdNormalQuantile (u x) *
            gradient' (fun y : Fin n → ℝ => u (WithLp.toLp 2 y)) x.ofLp i
        exact gradient_comp (n := n) stdNormalQuantile
          (fun y : Fin n → ℝ => u (WithLp.toLp 2 y))
          x.ofLp i (by simpa using hquant_diffAt) hg_diffAt
      have hchain : eGrad v x i = deriv stdNormalQuantile (u x) * eGrad u x i := by
        simpa [v, eGrad, Function.comp] using hchain_grad
      have hchain' : eGrad v x i = (1 / stdNormalPDF (v x)) * eGrad u x i := by
        simpa [hderiv_eq_inv] using hchain
      have hmul : stdNormalPDF (v x) * eGrad v x i = eGrad u x i := by
        calc
          stdNormalPDF (v x) * eGrad v x i
              = stdNormalPDF (v x) * ((1 / stdNormalPDF (v x)) * eGrad u x i) := by
                  rw [hchain']
          _ = (stdNormalPDF (v x) * (1 / stdNormalPDF (v x))) * eGrad u x i := by ring
          _ = eGrad u x i := by
              simp [one_div, hφ_ne]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmul.symm

    -- Square both sides and sum
    simp only [gradNorm_sq, gradV_sq]
    conv_lhs => arg 2; ext i; rw [hegrad_rel i]
    simp only [mul_pow]
    rw [← Finset.mul_sum]

  exact weighted_velocity_term_eq_of_grad_rel (u x) (v x) Lu gradNorm_sq gradV_sq
    hu_interior rfl hgrad_rel hgradV_nonneg

/-- Gaussian integration by parts for the weighted velocity term: for `v` of class `C³` and `u`
of class `C²`, with polynomially growing values and first and second derivatives,
  `∫ (v/√(1+|∇v|²))·Lu dγ = -∫ Γ(v/√(1+|∇v|²), u) dγ`,
where `v/√(1+|∇v|²)` is `weightedQuantile v` and `Γ(·, u)` is
`carreduChamp_weightedQuantile_u u v`. This turns the `I·I'·Lu·W` term into a carré du champ. -/
lemma weighted_velocity_ibp {n : ℕ} (u v : GaussianSpaceEuc n → ℝ)
    (hv_smooth : ContDiff ℝ 3 v) (hu_smooth : ContDiff ℝ 2 u)
    (hv_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖v x‖ ≤ C * (1 + ‖x‖^m))
    (hv_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖fderiv ℝ v x‖ ≤ C * (1 + ‖x‖^m))
    (hv_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖iteratedFDeriv ℝ 2 v x‖ ≤ C * (1 + ‖x‖^m))
    (hu_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖u x‖ ≤ C * (1 + ‖x‖^m))
    (hu_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖fderiv ℝ u x‖ ≤ C * (1 + ‖x‖^m))
    (hu_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (1 + ‖x‖^m)) :
    ∫ x, (weightedQuantile v x) * ouGeneratorEuc u x ∂gaussianMeasureEuc n =
      -∫ x, carreduChamp_weightedQuantile_u u v x ∂gaussianMeasureEuc n := by
  -- `integral_mul_ouGeneratorEuc` with `f = weightedQuantile v`, `g = u`
  -- Smoothness of `weightedQuantile v`
  have hwQ_smooth : ContDiff ℝ 1 (weightedQuantile v) :=
    weightedQuantile_contDiff v hv_smooth

  -- Growth bounds for `weightedQuantile v`
  have hwQ_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖weightedQuantile v x‖ ≤ C * (1 + ‖x‖^m) :=
    weightedQuantile_growth v hv_growth

  have hwQ_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖fderiv ℝ (weightedQuantile v) x‖ ≤ C * (1 + ‖x‖^m) :=
    weightedQuantile_grad_growth v hv_smooth hv_growth hv_grad_growth hv_hess_growth

  -- The integration-by-parts identity
  have h_ibp := integral_mul_ouGeneratorEuc (weightedQuantile v) u
    hwQ_smooth hu_smooth hwQ_growth hu_growth hwQ_grad_growth hu_grad_growth hu_hess_growth

  -- Identify the carré du champ with `carreduChampEuc_weightedQuantile_eq`
  rw [h_ibp]
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  exact carreduChampEuc_weightedQuantile_eq u v hv_smooth x

/-- The velocity of the Bobkov integrand: the numerator of `d/dt √(I(u)² + |∇u|²)` for
`u = P_t f`.

This numerator is `I(u) · I'(u) · ∂_t u + ⟨∇u, ∇(∂_t u)⟩`. With `∂_t u = Lu` it is
`I(u) · I'(u) · Lu + ⟨∇u, ∇Lu⟩`, which is the expression defined here, with `I'(u) = -Φ⁻¹(u)`. -/
noncomputable def bobkovVelocity {n : ℕ} (f : GaussianSpaceEuc n → ℝ) (t : ℝ)
    (x : GaussianSpaceEuc n) : ℝ :=
  let u := ornsteinUhlenbeckEuc n t f
  let I := gaussianIsoProfile (u x)
  let v := stdNormalQuantile (u x)
  -- I'(u) = -v where v = Φ⁻¹(u)
  let I' := -v
  -- Lu = ouGeneratorEuc applied to u
  let Lu := ouGeneratorEuc u x
  -- ⟨∇u, ∇Lu⟩ = Σᵢ (∂ᵢu)(∂ᵢLu)
  let gradU_dot_gradLu := ∑ i : Fin n, eGrad u x i * eGrad (ouGeneratorEuc u) x i
  I * I' * Lu + gradU_dot_gradLu

end Gaussian
