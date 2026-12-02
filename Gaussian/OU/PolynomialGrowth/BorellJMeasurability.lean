import Gaussian.OU.PolynomialGrowth.BorellJ
import Gaussian.OU.PolynomialGrowth.PathDerivatives
import Gaussian.Borell.J.Derivatives
import Gaussian.OU.Continuous

/-!
# Measurability and growth of the Borell path integrand

Measurability of `borellJ (P_t f x) (P_t g y)` and of the time derivative of `P_t f`, a
polynomial bound on `∂_t P_t f`, and measurability of the derivative integrand used to
differentiate the Borell path `R_t` under the integral.
-/

open Finset
namespace Gaussian

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

/-- `0 ≤ 1 + ‖z‖^m` for any `m`. -/
private lemma one_plus_rpow_nonneg {n : ℕ} (z : Fin n → ℝ) (m : ℝ) :
    0 ≤ 1 + ‖z‖ ^ m := by
  have := Real.rpow_nonneg (norm_nonneg z) m
  linarith

/-- If `0 ≤ f x ≤ 1`, then `‖f x‖ ≤ 1`. -/
private lemma norm_le_one_of_mem_unit_interval {α : Type*} (f : α → ℝ) (x : α)
    (hf : 0 ≤ f x ∧ f x ≤ 1) : ‖f x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hf.1, hf.2]

/-- `|ρ| * ‖x‖ + kmax ≤ (|ρ| + kmax) * (1 + ‖x‖)` when all terms are nonneg. -/
private lemma rho_kmax_bound (ρ kmax : ℝ) {n : ℕ} (x : Fin n → ℝ)
    (hρ : 0 ≤ |ρ|) (hk : 0 ≤ kmax) :
    |ρ| * ‖x‖ + kmax ≤ (|ρ| + kmax) * (1 + ‖x‖) := by
  have hx : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith [hx, hρ, hk]

/-- The constant `C0` is bounded by `C0' * (1 + ‖x‖^m)`, where `A := |ρ| * ‖x‖`,
`C0 := 1 + 2^m * A^m + 2^m` and `C0' := 1 + 2^m + 2^m * |ρ|^m`. -/
private lemma c0_bound_c0_prime {n : ℕ} (ρ : ℝ) (x : Fin n → ℝ) (m : ℝ) :
    let A := |ρ| * ‖x‖
    let C0 := 1 + (2 : ℝ) ^ m * A ^ m + (2 : ℝ) ^ m
    let C0' := 1 + (2 : ℝ) ^ m + (2 : ℝ) ^ m * |ρ| ^ m
    C0 ≤ C0' * (1 + ‖x‖ ^ m) := by
  intro A C0 C0'
  have hA_pow : A ^ m = |ρ| ^ m * ‖x‖ ^ m := by
    have hρ_nonneg : 0 ≤ |ρ| := abs_nonneg _
    have hx_nonneg : 0 ≤ ‖x‖ := norm_nonneg _
    simpa [A, mul_comm, mul_left_comm, mul_assoc] using (mul_rpow hρ_nonneg hx_nonneg (z := m))
  have hC0_eq :
      C0 = (1 + (2 : ℝ) ^ m) + (2 : ℝ) ^ m * |ρ| ^ m * ‖x‖ ^ m := by
    simp only [C0, hA_pow]; ring
  have hC0_le' :
      (1 + (2 : ℝ) ^ m) + (2 : ℝ) ^ m * |ρ| ^ m * ‖x‖ ^ m ≤
        ((1 + (2 : ℝ) ^ m) + (2 : ℝ) ^ m * |ρ| ^ m) * (1 + ‖x‖ ^ m) := by
    have hx_pow_nonneg : 0 ≤ ‖x‖ ^ m := Real.rpow_nonneg (norm_nonneg _) _
    have hdiff :
        ((1 + (2 : ℝ) ^ m) + (2 : ℝ) ^ m * |ρ| ^ m) * (1 + ‖x‖ ^ m) -
            ((1 + (2 : ℝ) ^ m) + (2 : ℝ) ^ m * |ρ| ^ m * ‖x‖ ^ m) =
          (2 : ℝ) ^ m * |ρ| ^ m + (1 + (2 : ℝ) ^ m) * ‖x‖ ^ m := by ring
    have hdiff_nonneg :
        0 ≤ (2 : ℝ) ^ m * |ρ| ^ m + (1 + (2 : ℝ) ^ m) * ‖x‖ ^ m := by positivity
    linarith [hdiff, hdiff_nonneg]
  simpa only [C0', hC0_eq] using hC0_le'

/-- Polynomial degree transition: `(1 + r^m) * (1 + r) ≤ 4 * (1 + r^(m+1))`. -/
private lemma polynomial_degree_lift {n : ℕ} (x : Fin n → ℝ) (m : ℝ) (hm : 0 ≤ m) :
    (1 + ‖x‖ ^ m) * (1 + ‖x‖) ≤ 4 * (1 + ‖x‖ ^ (m + 1)) := by
  have h1 : 1 + ‖x‖ ^ m ≤ 2 * (1 + ‖x‖ ^ (m + 1)) :=
    one_add_rpow_le_two_mul_one_add_rpow_succ hm (by positivity : 0 ≤ ‖x‖)
  have h2 : ‖x‖ * (1 + ‖x‖ ^ m) ≤ 2 * (1 + ‖x‖ ^ (m + 1)) :=
    r_mul_one_add_rpow_le_two_mul_one_add_rpow_succ hm (by positivity : 0 ≤ ‖x‖)
  calc (1 + ‖x‖ ^ m) * (1 + ‖x‖)
      = (1 + ‖x‖ ^ m) + ‖x‖ * (1 + ‖x‖ ^ m) := by ring
    _ ≤ 2 * (1 + ‖x‖ ^ (m + 1)) + 2 * (1 + ‖x‖ ^ (m + 1)) := add_le_add h1 h2
    _ = 4 * (1 + ‖x‖ ^ (m + 1)) := by ring


/-- For `0 < ρ < 1` and `C³` functions `f, g` with values in `[0,1]` such that `P_s f` and
`P_s g` take values in `(0,1)`, the map `xy ↦ borellJ (P_s f x) (P_s g y) ρ` on
`Fin n → ℝ × ℝ` (with `x = (xy ·).1`, `y = (xy ·).2`) is a.e. strongly measurable for every
measure.

The map is continuous: `P_s f` and `P_s g` are continuous, and `borellJ` is continuous on
`(0,1) × (0,1)`. -/
lemma aestronglymeasurable_borellJ_ornsteinUhlenbeck {n : ℕ} (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (f g : (Fin n → ℝ) → ℝ) (s : ℝ)
    (hf_bound : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg_bound : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hPf_bounds : ∀ xy : Fin n → ℝ × ℝ, 0 < ornsteinUhlenbeck' n s f (fun i => (xy i).1) ∧
                        ornsteinUhlenbeck' n s f (fun i => (xy i).1) < 1)
    (hPg_bounds : ∀ xy : Fin n → ℝ × ℝ, 0 < ornsteinUhlenbeck' n s g (fun i => (xy i).2) ∧
                        ornsteinUhlenbeck' n s g (fun i => (xy i).2) < 1)
    (hf_smooth : ContDiff ℝ 3 f) (hg_smooth : ContDiff ℝ 3 g)
    (μ : MeasureTheory.Measure (Fin n → ℝ × ℝ)) :
    MeasureTheory.AEStronglyMeasurable
      (fun xy : Fin n → ℝ × ℝ =>
        borellJ (ornsteinUhlenbeck' n s f (fun i => (xy i).1))
                (ornsteinUhlenbeck' n s g (fun i => (xy i).2)) ρ) μ := by
  -- The function is continuous as a composition of continuous functions:
  -- xy ↦ (x_coords xy, y_coords xy) ↦ (P_s f(x_coords), P_s g(y_coords)) ↦ borellJ
  have hf_cont : Continuous f := hf_smooth.continuous
  have hg_cont : Continuous g := hg_smooth.continuous
  -- f and g are bounded by 1 in norm (they're in [0,1])
  have hf_norm_bound : ∀ x, ‖f x‖ ≤ 1 := fun x => norm_le_one_of_mem_unit_interval f x (hf_bound x)
  have hg_norm_bound : ∀ x, ‖g x‖ ≤ 1 := fun x => norm_le_one_of_mem_unit_interval g x (hg_bound x)
  have h_Pf_cont : Continuous (fun xy : Fin n → ℝ × ℝ =>
      ornsteinUhlenbeck' n s f (fun i => (xy i).1)) := by
    apply (ornsteinUhlenbeck'_continuous s f hf_cont hf_norm_bound).comp
    exact continuous_pi fun i => (continuous_apply i).fst
  have h_Pg_cont : Continuous (fun xy : Fin n → ℝ × ℝ =>
      ornsteinUhlenbeck' n s g (fun i => (xy i).2)) := by
    apply (ornsteinUhlenbeck'_continuous s g hg_cont hg_norm_bound).comp
    exact continuous_pi fun i => (continuous_apply i).snd
  -- The range is contained in (0,1)×(0,1) by hPf_bounds and hPg_bounds
  have h_range : ∀ xy : Fin n → ℝ × ℝ, (ornsteinUhlenbeck' n s f (fun i => (xy i).1),
                        ornsteinUhlenbeck' n s g (fun i => (xy i).2)) ∈
                       Set.Ioo 0 1 ×ˢ Set.Ioo 0 1 := fun xy =>
    ⟨hPf_bounds xy, hPg_bounds xy⟩
  -- Write the function as a composition: (borellJ · · ρ) ∘ (P_f, P_g)
  let pair_fn : (Fin n → ℝ × ℝ) → ℝ × ℝ := fun xy =>
    (ornsteinUhlenbeck' n s f (fun i => (xy i).1),
     ornsteinUhlenbeck' n s g (fun i => (xy i).2))
  let borellJ_fn : ℝ × ℝ → ℝ := fun p => borellJ p.1 p.2 ρ
  have h_eq : (fun xy : Fin n → ℝ × ℝ =>
      borellJ (ornsteinUhlenbeck' n s f (fun i => (xy i).1))
              (ornsteinUhlenbeck' n s g (fun i => (xy i).2)) ρ) =
      borellJ_fn ∘ pair_fn := rfl
  have h_pair_cont : Continuous pair_fn := Continuous.prodMk h_Pf_cont h_Pg_cont
  have h_comp_cont : Continuous (borellJ_fn ∘ pair_fn) :=
    ContinuousOn.comp_continuous (borellJ_continuousOn ρ hρ) h_pair_cont h_range
  rw [h_eq]
  exact h_comp_cont.stronglyMeasurable.aestronglyMeasurable

set_option maxHeartbeats 600000
/-- Polynomial bound on the time derivative of the Ornstein–Uhlenbeck semigroup: for `s > 0` and
`f` of class `C³` with values in `[0,1]` whose gradient satisfies
`‖∂ᵢ f(y)‖ ≤ C_grad * (1 + ‖y‖^m_grad)`,
`|∂ₜ (P_t f)(x)|_{t = s} ≤ C' * (1 + ‖x‖^(m_grad + 1))`, with the explicit constant `C'` given
by the `let` bindings of the statement. -/
lemma ornsteinUhlenbeck'_deriv_bound {n : ℕ} (f : (Fin n → ℝ) → ℝ) (s : ℝ) (x : Fin n → ℝ)
    (C_grad m_grad : ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (hs_pos : 0 < s)
    (hf_smooth : ContDiff ℝ 3 f)
    (hC_pos : 0 < C_grad)
    (hm_nonneg : 0 ≤ m_grad)
    (hf_grad_bound : ∀ i y, ‖gradient' f y i‖ ≤ C_grad * (1 + ‖y‖^m_grad)) :
    let ρ := Real.exp (-s)
    let σ := Real.sqrt (1 - Real.exp (-2 * s))
    let kmax := |Real.exp (-2 * s) / σ|
    let C0' := 1 + (2 : ℝ) ^ m_grad + (2 : ℝ) ^ m_grad * |ρ| ^ m_grad
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let Cz := ∫ z, (1 + ‖z‖ ^ (m_grad + 1)) ∂γn
    let CxConst := 8 * (n : ℝ) * C_grad * C0' * (|ρ| + kmax)
    let C' := CxConst * (Cz + 1) + 1
    |deriv (fun t => ornsteinUhlenbeck' n t f x) s| ≤ C' * (1 + ‖x‖^(m_grad + 1)) := by
  classical
  have hm_grad_nn := hm_nonneg
  have h_grad_bound := hf_grad_bound
  let ρ : ℝ := Real.exp (-s)
  let σ : ℝ := Real.sqrt (1 - Real.exp (-2 * s))
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let Y : (Fin n → ℝ) → (Fin n → ℝ) := fun z i => ρ * x i + σ * z i
  let F' : (Fin n → ℝ) → ℝ := fun z =>
    -ρ * ∑ i, x i * gradient' f (Y z) i +
      (Real.exp (-2 * s) / σ) * ∑ i, z i * gradient' f (Y z) i
  have hderiv_eq : deriv (fun t => ornsteinUhlenbeck' n t f x) s = ∫ z, F' z ∂γn := by
    have hf_grad_growth' : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
        ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m) :=
      ⟨C_grad, m_grad, hC_pos, hm_grad_nn, h_grad_bound⟩
    simpa [ρ, σ, γn, Y, F'] using
      (ornsteinUhlenbeck'_hasDerivAt_t f s x hf hs_pos hf_smooth hf_grad_growth').deriv
  have hσ_pos : 0 < σ := by
    have hσ_sq_pos : 0 < 1 - Real.exp (-2 * s) := one_sub_exp_neg_two_t_pos s hs_pos
    simpa [σ] using Real.sqrt_pos.mpr hσ_sq_pos
  have hσ_nonneg : 0 ≤ σ := le_of_lt hσ_pos
  have hσ_le_one : σ ≤ 1 := by
    have h : 1 - Real.exp (-2 * s) ≤ (1 : ℝ) := by linarith [Real.exp_pos (-2 * s)]
    have h' : Real.sqrt (1 - Real.exp (-2 * s)) ≤ 1 := (sqrt_le_one).2 h
    simpa [σ] using h'
  let A : ℝ := |ρ| * ‖x‖
  let C0 : ℝ := 1 + (2 : ℝ) ^ m_grad * A ^ m_grad + (2 : ℝ) ^ m_grad
  let K : ℝ := C_grad * C0
  let kmax : ℝ := |Real.exp (-2 * s) / σ|
  let Cbound : ℝ := 2 * (n : ℝ) * K * (|ρ| * ‖x‖ + kmax)
  have h_bound : ∀ z, ‖F' z‖ ≤ Cbound * (1 + ‖z‖ ^ (m_grad + 1)) := by
    intro z
    have hPath_norm : ‖Y z‖ ≤ A + ‖z‖ := by
      have h0 : ‖Y z‖ ≤ ‖ρ • x‖ + ‖σ • z‖ := by
        change ‖(fun i : Fin n => ρ * x i) + fun i : Fin n => σ * z i‖ ≤ ‖ρ • x‖ + ‖σ • z‖
        exact norm_add_le (fun i : Fin n => ρ * x i) (fun i : Fin n => σ * z i)
      have hA : ‖ρ • x‖ ≤ A := by
        simp [A, norm_smul]
      have hB : ‖σ • z‖ ≤ ‖z‖ := by
        have hz0 : 0 ≤ ‖z‖ := norm_nonneg _
        have := mul_le_mul_of_nonneg_right hσ_le_one hz0
        simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ_nonneg, one_mul] using this
      exact h0.trans (add_le_add hA hB)

    have h_one_add_rpow :
        1 + ‖Y z‖ ^ m_grad ≤ C0 * (1 + ‖z‖ ^ m_grad) := by
      have hA_nonneg : 0 ≤ A := by positivity
      simpa [C0] using
        one_add_rpow_norm_le_of_norm_le_const_add (Y z) z A m_grad hA_nonneg hm_grad_nn hPath_norm

    have h_grad_bd : ∀ i, ‖gradient' f (Y z) i‖ ≤ K * (1 + ‖z‖ ^ m_grad) := by
      intro i
      have hbase : ‖gradient' f (Y z) i‖ ≤ C_grad * (1 + ‖Y z‖ ^ m_grad) := by
        simpa [Y] using h_grad_bound i (Y z)
      have hstep : C_grad * (1 + ‖Y z‖ ^ m_grad) ≤ C_grad * (C0 * (1 + ‖z‖ ^ m_grad)) := by
        exact mul_le_mul_of_nonneg_left h_one_add_rpow (le_of_lt hC_pos)
      have : C_grad * (C0 * (1 + ‖z‖ ^ m_grad)) = K * (1 + ‖z‖ ^ m_grad) := by
        simp [K, mul_assoc]
      exact hbase.trans (by simpa [this] using hstep)

    have hSumX_abs :
        |∑ i : Fin n, x i * gradient' f (Y z) i| ≤ (n : ℝ) * ‖x‖ * (K * (1 + ‖z‖ ^ m_grad)) := by
      apply abs_sum_coord_mul_le
      intro i
      simpa [Real.norm_eq_abs] using h_grad_bd i

    have hSumZ_abs :
        |∑ i : Fin n, z i * gradient' f (Y z) i| ≤ (n : ℝ) * ‖z‖ * (K * (1 + ‖z‖ ^ m_grad)) := by
      apply abs_sum_coord_mul_le
      intro i
      simpa [Real.norm_eq_abs] using h_grad_bd i

    have hFd_le :
        ‖F' z‖ ≤
          |ρ| * ((n : ℝ) * ‖x‖ * (K * (1 + ‖z‖ ^ m_grad))) +
            kmax * ((n : ℝ) * ‖z‖ * (K * (1 + ‖z‖ ^ m_grad))) := by
      have hρ_abs : |ρ| = |ρ| := rfl
      have hratio_abs : |Real.exp (-2 * s) / σ| = kmax := rfl
      have htri :
          |(-ρ) * (∑ i : Fin n, x i * gradient' f (Y z) i) +
              (Real.exp (-2 * s) / σ) * (∑ i : Fin n, z i * gradient' f (Y z) i)| ≤
            |ρ| * |∑ i : Fin n, x i * gradient' f (Y z) i| +
              |Real.exp (-2 * s) / σ| * |∑ i : Fin n, z i * gradient' f (Y z) i| := by
        calc
          |(-ρ) * (∑ i : Fin n, x i * gradient' f (Y z) i) +
              (Real.exp (-2 * s) / σ) * (∑ i : Fin n, z i * gradient' f (Y z) i)| ≤
            |(-ρ) * (∑ i : Fin n, x i * gradient' f (Y z) i)| +
              |(Real.exp (-2 * s) / σ) * (∑ i : Fin n, z i * gradient' f (Y z) i)| :=
            abs_add_le _ _
          _ = |ρ| * |∑ i : Fin n, x i * gradient' f (Y z) i| +
                |Real.exp (-2 * s) / σ| * |∑ i : Fin n, z i * gradient' f (Y z) i| := by
              simp only [neg_mul, abs_neg, abs_mul, mul_comm]
      have h1 :
          |ρ| * |∑ i : Fin n, x i * gradient' f (Y z) i| ≤
            |ρ| * ((n : ℝ) * ‖x‖ * (K * (1 + ‖z‖ ^ m_grad))) := by
        exact mul_le_mul_of_nonneg_left hSumX_abs (abs_nonneg _)
      have h2 :
          |Real.exp (-2 * s) / σ| * |∑ i : Fin n, z i * gradient' f (Y z) i| ≤
            kmax * ((n : ℝ) * ‖z‖ * (K * (1 + ‖z‖ ^ m_grad))) := by
        simpa [kmax] using (mul_le_mul_of_nonneg_left hSumZ_abs (abs_nonneg _))
      have : ‖F' z‖ ≤
          |ρ| * ((n : ℝ) * ‖x‖ * (K * (1 + ‖z‖ ^ m_grad))) +
            kmax * ((n : ℝ) * ‖z‖ * (K * (1 + ‖z‖ ^ m_grad))) := by
        simpa [F', Real.norm_eq_abs] using (htri.trans (add_le_add h1 h2))
      exact this

    have h_one_add :
        1 + ‖z‖ ^ m_grad ≤ 2 * (1 + ‖z‖ ^ (m_grad + 1)) :=
      one_add_rpow_le_two_mul_one_add_rpow_succ hm_grad_nn (by positivity)
    have h_mul :
        ‖z‖ * (1 + ‖z‖ ^ m_grad) ≤ 2 * (1 + ‖z‖ ^ (m_grad + 1)) :=
      r_mul_one_add_rpow_le_two_mul_one_add_rpow_succ hm_grad_nn (by positivity)

    have hterm1 :
        |ρ| * ((n : ℝ) * ‖x‖ * (K * (1 + ‖z‖ ^ m_grad))) ≤
          (|ρ| * ((n : ℝ) * ‖x‖ * K)) * (2 * (1 + ‖z‖ ^ (m_grad + 1))) := by
      have := factor_product_bound (c := |ρ|) (n := (n : ℝ) * ‖x‖) (v := (1 : ℝ)) (K := K)
        (bound' := 2) (by positivity) (by positivity) (by positivity) (by simpa using h_one_add)
      simpa only [one_mul, mul_one] using this

    have hterm2 :
        kmax * ((n : ℝ) * ‖z‖ * (K * (1 + ‖z‖ ^ m_grad))) ≤
          (kmax * ((n : ℝ) * K)) * (2 * (1 + ‖z‖ ^ (m_grad + 1))) :=
      factor_product_bound (c := kmax) (n := (n : ℝ)) (v := ‖z‖) (K := K) (bound' := 2)
        (by positivity) (by positivity) (by positivity) h_mul

    have hsum :
        |ρ| * ((n : ℝ) * ‖x‖ * (K * (1 + ‖z‖ ^ m_grad))) +
            kmax * ((n : ℝ) * ‖z‖ * (K * (1 + ‖z‖ ^ m_grad))) ≤
          Cbound * (1 + ‖z‖ ^ (m_grad + 1)) := by
      have hsum' :
          |ρ| * ((n : ℝ) * ‖x‖ * (K * (1 + ‖z‖ ^ m_grad))) +
              kmax * ((n : ℝ) * ‖z‖ * (K * (1 + ‖z‖ ^ m_grad))) ≤
            (|ρ| * ((n : ℝ) * ‖x‖ * K) + kmax * ((n : ℝ) * K)) *
              (2 * (1 + ‖z‖ ^ (m_grad + 1))) := by
        have h_add := add_le_add hterm1 hterm2
        have h_eq :
            |ρ| * ((n : ℝ) * ‖x‖ * K) * (2 * (1 + ‖z‖ ^ (m_grad + 1))) +
                kmax * ((n : ℝ) * K) * (2 * (1 + ‖z‖ ^ (m_grad + 1))) =
              (|ρ| * ((n : ℝ) * ‖x‖ * K) + kmax * ((n : ℝ) * K)) *
                (2 * (1 + ‖z‖ ^ (m_grad + 1))) := by ring
        exact h_eq ▸ h_add
      have :
          (|ρ| * ((n : ℝ) * ‖x‖ * K) + kmax * ((n : ℝ) * K)) *
              (2 * (1 + ‖z‖ ^ (m_grad + 1))) =
            Cbound * (1 + ‖z‖ ^ (m_grad + 1)) := by
        simp [Cbound]; ring
      exact hsum'.trans (by simp only [this, le_refl])

    exact hFd_le.trans hsum

  have hm_succ : 0 ≤ m_grad + 1 := by linarith [hm_grad_nn]
  have h_int_bound :
      Integrable (fun z => Cbound * (1 + ‖z‖ ^ (m_grad + 1))) γn := by
    simpa [γn] using polynomial_times_gaussian_integrable Cbound (m_grad + 1) hm_succ

  have hF'_cont : Continuous F' := by
    have hgrad_cont : ∀ i, Continuous fun y : Fin n → ℝ => gradient' f y i :=
      fun i => continuous_gradient' f (contDiff_two_of_three hf_smooth) i
    have hY_cont : Continuous Y := by
      have h1 : Continuous fun _ : (Fin n → ℝ) => ρ • x := continuous_const
      have h2 : Continuous fun z : (Fin n → ℝ) => σ • z := by
        refine continuous_pi ?_
        intro i
        exact continuous_const.mul (continuous_apply i)
      change Continuous ((fun _ : Fin n → ℝ => ρ • x) + fun z : Fin n → ℝ => σ • z)
      exact h1.add h2
    have hgradY_cont : ∀ i, Continuous fun z : Fin n → ℝ => gradient' f (Y z) i :=
      fun i => (hgrad_cont i).comp hY_cont
    have hSumX : Continuous fun z : Fin n → ℝ => ∑ i : Fin n, x i * gradient' f (Y z) i :=
      continuous_finsetSum Finset.univ (fun i _ => continuous_const.mul (hgradY_cont i))
    have hSumZ : Continuous fun z : Fin n → ℝ => ∑ i : Fin n, z i * gradient' f (Y z) i :=
      continuous_finsetSum Finset.univ (fun i _ => (continuous_apply i).mul (hgradY_cont i))
    have h1 : Continuous fun z : Fin n → ℝ =>
        (-ρ) * ∑ i : Fin n, x i * gradient' f (Y z) i := continuous_const.mul hSumX
    have h2 : Continuous fun z : Fin n → ℝ =>
        (Real.exp (-2 * s) / σ) * ∑ i : Fin n, z i * gradient' f (Y z) i :=
      continuous_const.mul hSumZ
    change Continuous
      ((fun z : Fin n → ℝ => (-ρ) * ∑ i : Fin n, x i * gradient' f (Y z) i) +
        fun z : Fin n → ℝ =>
          (Real.exp (-2 * s) / σ) * ∑ i : Fin n, z i * gradient' f (Y z) i)
    exact h1.add h2

  have hF'_int : Integrable F' γn := by
    refine Integrable.mono h_int_bound hF'_cont.aestronglyMeasurable ?_
    refine ae_of_all _ ?_
    intro z
    have hCbound_nonneg : 0 ≤ Cbound := by positivity
    have hmul_nonneg : 0 ≤ 1 + ‖z‖ ^ (m_grad + 1) := one_plus_rpow_nonneg z (m_grad + 1)
    have h_abs :
        |Cbound| * |1 + ‖z‖ ^ (m_grad + 1)| = Cbound * (1 + ‖z‖ ^ (m_grad + 1)) := by
      simp [abs_of_nonneg hCbound_nonneg, abs_of_nonneg hmul_nonneg]
    simpa [Real.norm_eq_abs, h_abs] using h_bound z

  have h_abs :
      |deriv (fun t => ornsteinUhlenbeck' n t f x) s| ≤
        Cbound * ∫ z, (1 + ‖z‖ ^ (m_grad + 1)) ∂γn := by
    have h_norm :
        |∫ z, F' z ∂γn| ≤ ∫ z, |F' z| ∂γn := by
      simpa [Real.norm_eq_abs] using (norm_integral_le_integral_norm (f := F') (μ := γn))
    have h_int_le :
        (∫ z, |F' z| ∂γn : ℝ) ≤ ∫ z, Cbound * (1 + ‖z‖ ^ (m_grad + 1)) ∂γn := by
      refine MeasureTheory.integral_mono_ae ?_ ?_ ?_
      · exact hF'_int.abs
      · exact h_int_bound
      · refine ae_of_all _ ?_
        intro z
        have hCbound_nonneg : 0 ≤ Cbound := by positivity
        have hmul_nonneg : 0 ≤ 1 + ‖z‖ ^ (m_grad + 1) := one_plus_rpow_nonneg z (m_grad + 1)
        have h_abs :
            |Cbound| * |1 + ‖z‖ ^ (m_grad + 1)| = Cbound * (1 + ‖z‖ ^ (m_grad + 1)) := by
          simp [abs_of_nonneg hCbound_nonneg, abs_of_nonneg hmul_nonneg]
        have h := h_bound z
        simpa [Real.norm_eq_abs, h_abs] using h
    have h_mul :
        ∫ z, Cbound * (1 + ‖z‖ ^ (m_grad + 1)) ∂γn =
          Cbound * ∫ z, (1 + ‖z‖ ^ (m_grad + 1)) ∂γn := by
      simpa [mul_comm] using
        (MeasureTheory.integral_const_mul (μ := γn) Cbound (fun z => 1 + ‖z‖ ^ (m_grad + 1)))
    calc
      |deriv (fun t => ornsteinUhlenbeck' n t f x) s|
          = |∫ z, F' z ∂γn| := by simp only [hderiv_eq]
      _ ≤ ∫ z, |F' z| ∂γn := h_norm
      _ ≤ ∫ z, Cbound * (1 + ‖z‖ ^ (m_grad + 1)) ∂γn := h_int_le
      _ = Cbound * ∫ z, (1 + ‖z‖ ^ (m_grad + 1)) ∂γn := h_mul

  let C0' : ℝ := 1 + (2 : ℝ) ^ m_grad + (2 : ℝ) ^ m_grad * |ρ| ^ m_grad
  have hC0_le : C0 ≤ C0' * (1 + ‖x‖ ^ m_grad) := c0_bound_c0_prime ρ x m_grad

  let CxConst : ℝ := 8 * (n : ℝ) * C_grad * C0' * (|ρ| + kmax)
  have hCbound_le :
      Cbound ≤ CxConst * (1 + ‖x‖ ^ (m_grad + 1)) := by
    have hK_le : K ≤ C_grad * C0' * (1 + ‖x‖ ^ m_grad) := by
      calc
        K = C_grad * C0 := rfl
        _ ≤ C_grad * (C0' * (1 + ‖x‖ ^ m_grad)) := by
          exact mul_le_mul_of_nonneg_left hC0_le (le_of_lt hC_pos)
        _ = C_grad * C0' * (1 + ‖x‖ ^ m_grad) := by ring
    have hρk_le : |ρ| * ‖x‖ + kmax ≤ (|ρ| + kmax) * (1 + ‖x‖) :=
      rho_kmax_bound ρ kmax x (abs_nonneg _) (by positivity)
    have h_pow : (1 + ‖x‖ ^ m_grad) * (1 + ‖x‖) ≤ 4 * (1 + ‖x‖ ^ (m_grad + 1)) :=
      polynomial_degree_lift x m_grad hm_grad_nn
    calc
      Cbound = 2 * (n : ℝ) * K * (|ρ| * ‖x‖ + kmax) := rfl
      _ ≤ 2 * (n : ℝ) * (C_grad * C0' * (1 + ‖x‖ ^ m_grad)) * (|ρ| * ‖x‖ + kmax) := by
        gcongr
      _ ≤ 2 * (n : ℝ) * (C_grad * C0' * (1 + ‖x‖ ^ m_grad)) * ((|ρ| + kmax) * (1 + ‖x‖)) := by
        gcongr
      _ = (2 * (n : ℝ) * (C_grad * C0') * (|ρ| + kmax)) *
            ((1 + ‖x‖ ^ m_grad) * (1 + ‖x‖)) := by ring
      _ ≤ (2 * (n : ℝ) * (C_grad * C0') * (|ρ| + kmax)) *
            (4 * (1 + ‖x‖ ^ (m_grad + 1))) := by
        gcongr
      _ = CxConst * (1 + ‖x‖ ^ (m_grad + 1)) := by
        simp [CxConst]; ring

  intro ρ σ kmax C0' γn Cz CxConst C'
  calc
    |deriv (fun t => ornsteinUhlenbeck' n t f x) s|
        ≤ Cbound * Cz := by simpa [Cz] using h_abs
    _ ≤ CxConst * (1 + ‖x‖ ^ (m_grad + 1)) * Cz := by gcongr
    _ ≤ CxConst * (1 + ‖x‖ ^ (m_grad + 1)) * (Cz + 1) := by
        have hCz_nonneg : 0 ≤ Cz := by
          have h_nonneg : ∀ z : Fin n → ℝ, 0 ≤ (1 + ‖z‖ ^ (m_grad + 1)) :=
            fun z => one_plus_rpow_nonneg z (m_grad + 1)
          simpa [Cz] using (MeasureTheory.integral_nonneg h_nonneg)
        have hCz_le : Cz ≤ Cz + 1 := by linarith
        gcongr
    _ ≤ C' * (1 + ‖x‖ ^ (m_grad + 1)) := by
        have hpos : 0 ≤ 1 + ‖x‖ ^ (m_grad + 1) := by positivity
        have hle : CxConst * (Cz + 1) ≤ C' := by
          have : CxConst * (Cz + 1) ≤ CxConst * (Cz + 1) + 1 := by linarith
          simp only [le_add_iff_nonneg_right, zero_le_one, C']
        have hleft :
            CxConst * (1 + ‖x‖ ^ (m_grad + 1)) * (Cz + 1) =
              (CxConst * (Cz + 1)) * (1 + ‖x‖ ^ (m_grad + 1)) := by ring
        simpa [hleft] using (mul_le_mul_of_nonneg_right hle hpos)


/-- For `f` of class `C³` with values in `[0,1]`, the time derivative
`x ↦ ∂ₜ (P_t f)(x)|_{t = s}` is measurable.

The proof shows that `(x, t) ↦ P_t f(x)` is jointly continuous (by dominated convergence) and
applies `measurable_deriv_with_param`. -/
lemma measurable_ornsteinUhlenbeck'_deriv {n : ℕ} (f : (Fin n → ℝ) → ℝ) (s : ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (hf_smooth : ContDiff ℝ 3 f) :
    Measurable (fun x : Fin n → ℝ => deriv (fun t => ornsteinUhlenbeck' n t f x) s) := by
  have hf_cont : Continuous f := hf_smooth.continuous
  have hf_norm_bound : ∀ x, ‖f x‖ ≤ 1 := fun x => norm_le_one_of_mem_unit_interval f x (hf x)
  -- Use measurability of derivatives with a parameter once we have joint continuity in (x, t).
  let g : (Fin n → ℝ) → ℝ → ℝ := fun x t => ornsteinUhlenbeck' n t f x
  have h_cont : Continuous g.uncurry := by
    -- Continuity in (x, t) follows from dominated convergence under Gaussian.
    let ρ : ℝ → ℝ := fun t => Real.exp (-t)
    let σ : ℝ → ℝ := fun t => Real.sqrt (1 - (ρ t) ^ 2)
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    let F : ((Fin n → ℝ) × ℝ) → (Fin n → ℝ) → ℝ := fun p z =>
      f (fun i => ρ p.2 * p.1 i + σ p.2 * z i)
    have hF_meas : ∀ p, AEStronglyMeasurable (F p) γn := by
      intro p
      apply (hf_cont.comp ?_).aestronglyMeasurable
      -- z ↦ ρ(t) * x + σ(t) * z is continuous.
      refine continuous_pi ?_
      intro i
      have h1 : Continuous fun _ : (Fin n → ℝ) => ρ p.2 * p.1 i := continuous_const
      have h2 : Continuous fun z : (Fin n → ℝ) => σ p.2 * z i :=
        continuous_const.mul (continuous_apply i)
      exact h1.add h2
    have h_bound : ∀ p, ∀ᵐ z ∂γn, ‖F p z‖ ≤ 1 := by
      intro p
      refine ae_of_all _ ?_
      intro z
      exact hf_norm_bound _
    have h_cont_z : ∀ᵐ z ∂γn, Continuous fun p => F p z := by
      refine ae_of_all _ ?_
      intro z
      have hρ_cont : Continuous ρ := by
        change Continuous (Real.exp ∘ fun a : ℝ => -a)
        exact Real.continuous_exp.comp continuous_neg
      have hσ_cont : Continuous σ := by
        have h_inner : Continuous fun t => 1 - (ρ t) ^ 2 := by
          have hρ_cont : Continuous ρ := by
            change Continuous (Real.exp ∘ fun a : ℝ => -a)
            exact Real.continuous_exp.comp continuous_neg
          exact continuous_const.sub (hρ_cont.pow 2)
        change Continuous (Real.sqrt ∘ fun t : ℝ => 1 - (ρ t) ^ 2)
        exact Real.continuous_sqrt.comp h_inner
      have h_map : Continuous fun p : (Fin n → ℝ) × ℝ =>
          (fun i => ρ p.2 * p.1 i + σ p.2 * z i) := by
        refine continuous_pi ?_
        intro i
        have h1 : Continuous fun p : (Fin n → ℝ) × ℝ => ρ p.2 := hρ_cont.comp continuous_snd
        have h2 : Continuous fun p : (Fin n → ℝ) × ℝ => p.1 i :=
          (continuous_apply i).comp continuous_fst
        have h3 : Continuous fun p : (Fin n → ℝ) × ℝ => σ p.2 := hσ_cont.comp continuous_snd
        have h4 : Continuous fun _ : (Fin n → ℝ) × ℝ => z i := continuous_const
        exact (h1.mul h2).add (h3.mul h4)
      exact hf_cont.comp h_map
    have h_cont' : Continuous fun p => ∫ z, F p z ∂γn := by
      exact MeasureTheory.continuous_of_dominated (F := F) (bound := fun _ => (1 : ℝ))
        hF_meas h_bound (integrable_const (1 : ℝ)) h_cont_z
    -- Identify this integral with ornsteinUhlenbeck'.
    change Continuous fun p : (Fin n → ℝ) × ℝ =>
      ∫ z, f (fun i => Real.exp (-p.2) * p.1 i +
        Real.sqrt (1 - Real.exp (-p.2) ^ 2) * z i) ∂
          MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    exact h_cont'
  have h_meas :
      Measurable (fun p : (Fin n → ℝ) × ℝ => deriv (g p.1) p.2) :=
    measurable_deriv_with_param h_cont
  have h_pair_meas : Measurable (fun x : Fin n → ℝ => (x, s)) :=
    (Measurable.prodMk measurable_id measurable_const)
  -- Specialize the parameter to t = s.
  change Measurable (((fun p : (Fin n → ℝ) × ℝ => deriv (g p.1) p.2) ∘
    fun x : Fin n → ℝ => (x, s)))
  exact h_meas.comp h_pair_meas

/-- For `f` of class `C³` with values in `[0,1]`, the time derivative `∂ₜ (P_t f)|_{t = s}`,
evaluated at the first coordinates `x = (xy ·).1` of `xy : Fin n → ℝ × ℝ`, is a.e. strongly
measurable for every measure.

This is needed for the Leibniz integral rule when differentiating `R_t`. -/
lemma aestronglymeasurable_ornsteinUhlenbeck'_deriv {n : ℕ} (f : (Fin n → ℝ) → ℝ) (s : ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (hf_smooth : ContDiff ℝ 3 f)
    (μ : MeasureTheory.Measure (Fin n → ℝ × ℝ)) :
    AEStronglyMeasurable
      (fun xy : Fin n → ℝ × ℝ => deriv (fun t => ornsteinUhlenbeck' n t f (fun i => (xy i).1)) s)
      μ := by
  let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1

  have h_deriv_meas : Measurable (fun x => deriv (fun t => ornsteinUhlenbeck' n t f x) s) :=
    measurable_ornsteinUhlenbeck'_deriv f s hf hf_smooth

  -- x_coords is continuous hence measurable
  have h_coords_meas : Measurable x_coords := by
    apply Measurable.of_eval
    intro i
    exact measurable_fst.comp (measurable_pi_apply i)

  exact (h_deriv_meas.comp h_coords_meas).aestronglyMeasurable

/-- The analogue of `aestronglymeasurable_ornsteinUhlenbeck'_deriv` for the second
coordinates `y = (xy ·).2`. -/
lemma aestronglymeasurable_ornsteinUhlenbeck'_deriv_snd {n : ℕ} (f : (Fin n → ℝ) → ℝ) (s : ℝ)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (hf_smooth : ContDiff ℝ 3 f)
    (μ : MeasureTheory.Measure (Fin n → ℝ × ℝ)) :
    AEStronglyMeasurable
      (fun xy : Fin n → ℝ × ℝ => deriv (fun t => ornsteinUhlenbeck' n t f (fun i => (xy i).2)) s)
      μ := by
  let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2

  have h_deriv_meas : Measurable (fun x => deriv (fun t => ornsteinUhlenbeck' n t f x) s) :=
    measurable_ornsteinUhlenbeck'_deriv f s hf hf_smooth

  -- y_coords is continuous hence measurable
  have h_coords_meas : Measurable y_coords := by
    apply Measurable.of_eval
    intro i
    exact measurable_snd.comp (measurable_pi_apply i)

  exact (h_deriv_meas.comp h_coords_meas).aestronglyMeasurable

/-- The derivative integrand in the differentiation of `R_t` is a.e. strongly measurable:

`F'(s, xy) = ∂J/∂u · ∂ₛ(P_s f)(x) + ∂J/∂v · ∂ₛ(P_s g)(y)`,

where `J = borellJ · · ρ` is evaluated at `(P_s f(x), P_s g(y))`. The partial derivatives of `J`
are continuous on `(0,1) × (0,1)` and the time derivatives are measurable. -/
lemma aestronglymeasurable_F'_integrand {n : ℕ} (f g : (Fin n → ℝ) → ℝ) (s : ℝ) (ρ : ℝ)
    (hρ : 0 < ρ ∧ ρ < 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hg_interior : ∀ x, 0 < g x ∧ g x < 1)
    (hf_meas : Measurable f)
    (hg_meas : Measurable g)
    (_hs_pos : 0 < s)
    (hf_smooth : ContDiff ℝ 3 f)
    (hg_smooth : ContDiff ℝ 3 g)
    (_hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖^m))
    (_hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' g y i‖ ≤ C * (1 + ‖y‖^m))
    (μ : MeasureTheory.Measure (Fin n → ℝ × ℝ)) :
    let x_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).1
    let y_coords : (Fin n → ℝ × ℝ) → (Fin n → ℝ) := fun xy i => (xy i).2
    AEStronglyMeasurable
      (fun xy : Fin n → ℝ × ℝ =>
        deriv (fun u => borellJ u (ornsteinUhlenbeck' n s g (y_coords xy)) ρ)
              (ornsteinUhlenbeck' n s f (x_coords xy)) *
        deriv (fun s' => ornsteinUhlenbeck' n s' f (x_coords xy)) s +
        deriv (fun v => borellJ (ornsteinUhlenbeck' n s f (x_coords xy)) v ρ)
              (ornsteinUhlenbeck' n s g (y_coords xy)) *
        deriv (fun s' => ornsteinUhlenbeck' n s' g (y_coords xy)) s)
      μ := by
  intro x_coords y_coords

  -- Bounds for ornsteinUhlenbeck' values
  have hPf_bounds : ∀ xy, 0 < ornsteinUhlenbeck' n s f (x_coords xy) ∧
      ornsteinUhlenbeck' n s f (x_coords xy) < 1 := fun xy =>
    ⟨ornsteinUhlenbeck'_pos (fun y => (hf_interior y).1) (fun y => (hf y).2) hf_meas,
     ornsteinUhlenbeck'_lt_one (fun y => (hf_interior y).2) (fun y => (hf y).1) hf_meas⟩
  have hPg_bounds : ∀ xy, 0 < ornsteinUhlenbeck' n s g (y_coords xy) ∧
      ornsteinUhlenbeck' n s g (y_coords xy) < 1 := fun xy =>
    ⟨ornsteinUhlenbeck'_pos (fun y => (hg_interior y).1) (fun y => (hg y).2) hg_meas,
     ornsteinUhlenbeck'_lt_one (fun y => (hg_interior y).2) (fun y => (hg y).1) hg_meas⟩

  have hρ_abs : |ρ| < 1 := abs_lt.mpr ⟨by linarith [hρ.1], hρ.2⟩


  -- Component 1: ∂J/∂x is a CDF composition, continuous
  have h_Jx_cont : Continuous (fun xy =>
      deriv (fun u => borellJ u (ornsteinUhlenbeck' n s g (y_coords xy)) ρ)
            (ornsteinUhlenbeck' n s f (x_coords xy))) := by
    -- ∂J/∂x = Φ((Φ⁻¹(v) - ρΦ⁻¹(u)) / √(1-ρ²)) where u = P_s f, v = P_s g
    have hf_cont : Continuous f := hf_smooth.continuous
    have hg_cont : Continuous g := hg_smooth.continuous
    have hf_bound : ∀ x, ‖f x‖ ≤ 1 := fun x => norm_le_one_of_mem_unit_interval f x (hf x)
    have hg_bound : ∀ x, ‖g x‖ ≤ 1 := fun x => norm_le_one_of_mem_unit_interval g x (hg x)
    -- Define the pair function: xy ↦ (P_s f(x), P_s g(y))
    let Pf_Pg : (Fin n → ℝ × ℝ) → ℝ × ℝ :=
      fun xy => (ornsteinUhlenbeck' n s f (x_coords xy), ornsteinUhlenbeck' n s g (y_coords xy))
    have h_pair_cont : Continuous Pf_Pg :=
      Continuous.prodMk
        ((ornsteinUhlenbeck'_continuous s f hf_cont hf_bound).comp
          (continuous_pi fun i => (continuous_apply i).fst))
        ((ornsteinUhlenbeck'_continuous s g hg_cont hg_bound).comp
          (continuous_pi fun i => (continuous_apply i).snd))
    -- The pair lands in the interior (0,1) × (0,1)
    have h_pair_range : ∀ xy, Pf_Pg xy ∈ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1 := fun xy =>
      ⟨⟨(hPf_bounds xy).1, (hPf_bounds xy).2⟩, ⟨(hPg_bounds xy).1, (hPg_bounds xy).2⟩⟩
    exact (continuousOn_borellJ_deriv_x ρ hρ_abs).comp_continuous h_pair_cont h_pair_range

  -- Component 2: d(P_s f)/ds is measurable in xy
  have h_Pf_deriv_meas : AEStronglyMeasurable
      (fun xy => deriv (fun s' => ornsteinUhlenbeck' n s' f (x_coords xy)) s) μ :=
    aestronglymeasurable_ornsteinUhlenbeck'_deriv f s hf hf_smooth μ

  -- Component 3: ∂J/∂y is continuous (similar to component 1)
  have h_Jy_cont : Continuous (fun xy =>
      deriv (fun v => borellJ (ornsteinUhlenbeck' n s f (x_coords xy)) v ρ)
            (ornsteinUhlenbeck' n s g (y_coords xy))) := by
    have hf_cont : Continuous f := hf_smooth.continuous
    have hg_cont : Continuous g := hg_smooth.continuous
    have hf_bound : ∀ x, ‖f x‖ ≤ 1 := fun x => norm_le_one_of_mem_unit_interval f x (hf x)
    have hg_bound : ∀ x, ‖g x‖ ≤ 1 := fun x => norm_le_one_of_mem_unit_interval g x (hg x)
    -- Define the pair function: xy ↦ (P_s f(x), P_s g(y))
    let Pf_Pg : (Fin n → ℝ × ℝ) → ℝ × ℝ :=
      fun xy => (ornsteinUhlenbeck' n s f (x_coords xy), ornsteinUhlenbeck' n s g (y_coords xy))
    have h_pair_cont : Continuous Pf_Pg :=
      Continuous.prodMk
        ((ornsteinUhlenbeck'_continuous s f hf_cont hf_bound).comp
          (continuous_pi fun i => (continuous_apply i).fst))
        ((ornsteinUhlenbeck'_continuous s g hg_cont hg_bound).comp
          (continuous_pi fun i => (continuous_apply i).snd))
    -- The pair lands in the interior (0,1) × (0,1)
    have h_pair_range : ∀ xy, Pf_Pg xy ∈ Set.Ioo 0 1 ×ˢ Set.Ioo 0 1 := fun xy =>
      ⟨⟨(hPf_bounds xy).1, (hPf_bounds xy).2⟩, ⟨(hPg_bounds xy).1, (hPg_bounds xy).2⟩⟩
    exact (continuousOn_borellJ_deriv_y ρ hρ_abs).comp_continuous h_pair_cont h_pair_range

  -- Component 4: d(P_s g)/ds is measurable in xy (second coordinates)
  have h_Pg_deriv_meas : AEStronglyMeasurable
      (fun xy => deriv (fun s' => ornsteinUhlenbeck' n s' g (y_coords xy)) s) μ :=
    aestronglymeasurable_ornsteinUhlenbeck'_deriv_snd g s hg hg_smooth μ

  -- Products of measurable/continuous functions are measurable
  have h_term1 : AEStronglyMeasurable
      (fun xy => deriv (fun u => borellJ u (ornsteinUhlenbeck' n s g (y_coords xy)) ρ)
                       (ornsteinUhlenbeck' n s f (x_coords xy)) *
                 deriv (fun s' => ornsteinUhlenbeck' n s' f (x_coords xy)) s) μ :=
    h_Jx_cont.aestronglyMeasurable.mul h_Pf_deriv_meas

  have h_term2 : AEStronglyMeasurable
      (fun xy => deriv (fun v => borellJ (ornsteinUhlenbeck' n s f (x_coords xy)) v ρ)
                       (ornsteinUhlenbeck' n s g (y_coords xy)) *
                 deriv (fun s' => ornsteinUhlenbeck' n s' g (y_coords xy)) s) μ :=
    h_Jy_cont.aestronglyMeasurable.mul h_Pg_deriv_meas

  exact h_term1.add h_term2



end Gaussian
