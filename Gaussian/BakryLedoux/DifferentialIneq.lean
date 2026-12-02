import Gaussian.Isoperimetry.Euclidean.Space
import Gaussian.Isoperimetry.Euclidean.OU
import Gaussian.Isoperimetry.Bobkov.FunctionalInequality
import Gaussian.BakryLedoux.Curvature
import Gaussian.BakryLedoux.IBP
import Gaussian.BakryLedoux.Growth.Polynomial
import Gaussian.BakryLedoux.NormBounds
import Gaussian.BakryLedoux.Arithmetic
import ForMathlib.Analysis.CauchySchwarzTriangle
import Gaussian.BakryLedoux.Growth.PolyPower
import ForMathlib.Analysis.ContDiffIndexCompat

/-!
# Carré du champ identities and growth bounds

Analytic facts about the carré du champ `Γ(f) = |∇f|²` and the iterated carré du champ `Γ₂(f)`
of the Ornstein–Uhlenbeck generator `L = Δ - x·∇` on Euclidean Gaussian space: the identity
`Γ(f, Lf) = ½ L(Γf) - Γ₂(f)`, the vanishing of `∫ Lg dγ`, smoothness of `Γ(f)`, pointwise bounds on
its first two derivatives in terms of the derivatives of `f`, polynomial growth and Gaussian
integrability of `Γ(f)` and `Γ₂(f)`, and a pointwise bound on `Lg` (`ouGeneratorEuc_norm_le`).
These are the analytic inputs of the differential inequality in the semigroup proof of Bobkov's
functional inequality.
-/

open Finset

namespace Gaussian
open ForMathlib

open BigOperators Real _root_.MeasureTheory

variable {n r : ℕ}

open Classical

-- Two order facts about `WithTop ℕ∞`, the smoothness index of `ContDiff`.
lemma withTopNatInf_le_top (m : WithTop ℕ∞) : m ≤ (⊤ : WithTop ℕ∞) := by
  simp only [le_top]

lemma withTopNatInf_coe_add_one_ne_zero (k : ℕ∞) : (↑k + 1 : WithTop ℕ∞) ≠ 0 := by
  have hk : (0 : WithTop ℕ∞) ≤ (↑k : WithTop ℕ∞) := by simp
  have hle : (1 : WithTop ℕ∞) ≤ (↑k + 1 : WithTop ℕ∞) := by
    have := add_le_add_right hk (1 : WithTop ℕ∞)
    simp only [self_le_add_left]
  have hlt : (0 : WithTop ℕ∞) < 1 := by norm_num
  exact ne_of_gt (lt_of_lt_of_le hlt hle)


/-! #### Γ-calculus inputs for the Bobkov functional -/

/-- Cauchy–Schwarz in `ℝ²`: `a * c + b * d ≤ √(a² + b²) * √(c² + d²)`.
An alias of `ForMathlib.CauchySchwarzHelpers.cauchy_schwarz_2d`. -/
lemma cauchy_schwarz_2d (a b c d : ℝ) :
    a * c + b * d ≤ Real.sqrt (a^2 + b^2) * Real.sqrt (c^2 + d^2) :=
  CauchySchwarzHelpers.cauchy_schwarz_2d a b c d

/-- The identity `Γ(f, Lf) = ½L(Γ(f)) - Γ₂(f)`.

It is a rearrangement of the definition `Γ₂(f) = ½(L(Γ(f)) - 2Γ(f, Lf))`. -/
lemma carreduChampEuc_ouGenerator_eq {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (x : GaussianSpaceEuc n) :
    carreduChampEuc f (ouGeneratorEuc f) x =
      (1/2) * ouGeneratorEuc (carreduChampSelfEuc f) x - carreduChamp2Euc f x := by
  simp only [carreduChamp2Euc]
  ring

/-- `∫ Lg dγ = 0` for a `C²` function `g` such that `g`, its derivative and its second derivative
have polynomial growth.

Integration by parts against the constant `1` gives `∫ 1·Lg dγ = -∫ ⟨∇1, ∇g⟩ dγ = 0`. -/
lemma integral_ouGeneratorEuc_eq_zero {n : ℕ} (g : GaussianSpaceEuc n → ℝ)
    (hg_diff : ContDiff ℝ 2 g)
    (hg_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖g x‖ ≤ C * (1 + ‖x‖^m))
    (hg_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖fderiv ℝ g x‖ ≤ C * (1 + ‖x‖^m))
    (hg_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ x, ‖iteratedFDeriv ℝ 2 g x‖ ≤ C * (1 + ‖x‖^m)) :
    ∫ x, ouGeneratorEuc g x ∂gaussianMeasureEuc n = 0 := by
  -- Integration by parts against 1: ∫ 1·Lg dγ = -∫ Γ(1,g) dγ = 0
  have h_const_one : ContDiff ℝ 1 (fun _ : GaussianSpaceEuc n => (1 : ℝ)) := contDiff_const
  have h_const_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : GaussianSpaceEuc n, ‖(1 : ℝ)‖ ≤ C * (1 + ‖x‖^m) := by
    use 1, 0
    constructor; · norm_num
    constructor; · norm_num
    intro x
    simp only [norm_one]
    norm_num
  have h_const_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x : GaussianSpaceEuc n, ‖fderiv ℝ (fun _ : GaussianSpaceEuc n => (1 : ℝ)) x‖ ≤ C * (1 + ‖x‖^m) := by
      use 1, 0
      refine ⟨by norm_num, by norm_num, fun x => ?_⟩
      have h_fderiv : fderiv ℝ (fun _ : GaussianSpaceEuc n => (1 : ℝ)) x = 0 := by
        have : DifferentiableAt ℝ (fun _ : GaussianSpaceEuc n => (1 : ℝ)) x := differentiableAt_const _
        rw [fderiv_const_apply]
      simp only [h_fderiv, norm_zero, rpow_zero, one_mul, nonneg_add_self_iff, zero_le_one]
  have h_ibp := integral_mul_ouGeneratorEuc (fun _ => 1) g h_const_one hg_diff
      h_const_growth hg_growth h_const_grad_growth hg_grad_growth hg_hess_growth
  simp only [one_mul, carreduChampEuc] at h_ibp
  -- Γ(1, g) = 0 because the gradient of a constant vanishes
  have h_grad_const_zero : ∀ x : GaussianSpaceEuc n, ∀ i : Fin n,
      eGrad (fun _ : GaussianSpaceEuc n => (1 : ℝ)) x i = 0 := by
    intro x i
    simp only [eGrad]
    exact gradient'_const 1 x.ofLp i
  simp only [h_grad_const_zero, zero_mul, Finset.sum_const_zero] at h_ibp
  simp only [MeasureTheory.integral_zero, neg_zero] at h_ibp
  exact h_ibp

/-- If `f` is `C¹` and `Df` has polynomial growth, then `carreduChampSelfEuc f = Γ(f) = |∇f|²` has
polynomial growth: `‖Γ(f)(x)‖ ≤ C'(1 + ‖x‖^m')` for some `C' > 0`, `m' ≥ 0`.

Since `Γ(f) = Σᵢ (∂ᵢf)² ≤ n * ‖fderiv f‖²` and `‖fderiv f‖` has polynomial growth,
`Γ(f)` also has polynomial growth (with doubled exponent). -/
lemma carreduChampSelfEuc_growth {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 1 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ 1 f x‖ ≤ C * (1 + ‖x‖^m)) :
    ∃ C' m' : ℝ, 0 < C' ∧ 0 ≤ m' ∧
      ∀ x, ‖carreduChampSelfEuc f x‖ ≤ C' * (1 + ‖x‖^m') := by
  obtain ⟨C, m, hC_pos, hm_nn, h_grad_bound⟩ := hf_grad_growth
  -- Use constant 4 * (n + 1) * C² to ensure positivity even when n = 0
  use 4 * (n + 1) * C^2, 2 * m
  refine ⟨by positivity, by linarith, fun x => ?_⟩
  -- Γ(f)(x) = Σᵢ (∂ᵢf)² ≤ n * ‖fderiv f x‖²
  have h_gamma_bound : |carreduChampSelfEuc f x| ≤ n * ‖fderiv ℝ f x‖^2 := by
    rw [abs_of_nonneg (carreduChampSelfEuc_nonneg f x)]
    simp only [carreduChampSelfEuc, carreduChampEuc]
    have h_each_le : ∀ i : Fin n, (eGrad f x i)^2 ≤ ‖fderiv ℝ f x‖^2 := fun i => by
      have h_diff : DifferentiableAt ℝ f x :=
        (hf.differentiable (by simp : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
      have h_le : |eGrad f x i| ≤ ‖fderiv ℝ f x‖ := eGrad_le_fderiv_norm f x i h_diff
      have h_abs_sq : (eGrad f x i)^2 = |eGrad f x i|^2 := by rw [sq_abs]
      rw [h_abs_sq]
      exact sq_le_sq' (by linarith [abs_nonneg (eGrad f x i)]) h_le
    calc ∑ i : Fin n, eGrad f x i * eGrad f x i
        = ∑ i : Fin n, (eGrad f x i)^2 := by congr 1; ext i; ring
      _ ≤ ∑ _i : Fin n, ‖fderiv ℝ f x‖^2 := Finset.sum_le_sum (fun i _ => h_each_le i)
      _ = n * ‖fderiv ℝ f x‖^2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_fderiv_bound : ‖fderiv ℝ f x‖ ≤ C * (1 + ‖x‖^m) := by
    have h1 := h_grad_bound x
    rwa [norm_iteratedFDeriv_one] at h1
  calc ‖carreduChampSelfEuc f x‖
      = |carreduChampSelfEuc f x| := Real.norm_eq_abs _
    _ ≤ n * ‖fderiv ℝ f x‖^2 := h_gamma_bound
    _ ≤ n * (C * (1 + ‖x‖^m))^2 := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
        exact sq_le_sq' (by linarith [norm_nonneg (fderiv ℝ f x)]) h_fderiv_bound
    _ = n * C^2 * (1 + ‖x‖^m)^2 := by ring
    _ ≤ n * C^2 * (4 * (1 + ‖x‖^(2*m))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Arithmetic.rpow_growth_sq_le (norm_nonneg x) hm_nn
    _ = 4 * n * C^2 * (1 + ‖x‖^(2*m)) := by ring
    _ ≤ 4 * (n + 1) * C^2 * (1 + ‖x‖^(2*m)) := by gcongr; linarith

/-- `carreduChampSelfEuc f` is continuous for `C¹` `f`. -/
lemma continuous_carreduChampSelfEuc {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 1 f) : Continuous (carreduChampSelfEuc f) := by
  unfold carreduChampSelfEuc carreduChampEuc
  apply continuous_finsetSum
  intro i _
  suffices hc : Continuous (fun x : GaussianSpaceEuc n => eGrad f x i) from hc.mul hc
  have h_toLp_contDiff : ContDiff ℝ ⊤ (WithLp.toLp (p := 2) (V := Fin n → ℝ)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.contDiff
  have hf' : ContDiff ℝ 1 (fun y : Fin n → ℝ => f (WithLp.toLp 2 y)) :=
    hf.comp (h_toLp_contDiff.of_le (withTopNatInf_le_top 1))
  have h_fderiv_cont : Continuous (fun y => fderiv ℝ (fun z => f (WithLp.toLp 2 z)) y) :=
    hf'.continuous_fderiv (by simp : (1 : WithTop ℕ∞) ≠ 0)
  have h_eval_cont : Continuous (fun x : GaussianSpaceEuc n =>
      (fderiv ℝ (fun z => f (WithLp.toLp 2 z)) x.ofLp) (Pi.single i 1)) := by
    apply Continuous.clm_apply
    · exact h_fderiv_cont.comp (PiLp.continuousLinearEquiv 2 ℝ _).continuous
    · exact continuous_const
  have h_eq : ∀ x : GaussianSpaceEuc n, eGrad f x i =
      (fderiv ℝ (fun z => f (WithLp.toLp 2 z)) x.ofLp) (Pi.single i 1) := by
    intro x
    simp only [eGrad]
    have h_comp1 : DifferentiableAt ℝ (fun y => f (WithLp.toLp 2 y)) x.ofLp := by
      apply DifferentiableAt.comp
      · exact (hf.differentiable (by simp : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
      · exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.differentiable.differentiableAt
    exact gradient_eq_fderiv i h_comp1
  simp only [h_eq]
  exact h_eval_cont

/-- Integrability of `carreduChampSelfEuc f = Γ(f) = Σᵢ (∂ᵢf)²` under Gaussian measure, for `C²`
`f` whose first derivative has polynomial growth.

`Γ(f) ≤ n‖Df‖²` has polynomial growth, hence is integrable against the Gaussian. -/
lemma carreduChampSelfEuc_integrable {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 2 f)
    (hf_deriv_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ 1 f x‖ ≤ C * (1 + ‖x‖^m)) :
    MeasureTheory.Integrable (carreduChampSelfEuc f) (gaussianMeasureEuc n) := by
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let e := MeasurableEquiv.toLp (p := 2) (Fin n → ℝ)
  have h_meas_eq : gaussianMeasureEuc n = γn.map e := rfl

  obtain ⟨C, m, hC_pos, hm_nn, h_grad_bound⟩ := hf_deriv_growth

  let g : (Fin n → ℝ) → ℝ := fun z => carreduChampSelfEuc f (e z)

  -- `‖e z‖ ≤ √n ‖z‖` (Euclidean norm against sup norm)
  have h_norm_bound : ∀ z : Fin n → ℝ, ‖e z‖ ≤ Real.sqrt n * ‖z‖ := fun z => by
    rw [EuclideanSpace.norm_eq]
    have h1 : (∑ i, ‖z i‖^2) ≤ (∑ _i : Fin n, ‖z‖^2) := by
      apply Finset.sum_le_sum
      intro i _
      have hi : ‖z i‖ ≤ ‖z‖ := norm_le_pi_norm z i
      exact sq_le_sq' (by linarith [norm_nonneg (z i)]) hi
    have h2 : (∑ _i : Fin n, ‖z‖^2) = n * ‖z‖^2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc Real.sqrt (∑ i, ‖z i‖^2)
        ≤ Real.sqrt (n * ‖z‖^2) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt n * ‖z‖ := by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg _)]

  -- and `‖z‖ ≤ ‖e z‖`, since each coordinate contributes to the L² norm
  have h_norm_lower : ∀ z : Fin n → ℝ, ‖z‖ ≤ ‖e z‖ := fun z => by
    rw [EuclideanSpace.norm_eq, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    have h_sq : ‖z i‖^2 ≤ ∑ j, ‖z j‖^2 :=
      Finset.single_le_sum (f := fun j => ‖z j‖^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    calc ‖z i‖ = Real.sqrt (‖z i‖^2) := by rw [Real.sqrt_sq (norm_nonneg _)]
      _ ≤ Real.sqrt (∑ j, ‖z j‖^2) := Real.sqrt_le_sqrt h_sq

  -- Growth transfer: 1 + ‖e z‖^m ≤ 1 + (√n)^m ‖z‖^m ≤ K'(1 + ‖z‖^m), with K' depending on n, m
  have hm2_nn : 0 ≤ 2 * m := by linarith

  -- |Γ(f)(e z)| ≤ n C² (1 + ‖e z‖^m)² ≤ n C² (1 + (√n)^m ‖z‖^m)²
  -- ≤ n * C² * (max(1, n^(m/2)))² * (1 + ‖z‖^m)² ≤ K * (1 + ‖z‖^(2m))
  let K := 4 * (n : ℝ) * C^2 * (1 + (n : ℝ)^m)
  have hK_nn : 0 ≤ K := by
    simp only [K]
    positivity

  have h_g_bound : ∀ z : Fin n → ℝ, ‖g z‖ ≤ K * (1 + ‖z‖^(2*m)) := fun z => by
    simp only [g, K]

    have h_fderiv_bound_ez : ‖fderiv ℝ f (e z)‖ ≤ C * (1 + ‖e z‖^m) := by
      have h1 := h_grad_bound (e z)
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at h1
      exact h1

    have h_fderiv_bound : ‖fderiv ℝ f (e z)‖ ≤ C * (1 + (n : ℝ)^(m/2) * ‖z‖^m) := by
      calc ‖fderiv ℝ f (e z)‖
          ≤ C * (1 + ‖e z‖^m) := h_fderiv_bound_ez
        _ ≤ C * (1 + (Real.sqrt n * ‖z‖)^m) := by
            gcongr
            exact h_norm_bound z
        _ = C * (1 + (Real.sqrt n)^m * ‖z‖^m) := by
            rw [Real.mul_rpow (Real.sqrt_nonneg n) (norm_nonneg z)]
        _ = C * (1 + (n : ℝ)^(m/2) * ‖z‖^m) := by
            congr 2
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg n)]
            ring_nf

    -- `Γ f = Σᵢ (∂ᵢf)² ≤ n ‖Df‖²`
    have h_gamma_bound : ‖carreduChampSelfEuc f (e z)‖ ≤ n * ‖fderiv ℝ f (e z)‖^2 := by
      simp only [Real.norm_eq_abs]
      rw [abs_of_nonneg (carreduChampSelfEuc_nonneg f (e z))]
      simp only [carreduChampSelfEuc, carreduChampEuc]
      have h_each_le : ∀ i : Fin n, (eGrad f (e z) i)^2 ≤ ‖fderiv ℝ f (e z)‖^2 := fun i => by
        have h_diff : DifferentiableAt ℝ f (e z) := (hf.differentiable (by decide)).differentiableAt
        have h_le : |eGrad f (e z) i| ≤ ‖fderiv ℝ f (e z)‖ := eGrad_le_fderiv_norm f (e z) i h_diff
        have h_abs_sq : (eGrad f (e z) i)^2 = |eGrad f (e z) i|^2 := by rw [sq_abs]
        rw [h_abs_sq]
        exact sq_le_sq' (by linarith [abs_nonneg (eGrad f (e z) i)]) h_le
      calc ∑ i : Fin n, eGrad f (e z) i * eGrad f (e z) i
          = ∑ i : Fin n, (eGrad f (e z) i)^2 := by congr 1; ext i; ring
        _ ≤ ∑ _i : Fin n, ‖fderiv ℝ f (e z)‖^2 := Finset.sum_le_sum (fun i _ => h_each_le i)
        _ = n * ‖fderiv ℝ f (e z)‖^2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

    have h_sq_bound : (1 + ‖z‖^m)^2 ≤ 4 * (1 + ‖z‖^(2*m)) := by
      have h_rpow_sq : ‖z‖^(2*m) = (‖z‖^m)^2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z)]; ring_nf
      rw [h_rpow_sq]
      exact Arithmetic.one_add_sq_le_four_mul (Real.rpow_nonneg (norm_nonneg z) m)

    have h_poly_bound : (1 + (n : ℝ)^(m/2) * ‖z‖^m)^2 ≤ (1 + (n : ℝ)^m) * (1 + ‖z‖^m)^2 := by
      have h_nm2_sq : ((n : ℝ)^(m/2))^2 = (n : ℝ)^m := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        have : (m / 2) * (2 : ℝ) = m := by ring
        simp only [Nat.cast_ofNat, this]
      calc (1 + (n : ℝ)^(m/2) * ‖z‖^m)^2
          ≤ (1 + ((n : ℝ)^(m/2))^2) * (1 + ‖z‖^m)^2 :=
            Arithmetic.one_add_mul_sq_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)
              (Real.rpow_nonneg (norm_nonneg z) m)
        _ = (1 + (n : ℝ)^m) * (1 + ‖z‖^m)^2 := by rw [h_nm2_sq]

    calc ‖carreduChampSelfEuc f (e z)‖
        ≤ n * ‖fderiv ℝ f (e z)‖^2 := h_gamma_bound
      _ ≤ n * (C * (1 + (n : ℝ)^(m/2) * ‖z‖^m))^2 := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
          exact sq_le_sq' (by linarith [norm_nonneg (fderiv ℝ f (e z))]) h_fderiv_bound
      _ = n * C^2 * (1 + (n : ℝ)^(m/2) * ‖z‖^m)^2 := by ring
      _ ≤ n * C^2 * ((1 + (n : ℝ)^m) * (1 + ‖z‖^m)^2) := by
          apply mul_le_mul_of_nonneg_left h_poly_bound
          positivity
      _ = n * C^2 * (1 + (n : ℝ)^m) * (1 + ‖z‖^m)^2 := by ring
      _ ≤ n * C^2 * (1 + (n : ℝ)^m) * (4 * (1 + ‖z‖^(2*m))) := by
          apply mul_le_mul_of_nonneg_left h_sq_bound
          positivity
      _ = 4 * n * C^2 * (1 + (n : ℝ)^m) * (1 + ‖z‖^(2*m)) := by ring

  -- Dominate by the integrable bound from `polynomial_times_gaussian_integrable`
  have h_poly_int : Integrable (fun z => K * (1 + ‖z‖^(2*m))) γn :=
    polynomial_times_gaussian_integrable K (2*m) hm2_nn

  have h_g_meas : AEStronglyMeasurable g γn := by
    have h_cont : Continuous g := by
      simp only [g]
      have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
      exact (continuous_carreduChampSelfEuc f hf1).comp (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ))
    exact h_cont.aestronglyMeasurable

  have h_g_int : Integrable g γn := Integrable.mono' h_poly_int h_g_meas (ae_of_all _ h_g_bound)

  rw [h_meas_eq]
  exact (integrable_map_equiv e (carreduChampSelfEuc f)).mpr h_g_int

/-- If `f` is `C^(k+1)`, then `carreduChampSelfEuc f = Γ(f)` is `C^k`.

If f is C^(k+1), then Γ(f) = Σᵢ (∂ᵢf)² is C^k since it's built from
products of first derivatives. -/
lemma contDiff_carreduChampSelfEuc {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (k : ℕ∞) (hf : ContDiff ℝ (k + 1) f) : ContDiff ℝ k (carreduChampSelfEuc f) := by
  unfold carreduChampSelfEuc carreduChampEuc
  let equiv := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  have h_toLp_smooth : ContDiff ℝ ⊤ (WithLp.toLp (p := 2) (V := Fin n → ℝ)) := equiv.symm.contDiff
  have h_ofLp_smooth : ContDiff ℝ ⊤ (WithLp.ofLp (p := 2) (V := Fin n → ℝ)) := equiv.contDiff
  have hf' : ContDiff ℝ (k + 1) (fun y : Fin n → ℝ => f (WithLp.toLp 2 y)) :=
    hf.comp (h_toLp_smooth.of_le (withTopNatInf_le_top (k + 1)))
  have h_fderiv_smooth : ContDiff ℝ k (fun y => fderiv ℝ (fun z => f (WithLp.toLp 2 z)) y) :=
    hf'.fderiv_right le_rfl
  -- Each eGrad f · i is C^k when f is C^(k+1)
  have h_eGrad_smooth : ∀ i : Fin n, ContDiff ℝ k (fun x => eGrad f x i) := fun i => by
      have h1 : ContDiff ℝ k (fun x : GaussianSpaceEuc n =>
          (fderiv ℝ (fun z => f (WithLp.toLp 2 z)) x.ofLp) (Pi.single i 1)) := by
        apply ContDiff.clm_apply
        · exact h_fderiv_smooth.comp (h_ofLp_smooth.of_le (withTopNatInf_le_top k))
        · exact contDiff_const
      have h_eq : ∀ x : GaussianSpaceEuc n, eGrad f x i =
          (fderiv ℝ (fun z => f (WithLp.toLp 2 z)) x.ofLp) (Pi.single i 1) := fun x => by
        have h_ne : (↑k + 1 : WithTop ℕ∞) ≠ 0 := withTopNatInf_coe_add_one_ne_zero k
        have h_diff : DifferentiableAt ℝ (fun z => f (WithLp.toLp 2 z)) x.ofLp :=
          (ContDiff.differentiable hf' h_ne).differentiableAt
        simpa [eGrad] using (gradient_eq_fderiv i h_diff)
      simp only [h_eq]
      exact h1
  apply ContDiff.sum
  intro i _
  exact (h_eGrad_smooth i).mul (h_eGrad_smooth i)

/-- `carreduChampSelfEuc f` is differentiable at any point when `f` is `C²`.

Since `Γ(f) = Σᵢ (∂ᵢf)²` is `C¹` when `f` is `C²` (by `contDiff_carreduChampSelfEuc`),
it is differentiable everywhere. -/
lemma differentiableAt_carreduChampSelfEuc {n : ℕ} {f : GaussianSpaceEuc n → ℝ}
    (hf : ContDiff ℝ 2 f) (x : GaussianSpaceEuc n) :
    DifferentiableAt ℝ (carreduChampSelfEuc f) x :=
  ((contDiff_carreduChampSelfEuc f 1 hf).differentiable (by simp : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt

/-- For `C²` `f`: `‖DΓ(f)(x)‖ ≤ 2n²‖Df(x)‖‖D²f(x)‖`.

Since Γ(f) = Σᵢ (∂ᵢf)², we have ∂ⱼΓ(f) = 2 Σᵢ (∂ᵢf)(∂ᵢⱼf),
which is bounded by 2n² * ‖∇f‖ * ‖∇²f‖. -/
lemma fderiv_carreduChampSelfEuc_bound {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 2 f) (x : GaussianSpaceEuc n) :
    ‖fderiv ℝ (carreduChampSelfEuc f) x‖ ≤
      2 * n^2 * ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 2 f x‖ := by
  -- ∂ₖΓ(f)(x) = 2 Σᵢ ∂ᵢf(x) ∂ᵢₖf(x), by `eGrad_carreduChampSelf`
  have hΓ : ContDiff ℝ 1 (carreduChampSelfEuc f) := contDiff_carreduChampSelfEuc f 1 hf
  by_cases hn : n = 0
  · -- When n = 0, GaussianSpaceEuc 0 is 0-dimensional, so fderiv = 0
    subst hn
    have h_zero : ‖fderiv ℝ (carreduChampSelfEuc f) x‖ = 0 := by
      have : Subsingleton (GaussianSpaceEuc 0) := by
        unfold GaussianSpaceEuc
        infer_instance
      simp
    rw [h_zero]
    positivity
  · -- Case n > 0: |∂ₖΓ| ≤ 2n‖∇f‖‖∇²f‖
    have h_each_bound : ∀ k : Fin n, |eGrad (carreduChampSelfEuc f) x k| ≤
        2 * n * ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 2 f x‖ := by
      intro k
      rw [eGrad_carreduChampSelf f hf x k]
      rw [abs_mul, abs_of_pos (by norm_num : (2 : ℝ) > 0)]
      calc 2 * |∑ i : Fin n, eGrad f x i * eHess f x i k|
          ≤ 2 * ∑ i : Fin n, |eGrad f x i * eHess f x i k| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
        _ = 2 * ∑ i : Fin n, |eGrad f x i| * |eHess f x i k| := by
            congr 1
            apply Finset.sum_congr rfl
            intro i _
            rw [abs_mul]
        _ ≤ 2 * ∑ i : Fin n, ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 2 f x‖ := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply Finset.sum_le_sum
            intro i _
            apply mul_le_mul
            · exact eGrad_le_fderiv_norm f x i ((hf.differentiable (by decide)).differentiableAt)
            · exact eHess_le_iteratedFDeriv_norm f hf x i k
            · exact abs_nonneg _
            · exact norm_nonneg _
        _ = 2 * n * ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 2 f x‖ := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            ring
    have h_pos : 0 < n := Nat.pos_of_ne_zero hn
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    -- fderiv Γ x v = ∑ₖ (∂ₖΓ)(x) vₖ
    have hf_diff : DifferentiableAt ℝ (carreduChampSelfEuc f) x :=
      (hΓ.differentiable (by simp : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
    rw [fderiv_eq_sum_eGrad (carreduChampSelfEuc f) x hf_diff v]
    calc |∑ k : Fin n, eGrad (carreduChampSelfEuc f) x k * v.ofLp k|
        ≤ ∑ k : Fin n, |eGrad (carreduChampSelfEuc f) x k * v.ofLp k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin n, |eGrad (carreduChampSelfEuc f) x k| * |v.ofLp k| := by
          apply Finset.sum_congr rfl
          intro k _
          rw [abs_mul]
      _ ≤ ∑ k : Fin n, (2 * n * ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 2 f x‖) * |v.ofLp k| := by
          apply Finset.sum_le_sum
          intro k _
          apply mul_le_mul_of_nonneg_right (h_each_bound k) (abs_nonneg _)
      _ = (2 * n * ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 2 f x‖) * ∑ k : Fin n, |v.ofLp k| := by
          rw [Finset.mul_sum]
      _ ≤ (2 * n * ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 2 f x‖) * (n * ‖v‖) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          -- ∑|vₖ| ≤ n * max|vₖ| ≤ n * ‖v‖₂
          calc ∑ k : Fin n, |v.ofLp k|
              ≤ ∑ _ : Fin n, ‖v‖ := by
                apply Finset.sum_le_sum
                intro k _
                calc |v.ofLp k| = ‖v.ofLp k‖ := (Real.norm_eq_abs _).symm
                  _ = ‖v k‖ := rfl
                  _ ≤ ‖v‖ := PiLp.norm_apply_le v k
            _ = n * ‖v‖ := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = 2 * n * ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 2 f x‖ * (n * ‖v‖) := by ring
      _ = 2 * n^2 * ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 2 f x‖ * ‖v‖ := by ring

/-- For `C³` `f`: `‖D(DΓ(f))(x)‖ ≤ 4n³(‖D²f(x)‖² + ‖Df(x)‖‖D³f(x)‖)`.

The Hessian of Γ(f) = |∇f|² has entries:
  ∂ⱼ∂ₖΓ = 2 Σᵢ [(∂ᵢⱼf)(∂ᵢₖf) + (∂ᵢf)(∂ᵢⱼₖf)]

Each entry is bounded by 2n(‖∂²f‖² + ‖∂f‖‖∂³f‖), and the bilinear
operator norm introduces a factor of n², giving the overall bound 4n³(...). -/
lemma fderiv_fderiv_carreduChampSelfEuc_bound {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 3 f) (x : GaussianSpaceEuc n) :
    ‖fderiv ℝ (fderiv ℝ (carreduChampSelfEuc f)) x‖ ≤
      4 * n^3 * (‖iteratedFDeriv ℝ 2 f x‖^2 +
                 ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖) := by
  -- The Hessian entry ∂ⱼ∂ₖΓ = 2 Σᵢ [(∂ᵢⱼf)(∂ᵢₖf) + (∂ᵢf)(∂ᵢⱼₖf)]
  -- |∂ⱼ∂ₖΓ| ≤ 2 Σᵢ [|∂ᵢⱼf||∂ᵢₖf| + |∂ᵢf||∂ᵢⱼₖf|]
  --         ≤ 2 Σᵢ [‖∂²f‖² + ‖∂f‖‖∂³f‖]
  --         = 2n (‖∂²f‖² + ‖∂f‖‖∂³f‖)
  -- The operator norm of the bilinear form is bounded by n² times the max entry:
  --   ‖fderiv (fderiv Γ) x‖ ≤ n² * 2n * (...) = 2n³ * (...) ≤ 4n³ * (...)
  by_cases hn : n = 0
  · -- When n = 0, the space is trivial
    subst hn
    have h_sub : Subsingleton (GaussianSpaceEuc 0) := by
      unfold GaussianSpaceEuc; infer_instance
    simp
  · -- Case n > 0
    have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)
    have hΓ : ContDiff ℝ 2 (carreduChampSelfEuc f) := contDiff_carreduChampSelfEuc f 2 hf
    have hΓ1 : ContDiff ℝ 1 (carreduChampSelfEuc f) := hΓ.of_le (by norm_num)
    have h_pos : 0 < n := Nat.pos_of_ne_zero hn
    -- Bound on each Hessian entry |eHess Γ x j k| ≤ 2n(‖∂²f‖² + ‖∂f‖‖∂³f‖)
    have h_entry_bound : ∀ j k : Fin n, |eHess (carreduChampSelfEuc f) x j k| ≤
        2 * n * (‖iteratedFDeriv ℝ 2 f x‖^2 + ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖) := by
      intro j k
      have hf_diff : DifferentiableAt ℝ f x := (hf.differentiable (by decide)).differentiableAt
      -- Each term |eHess f i j| ≤ ‖∂²f‖, |eGrad f i| ≤ ‖∂f‖, |eThirdDeriv f i j k| ≤ ‖∂³f‖
      have h_hess_bound : ∀ i : Fin n, |eHess f x i j| * |eHess f x i k| ≤
          ‖iteratedFDeriv ℝ 2 f x‖^2 := by
        intro i
        calc |eHess f x i j| * |eHess f x i k|
            ≤ ‖iteratedFDeriv ℝ 2 f x‖ * ‖iteratedFDeriv ℝ 2 f x‖ := by
              apply mul_le_mul (eHess_le_iteratedFDeriv_norm f hf2 x i j)
                (eHess_le_iteratedFDeriv_norm f hf2 x i k) (abs_nonneg _) (norm_nonneg _)
          _ = ‖iteratedFDeriv ℝ 2 f x‖^2 := by ring
      have h_grad_third_bound : ∀ i : Fin n, |eGrad f x i| * |eThirdDeriv f x i j k| ≤
          ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖ := by
        intro i
        apply mul_le_mul (eGrad_le_fderiv_norm f x i hf_diff)
          (eThirdDeriv_le_iteratedFDeriv_norm f hf x i j k) (abs_nonneg _) (norm_nonneg _)
      rw [eHess_carreduChampSelf f hf x j k]
      rw [abs_mul, abs_of_pos (by norm_num : (2 : ℝ) > 0)]
      calc 2 * |∑ i : Fin n, (eHess f x i j * eHess f x i k + eGrad f x i * eThirdDeriv f x i j k)|
          ≤ 2 * ∑ i : Fin n, |eHess f x i j * eHess f x i k + eGrad f x i * eThirdDeriv f x i j k| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
        _ ≤ 2 * ∑ i : Fin n, (|eHess f x i j * eHess f x i k| + |eGrad f x i * eThirdDeriv f x i j k|) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply Finset.sum_le_sum; intro i _
            exact abs_add_le _ _
        _ = 2 * ∑ i : Fin n, (|eHess f x i j| * |eHess f x i k| + |eGrad f x i| * |eThirdDeriv f x i j k|) := by
            congr 1; apply Finset.sum_congr rfl; intro i _
            rw [abs_mul, abs_mul]
        _ ≤ 2 * ∑ i : Fin n, (‖iteratedFDeriv ℝ 2 f x‖^2 + ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply Finset.sum_le_sum; intro i _
            exact add_le_add (h_hess_bound i) (h_grad_third_bound i)
        _ = 2 * n * (‖iteratedFDeriv ℝ 2 f x‖^2 + ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖) := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    -- For bilinear B(v,w) = Σⱼₖ Mⱼₖ vⱼ wₖ with |Mⱼₖ| ≤ M:
    -- |B(v,w)| ≤ M * Σⱼ|vⱼ| * Σₖ|wₖ| ≤ M * (n‖v‖)(n‖w‖) = M * n² * ‖v‖‖w‖
    -- So ‖B‖ ≤ M * n²
    have hΓ_diff : DifferentiableAt ℝ (carreduChampSelfEuc f) x :=
      (hΓ1.differentiable (by simp : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
    have hΓ_diff2 : DifferentiableAt ℝ (fderiv ℝ (carreduChampSelfEuc f)) x := by
      have hle : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
      have h : ContDiff ℝ 1 (fderiv ℝ (carreduChampSelfEuc f)) := hΓ.fderiv_right (m := 1) hle
      exact h.differentiable (by simp : (1 : WithTop ℕ∞) ≠ 0) |>.differentiableAt
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    -- |D²Γ(x)(v, w)| = |Σⱼₖ ∂ⱼ∂ₖΓ(x) vⱼ wₖ|
    have h_expr : fderiv ℝ (fderiv ℝ (carreduChampSelfEuc f)) x v w =
        ∑ j : Fin n, ∑ k : Fin n, eHess (carreduChampSelfEuc f) x j k * v.ofLp j * w.ofLp k :=
      fderiv_fderiv_eq_sum_eHess (carreduChampSelfEuc f) hΓ x v w
    rw [h_expr]
    calc |∑ j : Fin n, ∑ k : Fin n, eHess (carreduChampSelfEuc f) x j k * v.ofLp j * w.ofLp k|
        ≤ ∑ j : Fin n, ∑ k : Fin n, |eHess (carreduChampSelfEuc f) x j k * v.ofLp j * w.ofLp k| := by
          apply le_trans (Finset.abs_sum_le_sum_abs _ _)
          apply Finset.sum_le_sum; intro j _
          exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, ∑ k : Fin n, |eHess (carreduChampSelfEuc f) x j k| * |v.ofLp j| * |w.ofLp k| := by
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro k _
          rw [abs_mul, abs_mul]
      _ ≤ ∑ j : Fin n, ∑ k : Fin n, (2 * n * (‖iteratedFDeriv ℝ 2 f x‖^2 +
            ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖)) * |v.ofLp j| * |w.ofLp k| := by
          apply Finset.sum_le_sum; intro j _
          apply Finset.sum_le_sum; intro k _
          apply mul_le_mul_of_nonneg_right
          apply mul_le_mul_of_nonneg_right (h_entry_bound j k) (abs_nonneg _)
          exact abs_nonneg _
      _ = (2 * n * (‖iteratedFDeriv ℝ 2 f x‖^2 + ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖)) *
            (∑ j : Fin n, |v.ofLp j|) * (∑ k : Fin n, |w.ofLp k|) := by
          have h_factor : ∀ c : ℝ, ∀ a b : Fin n → ℝ,
              ∑ j : Fin n, ∑ k : Fin n, c * a j * b k = c * (∑ j, a j) * (∑ k, b k) := by
            intro c a b
            conv_lhs =>
              arg 2; ext j
              rw [← Finset.mul_sum]
              rw [show c * a j * (∑ k, b k) = c * (∑ k, b k) * a j by ring]
            rw [← Finset.mul_sum]
            ring
          exact h_factor _ (fun j => |v.ofLp j|) (fun k => |w.ofLp k|)
      _ ≤ (2 * n * (‖iteratedFDeriv ℝ 2 f x‖^2 + ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖)) *
            (n * ‖v‖) * (n * ‖w‖) := by
          have hv_sum : ∑ j : Fin n, |v.ofLp j| ≤ n * ‖v‖ := by
            calc ∑ j : Fin n, |v.ofLp j|
                ≤ ∑ _ : Fin n, ‖v‖ := by
                  apply Finset.sum_le_sum; intro j _
                  calc |v.ofLp j| = ‖v.ofLp j‖ := (Real.norm_eq_abs _).symm
                    _ = ‖v j‖ := rfl
                    _ ≤ ‖v‖ := PiLp.norm_apply_le v j
              _ = n * ‖v‖ := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          have hw_sum : ∑ k : Fin n, |w.ofLp k| ≤ n * ‖w‖ := by
            calc ∑ k : Fin n, |w.ofLp k|
                ≤ ∑ _ : Fin n, ‖w‖ := by
                  apply Finset.sum_le_sum; intro k _
                  calc |w.ofLp k| = ‖w.ofLp k‖ := (Real.norm_eq_abs _).symm
                    _ = ‖w k‖ := rfl
                    _ ≤ ‖w‖ := PiLp.norm_apply_le w k
              _ = n * ‖w‖ := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          have h_coef_nonneg : 0 ≤ 2 * n * (‖iteratedFDeriv ℝ 2 f x‖^2 + ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖) := by
            positivity
          calc (2 * n * (‖iteratedFDeriv ℝ 2 f x‖^2 + ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖)) *
                  (∑ j : Fin n, |v.ofLp j|) * (∑ k : Fin n, |w.ofLp k|)
              ≤ (2 * n * (‖iteratedFDeriv ℝ 2 f x‖^2 + ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖)) *
                  (n * ‖v‖) * (∑ k : Fin n, |w.ofLp k|) := by
                apply mul_le_mul_of_nonneg_right
                apply mul_le_mul_of_nonneg_left hv_sum h_coef_nonneg
                apply Finset.sum_nonneg; intro k _; exact abs_nonneg _
            _ ≤ (2 * n * (‖iteratedFDeriv ℝ 2 f x‖^2 + ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖)) *
                  (n * ‖v‖) * (n * ‖w‖) := by
                apply mul_le_mul_of_nonneg_left hw_sum
                apply mul_nonneg h_coef_nonneg
                apply mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _)
      _ = 2 * n^3 * (‖iteratedFDeriv ℝ 2 f x‖^2 + ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖) *
            ‖v‖ * ‖w‖ := by ring
      _ ≤ 4 * n^3 * (‖iteratedFDeriv ℝ 2 f x‖^2 + ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖) *
            ‖v‖ * ‖w‖ := by
          have hn3 : (0 : ℝ) ≤ (n : ℝ)^3 := by positivity
          have h_nonneg : 0 ≤ (‖iteratedFDeriv ℝ 2 f x‖^2 + ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖) *
                ‖v‖ * ‖w‖ := by positivity
          nlinarith [hn3, h_nonneg]

/-- `‖D²Γ(f)(x)‖ ≤ 4n³(‖D²f(x)‖² + ‖Df(x)‖‖D³f(x)‖)` for `C³` `f`: the bound of
`fderiv_fderiv_carreduChampSelfEuc_bound`, stated for `iteratedFDeriv ℝ 2`. -/
lemma iteratedFDeriv_two_carreduChampSelfEuc_bound {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 3 f) (x : GaussianSpaceEuc n) :
    ‖iteratedFDeriv ℝ 2 (carreduChampSelfEuc f) x‖ ≤
      4 * n^3 * (‖iteratedFDeriv ℝ 2 f x‖^2 +
                 ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖) := by
  by_cases hn : n = 0
  · subst hn
    -- For n = 0, the space is trivial and iteratedFDeriv is 0
    have h_sub : Subsingleton (GaussianSpaceEuc 0) := by
      unfold GaussianSpaceEuc
      infer_instance
    have h_zero : iteratedFDeriv ℝ 2 (carreduChampSelfEuc f) x = 0 := by
      ext v
      have : v = 0 := Subsingleton.eq_zero v
      simp [this]
    simp [h_zero]
  · -- D²Γ(x)(v, w) = fderiv (fderiv Γ) x v w; apply `fderiv_fderiv_carreduChampSelfEuc_bound`
    have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
    have hΓ : ContDiff ℝ 2 (carreduChampSelfEuc f) := contDiff_carreduChampSelfEuc f 2 hf
    have h_pos : 0 < n := Nat.pos_of_ne_zero hn
    have h_bound_nonneg : 0 ≤ 4 * n^3 * (‖iteratedFDeriv ℝ 2 f x‖^2 +
        ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖) := by
      apply mul_nonneg
      · apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
        exact pow_nonneg (Nat.cast_nonneg n) 3
      · apply add_nonneg (sq_nonneg _)
        exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    refine ContinuousMultilinearMap.opNorm_le_bound h_bound_nonneg ?_
    intro m
    have h_eq : iteratedFDeriv ℝ 2 (carreduChampSelfEuc f) x m =
        fderiv ℝ (fderiv ℝ (carreduChampSelfEuc f)) x (m 0) (m 1) := by
      exact iteratedFDeriv_two_apply (carreduChampSelfEuc f) x m
    rw [h_eq]
    have hΓ1 : ContDiff ℝ 1 (carreduChampSelfEuc f) := hΓ.of_le (by norm_num)
    have hΓ_diff : DifferentiableAt ℝ (carreduChampSelfEuc f) x :=
      (hΓ1.differentiable (by simp : (1 : WithTop ℕ∞) ≠ 0)).differentiableAt
    have hΓ_diff2 : DifferentiableAt ℝ (fderiv ℝ (carreduChampSelfEuc f)) x := by
      have hle : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
      have h : ContDiff ℝ 1 (fderiv ℝ (carreduChampSelfEuc f)) := hΓ.fderiv_right (m := 1) hle
      exact h.differentiable (by simp : (1 : WithTop ℕ∞) ≠ 0) |>.differentiableAt
    calc ‖fderiv ℝ (fderiv ℝ (carreduChampSelfEuc f)) x (m 0) (m 1)‖
        ≤ ‖fderiv ℝ (fderiv ℝ (carreduChampSelfEuc f)) x (m 0)‖ * ‖m 1‖ := by
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ (fderiv ℝ (carreduChampSelfEuc f)) x‖ * ‖m 0‖ * ‖m 1‖ := by
          apply mul_le_mul_of_nonneg_right
          · exact ContinuousLinearMap.le_opNorm _ _
          · exact norm_nonneg _
      _ = ‖fderiv ℝ (fderiv ℝ (carreduChampSelfEuc f)) x‖ * (‖m 0‖ * ‖m 1‖) := by ring
      _ ≤ 4 * n^3 * (‖iteratedFDeriv ℝ 2 f x‖^2 + ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖) *
            (‖m 0‖ * ‖m 1‖) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact fderiv_fderiv_carreduChampSelfEuc_bound f hf x
      _ = 4 * n^3 * (‖iteratedFDeriv ℝ 2 f x‖^2 + ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖) *
            ∏ i, ‖m i‖ := by
          simp only [Fin.prod_univ_two]

/-- `∫ L(Γ(f)) dγ = 0` for `C⁴` `f` whose derivatives of order `≤ 4` have polynomial growth.

It is `integral_ouGeneratorEuc_eq_zero` applied to `g = Γ(f) = carreduChampSelfEuc f`, which is
`C²` with polynomially growing first and second derivatives. -/
lemma integral_ouGeneratorEuc_carreduChampSelfEuc_eq_zero {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 4 f)
    (hf_deriv_growth : ∀ k : ℕ, k ≤ 4 → ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C * (1 + ‖x‖^m)) :
    ∫ x, ouGeneratorEuc (carreduChampSelfEuc f) x ∂gaussianMeasureEuc n = 0 := by
  have hf3 : ContDiff ℝ 3 f := hf.of_le (by norm_num)
  have hΓ_diff : ContDiff ℝ 2 (carreduChampSelfEuc f) :=
    contDiff_carreduChampSelfEuc f 2 hf3
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have h1 := hf_deriv_growth 1 (by norm_num)
  have hΓ_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖carreduChampSelfEuc f x‖ ≤ C * (1 + ‖x‖^m) :=
    carreduChampSelfEuc_growth f hf1 h1
  -- Gradient and Hessian growth bounds for Γ(f) from the derivative estimates above
  have hΓ_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖fderiv ℝ (carreduChampSelfEuc f) x‖ ≤ C * (1 + ‖x‖^m) := by
    obtain ⟨C1, m1, hC1, hm1, h1_bound⟩ := hf_deriv_growth 1 (by norm_num)
    obtain ⟨C2, m2, hC2, hm2, h2_bound⟩ := hf_deriv_growth 2 (by norm_num)
    -- From fderiv_carreduChampSelfEuc_bound: ‖fderiv Γ‖ ≤ 2n² ‖∂f‖ ‖∂²f‖
    -- Use exponent m1 + m2 since products of polynomial growth have additive exponents
    use 8 * (n + 1)^2 * C1 * C2, m1 + m2
    refine ⟨by positivity, by linarith, fun x => ?_⟩
    have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
    calc ‖fderiv ℝ (carreduChampSelfEuc f) x‖
        ≤ 2 * n^2 * ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 2 f x‖ :=
          fderiv_carreduChampSelfEuc_bound f hf2 x
      _ = 2 * n^2 * ‖iteratedFDeriv ℝ 1 f x‖ * ‖iteratedFDeriv ℝ 2 f x‖ := by
          rw [norm_iteratedFDeriv_one]
      _ ≤ 2 * n^2 * (C1 * (1 + ‖x‖^m1)) * (C2 * (1 + ‖x‖^m2)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (h1_bound x) (by positivity))
            (h2_bound x) (norm_nonneg _) (by positivity)
      _ = 2 * n^2 * C1 * C2 * ((1 + ‖x‖^m1) * (1 + ‖x‖^m2)) := by ring
      _ ≤ 2 * n^2 * C1 * C2 * (4 * (1 + ‖x‖^(m1 + m2))) := by
          have h_coeff : 0 ≤ 2 * (n : ℝ)^2 * C1 * C2 := by positivity
          exact mul_le_mul_of_nonneg_left
            (Arithmetic.rpow_growth_prod_le (norm_nonneg x) hm1 hm2) h_coeff
      _ = 8 * n^2 * C1 * C2 * (1 + ‖x‖^(m1 + m2)) := by ring
      _ ≤ 8 * (n + 1)^2 * C1 * C2 * (1 + ‖x‖^(m1 + m2)) := by
          gcongr
          simp only [le_add_iff_nonneg_right, zero_le_one]
  have hΓ_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ 2 (carreduChampSelfEuc f) x‖ ≤ C * (1 + ‖x‖^m) := by
    -- The Hessian of Γ(f) involves products of second derivatives and first*third derivatives
    obtain ⟨C1, m1, hC1, hm1, h1_bound⟩ := hf_deriv_growth 1 (by norm_num)
    obtain ⟨C2, m2, hC2, hm2, h2_bound⟩ := hf_deriv_growth 2 (by norm_num)
    obtain ⟨C3, m3, hC3, hm3, h3_bound⟩ := hf_deriv_growth 3 (by norm_num)
    -- The exponent 2m₂ + m₁ + m₃ dominates 2m₂ (from (∂²f)²) and m₁ + m₃ (from ∂f·∂³f)
    use 32 * (n + 1)^3 * (C1 * C3 + C2^2), 2 * m2 + m1 + m3
    refine ⟨by positivity, by linarith, fun x => ?_⟩
    have h_norm_eq : ‖iteratedFDeriv ℝ 2 (carreduChampSelfEuc f) x‖ =
        ‖fderiv ℝ (fderiv ℝ (carreduChampSelfEuc f)) x‖ := by
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    rw [h_norm_eq]
    have hb1 : ‖fderiv ℝ f x‖ ≤ C1 * (1 + ‖x‖^m1) := by
      rw [← norm_iteratedFDeriv_one]; exact h1_bound x
    have hb2 : ‖iteratedFDeriv ℝ 2 f x‖ ≤ C2 * (1 + ‖x‖^m2) := h2_bound x
    have hb3 : ‖iteratedFDeriv ℝ 3 f x‖ ≤ C3 * (1 + ‖x‖^m3) := h3_bound x
    calc ‖fderiv ℝ (fderiv ℝ (carreduChampSelfEuc f)) x‖
        ≤ 4 * n^3 * (‖iteratedFDeriv ℝ 2 f x‖^2 + ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 3 f x‖) :=
          fderiv_fderiv_carreduChampSelfEuc_bound f hf3 x
      _ ≤ 4 * n^3 * ((C2 * (1 + ‖x‖^m2))^2 +
            (C1 * (1 + ‖x‖^m1)) * (C3 * (1 + ‖x‖^m3))) := by gcongr
      _ = 4 * n^3 * (C2^2 * (1 + ‖x‖^m2)^2 + C1 * C3 * (1 + ‖x‖^m1) * (1 + ‖x‖^m3)) := by ring
      _ ≤ 4 * n^3 * (C2^2 * (4 * (1 + ‖x‖^(2*m2))) +
            C1 * C3 * (4 * (1 + ‖x‖^(m1 + m3)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left
              (Arithmetic.rpow_growth_sq_le (norm_nonneg x) hm2) (sq_nonneg _)
          · have hp := Arithmetic.rpow_growth_prod_le (norm_nonneg x) hm1 hm3
            have h1 : C1 * C3 * (1 + ‖x‖^m1) * (1 + ‖x‖^m3) =
                C1 * C3 * ((1 + ‖x‖^m1) * (1 + ‖x‖^m3)) := by ring
            rw [h1]
            exact mul_le_mul_of_nonneg_left hp (mul_nonneg (le_of_lt hC1) (le_of_lt hC3))
      _ = 16 * n^3 * (C2^2 * (1 + ‖x‖^(2*m2)) + C1 * C3 * (1 + ‖x‖^(m1 + m3))) := by ring
      _ ≤ 16 * n^3 * (C2^2 * (2 * (1 + ‖x‖^(2*m2 + m1 + m3))) +
            C1 * C3 * (2 * (1 + ‖x‖^(2*m2 + m1 + m3)))) := by
          gcongr
          · exact Arithmetic.rpow_growth_exp_mono (norm_nonneg x) (by linarith) (by linarith)
          · exact Arithmetic.rpow_growth_exp_mono (norm_nonneg x) (by linarith) (by linarith)
      _ = 32 * n^3 * (C2^2 + C1 * C3) * (1 + ‖x‖^(2*m2 + m1 + m3)) := by ring
      _ ≤ 32 * (n + 1)^3 * (C1 * C3 + C2^2) * (1 + ‖x‖^(2*m2 + m1 + m3)) := by
          have hn : (n : ℝ) ≤ n + 1 := by linarith
          have hc : C2^2 + C1 * C3 = C1 * C3 + C2^2 := by ring
          rw [hc]
          gcongr
  exact integral_ouGeneratorEuc_eq_zero (carreduChampSelfEuc f) hΓ_diff hΓ_growth
    hΓ_grad_growth hΓ_hess_growth

/-- Integrability of `carreduChamp2Euc f = Γ₂(f)` under Gaussian measure, for `C³` `f` whose
first and second derivatives have polynomial growth.

By `carreduChamp2Euc_eq_hessNormSq_add_gamma`: `Γ₂(f) = |Hess f|² + Γ(f)`.
Both terms have polynomial growth, hence Γ₂(f) is integrable. -/
lemma carreduChamp2Euc_integrable {n : ℕ} (f : GaussianSpaceEuc n → ℝ)
    (hf : ContDiff ℝ 3 f)
    (hf_grad_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ 1 f x‖ ≤ C * (1 + ‖x‖^m))
    (hf_hess_growth : ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧
      ∀ x, ‖iteratedFDeriv ℝ 2 f x‖ ≤ C * (1 + ‖x‖^m)) :
    MeasureTheory.Integrable (carreduChamp2Euc f) (gaussianMeasureEuc n) := by
  -- By carreduChamp2Euc_eq_hessNormSq_add_gamma: Γ₂(f) = eHessNormSq f + carreduChampSelfEuc f
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)

  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let e := MeasurableEquiv.toLp (p := 2) (Fin n → ℝ)
  have h_meas_eq : gaussianMeasureEuc n = γn.map e := rfl

  -- 1. `Γ f` is integrable
  have h_gamma_int : MeasureTheory.Integrable (carreduChampSelfEuc f) (gaussianMeasureEuc n) :=
    carreduChampSelfEuc_integrable f hf2 hf_grad_growth

  -- 2. `eHessNormSq f` is integrable:
  -- eHessNormSq f x = Σᵢⱼ (eHess f x i j)² ≤ n² * ‖iteratedFDeriv 2 f x‖²
  obtain ⟨C, m, hC_pos, hm_nn, h_hess_bound⟩ := hf_hess_growth

  have h_hess_norm_bound : ∀ x, eHessNormSq f x ≤ n^2 * ‖iteratedFDeriv ℝ 2 f x‖^2 := by
    intro x
    simp only [eHessNormSq]
    have h_sum_bound : ∑ i : Fin n, ∑ j : Fin n, (eHess f x i j)^2 ≤
        ∑ _i : Fin n, ∑ _j : Fin n, ‖iteratedFDeriv ℝ 2 f x‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      have h := eHess_le_iteratedFDeriv_norm f hf2 x i j
      calc (eHess f x i j)^2 ≤ |eHess f x i j|^2 := by rw [sq_abs]
        _ ≤ ‖iteratedFDeriv ℝ 2 f x‖^2 := by
          apply sq_le_sq'
          · have h1 : 0 ≤ |eHess f x i j| := abs_nonneg _
            have h2 : 0 ≤ ‖iteratedFDeriv ℝ 2 f x‖ := norm_nonneg _
            linarith
          · exact h
    calc ∑ i, ∑ j, (eHess f x i j)^2
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, ‖iteratedFDeriv ℝ 2 f x‖^2 := h_sum_bound
      _ = n * (n * ‖iteratedFDeriv ℝ 2 f x‖^2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = n^2 * ‖iteratedFDeriv ℝ 2 f x‖^2 := by ring

  -- eHessNormSq f has polynomial growth with exponent 2m
  have h_eHessNormSq_growth : ∀ x, |eHessNormSq f x| ≤ n^2 * C^2 * (1 + ‖x‖^m)^2 := by
    intro x
    have hnn : 0 ≤ eHessNormSq f x := by
      simp only [eHessNormSq]
      apply Finset.sum_nonneg
      intro i _
      apply Finset.sum_nonneg
      intro j _
      exact sq_nonneg _
    rw [abs_of_nonneg hnn]
    calc eHessNormSq f x
        ≤ n^2 * ‖iteratedFDeriv ℝ 2 f x‖^2 := h_hess_norm_bound x
      _ ≤ n^2 * (C * (1 + ‖x‖^m))^2 := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          apply sq_le_sq'
          · have h1 : 0 ≤ ‖iteratedFDeriv ℝ 2 f x‖ := norm_nonneg _
            have h2 : 0 ≤ C * (1 + ‖x‖^m) := by positivity
            linarith
          · exact h_hess_bound x
      _ = n^2 * C^2 * (1 + ‖x‖^m)^2 := by ring

  have h_sq_bound : ∀ a : ℝ, 0 ≤ a → (1 + a^m)^2 ≤ 4 * (1 + a^(2*m)) := by
    intro a ha
    by_cases ha1 : a ≤ 1
    · have h1 : a^m ≤ 1 := Real.rpow_le_one ha ha1 hm_nn
      have h1' : 1 + a^m ≤ 2 := by linarith
      have h0 : 0 ≤ a^m := Real.rpow_nonneg ha m
      have h2 : (1 + a^m)^2 ≤ 2^2 := sq_le_sq' (by linarith) h1'
      have h3 : 0 ≤ a^(2*m) := Real.rpow_nonneg ha (2*m)
      linarith
    · push Not at ha1
      have ham : 1 ≤ a^m := Real.one_le_rpow (le_of_lt ha1) hm_nn
      have h0 : 0 ≤ a^m := Real.rpow_nonneg ha m
      have h2 : (1 + a^m)^2 ≤ (2 * a^m)^2 := sq_le_sq' (by linarith) (by linarith)
      have h3 : (2 * a^m)^2 = 4 * (a^m)^2 := by ring
      have h4 : (a^m)^2 = a^(2*m) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (zero_lt_one.trans ha1))]
        ring_nf
      linarith [sq_nonneg (a^m)]

  have h_norm_bound : ∀ z : Fin n → ℝ, ‖e z‖ ≤ Real.sqrt n * ‖z‖ := fun z => by
    rw [EuclideanSpace.norm_eq]
    have h1 : (∑ i, ‖z i‖^2) ≤ (∑ _i : Fin n, ‖z‖^2) := by
      apply Finset.sum_le_sum
      intro i _
      apply sq_le_sq'
      · have h1 : 0 ≤ ‖z i‖ := norm_nonneg _
        have h2 : 0 ≤ ‖z‖ := norm_nonneg _
        linarith
      · exact norm_le_pi_norm z i
    calc Real.sqrt (∑ i, ‖z i‖^2)
        ≤ Real.sqrt (∑ _i : Fin n, ‖z‖^2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (n * ‖z‖^2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      _ = Real.sqrt n * ‖z‖ := by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg _)]

  have h_eHessNormSq_int : MeasureTheory.Integrable (eHessNormSq f) (gaussianMeasureEuc n) := by
    rw [h_meas_eq]
    rw [MeasureTheory.integrable_map_equiv e (μ := γn) (eHessNormSq f)]
    -- Use direct polynomial bound: eHessNormSq f (e z) ≤ n² C² (1 + ‖e z‖^m)²
    -- Since ‖e z‖ ≤ √n * ‖z‖, we get a polynomial bound in ‖z‖
    have h_bound : ∀ z, ‖(eHessNormSq f ∘ e) z‖ ≤
        4 * (n : ℝ)^2 * C^2 * (1 + n) ^ m * (1 + ‖z‖^(2*m)) := fun z => by
      simp only [Function.comp_apply]
      have hnn : 0 ≤ eHessNormSq f (e z) := by
        simp only [eHessNormSq]
        apply Finset.sum_nonneg; intro i _; apply Finset.sum_nonneg; intro j _; exact sq_nonneg _
      rw [Real.norm_of_nonneg hnn]
      have h := h_eHessNormSq_growth (e z)
      rw [abs_of_nonneg hnn] at h
      calc eHessNormSq f (e z)
          ≤ (n : ℝ)^2 * C^2 * (1 + ‖e z‖^m)^2 := h
        _ ≤ (n : ℝ)^2 * C^2 * (4 * (1 + ‖e z‖^(2*m))) := by
            apply mul_le_mul_of_nonneg_left (h_sq_bound ‖e z‖ (norm_nonneg _))
            apply mul_nonneg (sq_nonneg _) (sq_nonneg _)
        _ = 4 * (n : ℝ)^2 * C^2 * (1 + ‖e z‖^(2*m)) := by ring
        _ ≤ 4 * (n : ℝ)^2 * C^2 * (1 + (Real.sqrt n * ‖z‖)^(2*m)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply add_le_add (le_refl 1)
            apply Real.rpow_le_rpow (norm_nonneg _) (h_norm_bound z) (by linarith)
        _ = 4 * (n : ℝ)^2 * C^2 * (1 + (Real.sqrt n)^(2*m) * ‖z‖^(2*m)) := by
            rw [Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _)]
        _ ≤ 4 * (n : ℝ)^2 * C^2 * (1 + (1 + n)^m * ‖z‖^(2*m)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply add_le_add (le_refl 1)
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg _) _)
            have h1 : (Real.sqrt n)^(2*m) = n^m := by
              have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
              simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul hn]
              congr 1
              ring
            rw [h1]
            exact Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith : (n : ℝ) ≤ 1 + n) hm_nn
        _ ≤ 4 * (n : ℝ)^2 * C^2 * ((1 + n)^m + (1 + n)^m * ‖z‖^(2*m)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have h1 : 1 ≤ (1 + n : ℝ)^m := Real.one_le_rpow (by linarith : 1 ≤ 1 + (n : ℝ)) hm_nn
            linarith
        _ = 4 * (n : ℝ)^2 * C^2 * (1 + n)^m * (1 + ‖z‖^(2*m)) := by ring
    have h_poly_int : Integrable (fun z => 4 * (n : ℝ)^2 * C^2 * (1 + n)^m * (1 + ‖z‖^(2*m))) γn :=
      polynomial_times_gaussian_integrable (4 * (n : ℝ)^2 * C^2 * (1 + n)^m) (2*m) (by linarith)
    have h_meas : AEStronglyMeasurable (eHessNormSq f ∘ e) γn := by
      have h_cont : Continuous (eHessNormSq f ∘ e) := by
        apply Continuous.comp
        · -- continuity of `eHessNormSq f`
          unfold eHessNormSq
          apply continuous_finsetSum
          intro i _
          apply continuous_finsetSum
          intro j _
          apply Continuous.pow
          exact (eHess_contDiff f (m := 1) hf i j).continuous
        · exact PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)
      exact h_cont.aestronglyMeasurable
    exact Integrable.mono' h_poly_int h_meas (ae_of_all _ h_bound)

  -- Γ₂(f) = eHessNormSq f + carreduChampSelfEuc f is integrable
  have h_eq : ∀ x, carreduChamp2Euc f x = eHessNormSq f x + carreduChampSelfEuc f x :=
    carreduChamp2Euc_eq_hessNormSq_add_gamma f hf
  conv => lhs; ext x; rw [h_eq x]
  exact Integrable.add h_eHessNormSq_int h_gamma_int


set_option maxHeartbeats 1800000
/-- Pointwise bound on the Ornstein–Uhlenbeck generator: for `Γ` differentiable at `x`,
`‖LΓ(x)‖ ≤ n‖D²Γ(x)‖ + n‖x‖‖DΓ(x)‖`. -/
lemma ouGeneratorEuc_norm_le {n : ℕ} (Γ : GaussianSpaceEuc n → ℝ)
    (x : GaussianSpaceEuc n) (hΓ : DifferentiableAt ℝ Γ x) :
    ‖ouGeneratorEuc Γ x‖ ≤ n * ‖fderiv ℝ (fderiv ℝ Γ) x‖ + n * ‖x‖ * ‖fderiv ℝ Γ x‖ := by
  -- The OU generator is L(Γ)(x) = ∑ᵢ (∂²Γ/∂xᵢ² - xᵢ · ∂Γ/∂xᵢ)
  -- By triangle inequality: |L(Γ)| ≤ ∑ᵢ |∂²Γ/∂xᵢ²| + |xᵢ| · |∂Γ/∂xᵢ|
  -- Each |∂²Γ/∂xᵢ²| ≤ ‖Hess Γ‖, and |∂Γ/∂xᵢ| ≤ ‖∇Γ‖
  -- So |L(Γ)| ≤ n · ‖Hess Γ‖ + n · ‖x‖ · ‖∇Γ‖
  simp only [ouGeneratorEuc, ouGenerator]
  have h_n_pos : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 := norm_sum_le (Finset.univ : Finset (Fin n)) fun i =>
    iteratedFDeriv ℝ 2 (fun y => Γ (WithLp.toLp 2 y)) x.ofLp ![Pi.single i (1 : ℝ), Pi.single i (1 : ℝ)] -
    x.ofLp i * gradient' (fun y => Γ (WithLp.toLp 2 y)) x.ofLp i
  have h_coord_bound : ∀ i : Fin n, ‖x.ofLp i‖ ≤ ‖x‖ := fun i => WithLp_coord_le_norm x i
  have h_sum_coord : (∑ i : Fin n, ‖x.ofLp i‖) ≤ n * ‖x‖ := WithLp_sum_coord_le x
  have h_iter_fderiv : ‖iteratedFDeriv ℝ 2 Γ x‖ ≤ ‖fderiv ℝ (fderiv ℝ Γ) x‖ := by
    rw [iteratedFDeriv_succ_eq_comp_right]
    -- The currying equivalence is an isometry, so it preserves norms
    simp only [Function.comp_apply]
    rw [LinearIsometryEquiv.norm_map]
    have h1 : ‖iteratedFDeriv ℝ 1 (fderiv ℝ Γ) x‖ = ‖fderiv ℝ (fderiv ℝ Γ) x‖ := by
      rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_zero_eq_comp]
      simp only [Function.comp_apply, LinearIsometryEquiv.norm_map]
    exact le_of_eq h1
  -- |∂f/∂xᵢ(x)| = |⟨∇f(x), eᵢ⟩| ≤ ‖∇f(x)‖ = ‖fderiv f x‖
  have h_grad_component_bound : ∀ i : Fin n,
      ‖gradient' (fun y => Γ (WithLp.toLp 2 y)) x.ofLp i‖ ≤ ‖fderiv ℝ Γ x‖ := fun i => by
    have h_egrad : gradient' (fun y => Γ (WithLp.toLp 2 y)) x.ofLp i = eGrad Γ x i := rfl
    rw [h_egrad, Real.norm_eq_abs]
    exact eGrad_le_fderiv_norm Γ x i hΓ
  calc ‖∑ i : Fin n, (iteratedFDeriv ℝ 2 (fun y => Γ (WithLp.toLp 2 y))
          x.ofLp ![Pi.single i (1 : ℝ), Pi.single i (1 : ℝ)] - x.ofLp i * gradient'
          (fun y => Γ (WithLp.toLp 2 y)) x.ofLp i)‖
      ≤ ∑ i : Fin n, ‖iteratedFDeriv ℝ 2 (fun y => Γ (WithLp.toLp 2 y))
          x.ofLp ![Pi.single i (1 : ℝ), Pi.single i (1 : ℝ)] - x.ofLp i * gradient'
          (fun y => Γ (WithLp.toLp 2 y)) x.ofLp i‖ := h1
    _ ≤ ∑ i : Fin n, (‖iteratedFDeriv ℝ 2 (fun y => Γ (WithLp.toLp 2 y))
          x.ofLp ![Pi.single i (1 : ℝ), Pi.single i (1 : ℝ)]‖ +
          ‖x.ofLp i * gradient' (fun y => Γ (WithLp.toLp 2 y)) x.ofLp i‖) := by
        apply Finset.sum_le_sum; intro i _
        exact norm_sub_le _ _
    _ ≤ ∑ i : Fin n, (‖iteratedFDeriv ℝ 2 Γ x‖ + ‖x.ofLp i‖ * ‖fderiv ℝ Γ x‖) := by
        apply Finset.sum_le_sum; intro i _
        apply add_le_add
        · -- Second-derivative term
          -- `toLp eᵢ` has L² norm 1
          let ei_lp : GaussianSpaceEuc n := WithLp.toLp 2 (Pi.single i (1 : ℝ))
          let w : Fin 2 → GaussianSpaceEuc n := ![ei_lp, ei_lp]
          have hei_norm : ‖ei_lp‖ = 1 := by
            simp only [ei_lp, EuclideanSpace.norm_eq]
            rw [Real.sqrt_eq_one]
            simp only [Pi.single_apply]
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hj; simp [hj]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          have h_prod_w : ∏ j : Fin 2, ‖w j‖ = 1 := by
            simp only [Fin.prod_univ_two, w, Matrix.cons_val_zero, Matrix.cons_val_one,
              hei_norm, one_mul]
          -- The second derivative of Γ ∘ toLp in the directions Pi.single i 1 equals that of Γ
          -- in the directions toLp (Pi.single i 1)
          have h_deriv_eq : (iteratedFDeriv ℝ 2 (fun y => Γ (WithLp.toLp 2 y)) x.ofLp)
              ![Pi.single i (1 : ℝ), Pi.single i (1 : ℝ)] = (iteratedFDeriv ℝ 2 Γ x) w := by
            let g : (Fin n → ℝ) ≃L[ℝ] GaussianSpaceEuc n :=
              (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
            have h_comp : (fun y => Γ (WithLp.toLp 2 y)) = Γ ∘ g := by
              ext y
              simp only [Function.comp_apply, g]
              rfl
            have h_gx : g (x.ofLp) = x := by
              simp only [g, PiLp.continuousLinearEquiv_symm_apply, WithLp.toLp_ofLp]
            rw [h_comp, ← iteratedFDerivWithin_univ, ← iteratedFDerivWithin_univ]
            have h_chain := g.iteratedFDerivWithin_comp_right Γ uniqueDiffOn_univ
              (Set.mem_univ (g (x.ofLp))) 2
            simp only [Set.preimage_univ] at h_chain
            rw [h_chain, h_gx]
            simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
            congr 1
            ext j : 1
            simp only [g, ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply,
              w, ei_lp]
            fin_cases j <;> rfl
          have h_multi_w := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 Γ x) w
          calc ‖(iteratedFDeriv ℝ 2 (fun y => Γ (WithLp.toLp 2 y)) x.ofLp)
                  ![Pi.single i (1 : ℝ), Pi.single i (1 : ℝ)]‖
              = ‖(iteratedFDeriv ℝ 2 Γ x) w‖ := by rw [h_deriv_eq]
            _ ≤ ‖iteratedFDeriv ℝ 2 Γ x‖ * ∏ j : Fin 2, ‖w j‖ := h_multi_w
            _ = ‖iteratedFDeriv ℝ 2 Γ x‖ := by rw [h_prod_w, mul_one]
        · -- First-derivative term
          calc ‖x.ofLp i * gradient' (fun y => Γ (WithLp.toLp 2 y)) x.ofLp i‖
              = ‖x.ofLp i‖ * ‖gradient' (fun y => Γ (WithLp.toLp 2 y)) x.ofLp i‖ := norm_mul _ _
            _ ≤ ‖x.ofLp i‖ * ‖fderiv ℝ Γ x‖ :=
                mul_le_mul_of_nonneg_left (h_grad_component_bound i) (norm_nonneg _)
    _ = n * ‖iteratedFDeriv ℝ 2 Γ x‖ + (∑ i : Fin n, ‖x.ofLp i‖) * ‖fderiv ℝ Γ x‖ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Finset.sum_mul]
    _ ≤ n * ‖fderiv ℝ (fderiv ℝ Γ) x‖ + n * ‖x‖ * ‖fderiv ℝ Γ x‖ := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left h_iter_fderiv h_n_pos
        · exact mul_le_mul_of_nonneg_right h_sum_coord (norm_nonneg _)



end Gaussian
