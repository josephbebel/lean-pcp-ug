import Gaussian.RobustBorell.Vt.GradientBound
import Gaussian.RobustBorell.FirstMoment.Sharp
import Gaussian.RobustBorell.Vt.MemLp
open Finset

/-!
# Uniform bound and measurability for the correlated gradient energy

In Section 6 of Mossel–Neeman, *Robust optimality of Gaussian noise stability*,
`energy_le_of_rmoment_le` converts an `r`-moment bound `E_ρ[(gradEnergy)^r] ≤ C * δ`
(with `0 < r < 1`) into a first-moment bound on `E_ρ[gradEnergy]`. For `r < 1` this conversion
needs a uniform upper bound `gradEnergy ≤ B`.

For `v = v_t t f`, with `f` smooth and `[0,1]`-valued, `P_t f` valued in `(0,1)` and the gradient
of `f` of polynomial growth, this file proves:

* the uniform bound `gradEnergy ≤ (2 k_t(t))²` (`gradEnergy_v_t_le_four_mul_k_t_sq`), and
* measurability of the bivariate integrand `xy ↦ ∑ i, (∂ᵢ v(x) - ∂ᵢ v(y))^2`
  (`measurable_gradEnergy_v_t_bivariate`).
-/

namespace Gaussian.RobustBorell

open Classical
open scoped BigOperators
open BigOperators Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

/-- The correlated gradient-difference energy `∑ᵢ (∂ᵢ v(x) - ∂ᵢ v(y))²` of Section 6. -/
noncomputable def gradEnergy (v : (Fin n → ℝ) → ℝ) (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (gradient' v x i - gradient' v y i) ^ 2

lemma gradEnergy_nonneg (v : (Fin n → ℝ) → ℝ) (x y : Fin n → ℝ) : 0 ≤ gradEnergy (n := n) v x y := by
  classical
  unfold gradEnergy
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- A uniform bound on `gradEnergy` from a coordinate-wise gradient bound `|∂ᵢ v| ≤ K`. -/
lemma gradEnergy_le_of_abs_gradient_le
    (v : (Fin n → ℝ) → ℝ) (K : ℝ)
    (hK0 : 0 ≤ K) (hK : ∀ x i, |gradient' v x i| ≤ K) :
    ∀ x y, gradEnergy (n := n) v x y ≤ (n : ℝ) * (2 * K) ^ 2 := by
  intro x y
  simpa [gradEnergy] using
    (sum_sq_gradient_sub_le_of_abs_gradient_le (n := n) (v := v) (K := K) hK0 hK x y)

/-- `∑ᵢ (aᵢ - bᵢ)² ≤ 2 (∑ᵢ aᵢ² + ∑ᵢ bᵢ²)`. -/
lemma sum_sq_sub_le_two_mul_add_sq
    (a b : Fin n → ℝ) :
    (∑ i : Fin n, (a i - b i) ^ 2) ≤
      2 * ((∑ i : Fin n, (a i) ^ 2) + ∑ i : Fin n, (b i) ^ 2) := by
  have hcoord :
      ∀ i : Fin n, (a i - b i) ^ 2 ≤ 2 * ((a i) ^ 2 + (b i) ^ 2) := by
    intro i
    nlinarith [sq_nonneg (a i + b i)]
  calc
    (∑ i : Fin n, (a i - b i) ^ 2) ≤
        ∑ i : Fin n, 2 * ((a i) ^ 2 + (b i) ^ 2) := by
          exact Finset.sum_le_sum (fun i _ => hcoord i)
    _ = 2 * ((∑ i : Fin n, (a i) ^ 2) + ∑ i : Fin n, (b i) ^ 2) := by
          simp_rw [mul_add]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- For `v = v_t t f`, `gradEnergy v x y ≤ (2 k_t(t))²` for all `x, y`, from the Euclidean
gradient bound `∑ᵢ (∂ᵢ v_t)² ≤ k_t(t)²` at both points. -/
lemma gradEnergy_v_t_le_four_mul_k_t_sq
    (t : ℝ) (ht : 0 < t)
    (f : (Fin n → ℝ) → ℝ)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_bound : ∀ x, f x ∈ Set.Icc 0 1)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' f y j‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo 0 1) :
    ∀ x y, gradEnergy (n := n) (v_t t f) x y ≤ (2 * k_t t) ^ 2 := by
  intro x y
  have hx :
      ∑ i : Fin n, (gradient' (v_t t f) x i) ^ 2 ≤ (k_t t) ^ 2 :=
    HalfspaceFirstMoment.sum_sq_gradient_v_t_le_k_t_sq (n := n) t ht f
      hf_smooth hf_bound hf_grad_growth hf_interior x
  have hy :
      ∑ i : Fin n, (gradient' (v_t t f) y i) ^ 2 ≤ (k_t t) ^ 2 :=
    HalfspaceFirstMoment.sum_sq_gradient_v_t_le_k_t_sq (n := n) t ht f
      hf_smooth hf_bound hf_grad_growth hf_interior y
  calc
    gradEnergy (n := n) (v_t t f) x y
        = ∑ i : Fin n, (gradient' (v_t t f) x i - gradient' (v_t t f) y i) ^ 2 := by
          rfl
    _ ≤ 2 * ((∑ i : Fin n, (gradient' (v_t t f) x i) ^ 2) +
          ∑ i : Fin n, (gradient' (v_t t f) y i) ^ 2) := by
          exact sum_sq_sub_le_two_mul_add_sq
            (a := fun i => gradient' (v_t t f) x i) (b := fun i => gradient' (v_t t f) y i)
    _ ≤ 2 * ((k_t t) ^ 2 + (k_t t) ^ 2) := by gcongr
    _ = (2 * k_t t) ^ 2 := by ring

/--
There is `B > 0` with `gradEnergy (v_t t f) x y ≤ B` for all `x, y`; one can take
`B = (2 * k_t(t))^2`, which does not depend on the dimension.
-/
lemma exists_gradEnergy_bound_v_t
    (t : ℝ) (ht : 0 < t)
    (f : (Fin n → ℝ) → ℝ)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_bound : ∀ x, f x ∈ Set.Icc 0 1)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ j y, ‖gradient' f y j‖ ≤ C * (1 + ‖y‖ ^ m))
    (hf_interior : ∀ x, ornsteinUhlenbeck' n t f x ∈ Set.Ioo 0 1) :
    ∃ B : ℝ, 0 < B ∧
      ∀ x y, gradEnergy (n := n) (v_t t f) x y ≤ B := by
  classical
  let B : ℝ := (2 * k_t t) ^ 2
  have hB_pos : 0 < B := by
    have hk : 0 < (2 * k_t t) ^ 2 := by
      have h2k : 0 < 2 * k_t t := by nlinarith [k_t_pos t ht]
      have : 0 < (2 * k_t t) ^ (2 : ℕ) := pow_pos h2k _
      simpa using this
    simpa [B] using hk
  refine ⟨B, hB_pos, ?_⟩
  intro x y
  exact (gradEnergy_v_t_le_four_mul_k_t_sq (n := n) (t := t) ht (f := f)
    hf_smooth hf_bound hf_grad_growth hf_interior x y).trans (by rfl)

/--
Measurability of the bivariate correlated gradient energy integrand
`xy ↦ gradEnergy (v_t t f) (fst xy) (snd xy)`, the measurability hypothesis of
`energy_le_of_rmoment_le`.
-/
lemma measurable_gradEnergy_v_t_bivariate
    (t : ℝ) (ht : 0 < t)
    (f : (Fin n → ℝ) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hf_interior : ∀ x, 0 < f x ∧ f x < 1)
    (hf_smooth : ContDiff ℝ 2 f)
    (hf_meas : Measurable f)
    (hf_grad_growth :
      ∃ C m : ℝ, 0 < C ∧ 0 ≤ m ∧ ∀ i y, ‖gradient' f y i‖ ≤ C * (1 + ‖y‖ ^ m)) :
    Measurable fun xy : Fin n → ℝ × ℝ =>
      gradEnergy (n := n) (v_t t f) (fun j => (xy j).1) (fun j => (xy j).2) := by
  classical
  have hX_meas : Measurable (fun xy : Fin n → ℝ × ℝ => fun i : Fin n => (xy i).1) :=
    measurable_fst_pi (n := n)
  have hY_meas : Measurable (fun xy : Fin n → ℝ × ℝ => fun i : Fin n => (xy i).2) :=
    measurable_snd_pi (n := n)
  have hMeas_grad_vt :
      ∀ i : Fin n, Measurable (fun x => gradient' (v_t t f) x i) := by
    intro i
    exact measurable_gradient_v_t (n := n) (f := f) (t := t)
      (hf := hf) (hf_interior := hf_interior) (ht := ht)
      (hf_smooth := hf_smooth) (hf_meas := hf_meas) (hf_grad_growth := hf_grad_growth) i
  have hgradX :
      ∀ i : Fin n,
        Measurable (fun xy : Fin n → ℝ × ℝ => gradient' (v_t t f) (fun j => (xy j).1) i) := fun i =>
    (hMeas_grad_vt i).comp hX_meas
  have hgradY :
      ∀ i : Fin n,
        Measurable (fun xy : Fin n → ℝ × ℝ => gradient' (v_t t f) (fun j => (xy j).2) i) := fun i =>
    (hMeas_grad_vt i).comp hY_meas
  -- Assemble measurability of the sum.
  have hTerm :
      ∀ i : Fin n,
        Measurable (fun xy : Fin n → ℝ × ℝ =>
          (gradient' (v_t t f) (fun j => (xy j).1) i -
              gradient' (v_t t f) (fun j => (xy j).2) i) ^ 2) := by
    intro i
    exact ((hgradX i).sub (hgradY i)).pow_const 2
  simpa [gradEnergy] using (Finset.measurable_sum (s := Finset.univ) (fun i _ => hTerm i))

end

end Gaussian.RobustBorell
