import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.UniformSpace.Uniformizable
import Gaussian.Borell.RtPath.CoeffAlgebra
import Gaussian.Hermite.Expansion.BorellPoincare
import Gaussian.Hermite.Expansion.LinearApproxCoeff

/-!
# The Hermite coefficient bound and the two-function Poincaré inequality

`hermite_coefficient_bound` compares the distance of `v` and `w` from their common linear
approximation with the correlated gradient difference `E_ρ[|∇v(X) - ∇w(Y)|²]`, via Hermite
expansions; `poincare_gradient_correlated` is the resulting Poincaré-type inequality of the
robust Borell argument. The file also contains the explicit Ornstein–Uhlenbeck formula for
general halfspaces and self-adjointness of the Ornstein–Uhlenbeck semigroup.
-/

open Finset

namespace Gaussian

open scoped BigOperators
open Real MeasureTheory Asymptotics

variable {n r : ℕ}

open Classical

set_option maxHeartbeats 800000

/-- **Hermite coefficient inequality** for the two-function Poincaré inequality of the robust
Borell argument.

Let `0 < ρ < 1`, let `v, w ∈ L²(γⁿ)` have coordinate gradients `∂ᵢv, ∂ᵢw ∈ L²(γⁿ)`, and set
`a = (𝔼[∇v] + 𝔼[∇w])/2`. Assume the two Hermite coefficient identities obtained from Gaussian
integration by parts: the degree-1 coefficients are the expected gradient
(`hv_deg1`, `hw_deg1`), and the coefficients of `∂ᵢu` are `√(αᵢ + 1)` times the coefficients of
`u` at `α + eᵢ` (`hv_gradCoeff`, `hw_gradCoeff`). Then
  `𝔼[(v - ⟨x, a⟩ - 𝔼v)²] + 𝔼[(w - ⟨x, a⟩ - 𝔼w)²] ≤ (1/(2(1-ρ))) · 𝔼_ρ[|∇v(X) - ∇w(Y)|²]`.

Both sides are expanded as series in the Hermite coefficients `b_α` of `v` and `c_α` of `w`.
Degree 0 contributes nothing, degree 1 contributes `(b_α - c_α)²/2` on the left, and for
`|α| ≥ 2` the coefficientwise inequality
  `b_α² + c_α² ≤ (b_α² + c_α² - 2ρ^{|α|-1} b_α c_α) · |α| / (2(1 - ρ))`
(`coeff_bound_pow_div`) is summed. -/
lemma hermite_coefficient_bound
    {n : ℕ} (v w : (Fin n → ℝ) → ℝ) (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (hv_L2 : MemLp v 2 (gaussianPi n))
    (hw_L2 : MemLp w 2 (gaussianPi n))
    (hgradv_L2 : ∀ i : Fin n, MemLp (fun x => gradient' v x i) 2 (gaussianPi n))
    (hgradw_L2 : ∀ i : Fin n, MemLp (fun x => gradient' w x i) 2 (gaussianPi n))
    -- Hermite coefficient identities from Gaussian integration by parts.
    (hv_deg1 : ∀ i : Fin n,
      expectedGradient (n := n) v i =
        hermiteCoeff (n := n) v (unitMultiIndex (n := n) i))
    (hw_deg1 : ∀ i : Fin n,
      expectedGradient (n := n) w i =
        hermiteCoeff (n := n) w (unitMultiIndex (n := n) i))
    (hv_gradCoeff : ∀ i : Fin n, ∀ α : Fin n → ℕ,
      hermiteCoeff (n := n) (fun x => gradient' v x i) α =
        Real.sqrt (α i + 1 : ℝ) *
          hermiteCoeff (n := n) v (addUnit (n := n) α i))
    (hw_gradCoeff : ∀ i : Fin n, ∀ α : Fin n → ℕ,
      hermiteCoeff (n := n) (fun x => gradient' w x i) α =
        Real.sqrt (α i + 1 : ℝ) *
          hermiteCoeff (n := n) w (addUnit (n := n) α i)) :
    let a := (1/2 : ℝ) • (expectedGradient v + expectedGradient w)
    let linear_approx (u : (Fin n → ℝ) → ℝ) := fun x => u x - (∑ i, x i * a i) - expectedValue u
    let lhs := expectedValue (fun x => (linear_approx v x)^2) +
               expectedValue (fun x => (linear_approx w x)^2)
    let rhs := gaussianExpectation ρ (fun x y => ∑ i, (gradient' v x i - gradient' w y i)^2)
    lhs ≤ (1 / (2 * (1 - ρ))) * rhs := by
  intro a linear_approx lhs rhs

  have h1_minus_ρ_pos : 0 < 1 - ρ := by linarith [hρ.2]
  have h1_minus_ρ_ne : 1 - ρ ≠ 0 := ne_of_gt h1_minus_ρ_pos

  classical
  set μg := gaussianPi n with hμg

  -- Identify the local `linear_approx` with `Hermite.linearApprox`.
  have hlin (u : (Fin n → ℝ) → ℝ) :
      linear_approx u = Hermite.linearApprox (n := n) u a := by
    funext x
    simp only [linear_approx, Hermite.linearApprox]

  -- Parseval for the two linear approximations.
  have hv_lin_L2 : MemLp (Hermite.linearApprox (n := n) v a) 2 μg := by
    have hcoord (i : Fin n) : MemLp (fun x : Fin n → ℝ => x i) 2 μg := by
      have hid : MemLp (fun x : ℝ => x) 2 (ProbabilityTheory.gaussianReal 0 1) :=
        ProbabilityTheory.memLp_id_gaussianReal 2
      change MemLp ((fun x : ℝ => x) ∘ Function.eval i) 2
        (Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
      exact hid.comp_measurePreserving
        (MeasureTheory.measurePreserving_eval
          (μ := fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) i)
    have hlin : MemLp (fun x : Fin n → ℝ => ∑ i : Fin n, x i * a i) 2 μg := by
      refine MeasureTheory.memLp_finsetSum (p := (2 : ENNReal)) (μ := μg) Finset.univ ?_
      intro i hi
      have hi' : MemLp (fun x : Fin n → ℝ => (a i) * x i) 2 μg :=
        (hcoord i).const_smul (a i)
      simpa [smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using hi'
    have hconst : MemLp (fun _ : Fin n → ℝ => expectedValue (n := n) v) 2 μg := by
      simpa using (MeasureTheory.memLp_const (p := (2 : ENNReal)) (μ := μg) (expectedValue (n := n) v))
    change MemLp
      ((v - (fun x : Fin n → ℝ => ∑ i : Fin n, x i * a i)) -
        fun _ : Fin n → ℝ => expectedValue (n := n) v) 2 μg
    exact (hv_L2.sub hlin).sub hconst

  have hw_lin_L2 : MemLp (Hermite.linearApprox (n := n) w a) 2 μg := by
    have hcoord (i : Fin n) : MemLp (fun x : Fin n → ℝ => x i) 2 μg := by
      have hid : MemLp (fun x : ℝ => x) 2 (ProbabilityTheory.gaussianReal 0 1) :=
        ProbabilityTheory.memLp_id_gaussianReal 2
      change MemLp ((fun x : ℝ => x) ∘ Function.eval i) 2
        (Measure.pi fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
      exact hid.comp_measurePreserving
        (MeasureTheory.measurePreserving_eval
          (μ := fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) i)
    have hlin : MemLp (fun x : Fin n → ℝ => ∑ i : Fin n, x i * a i) 2 μg := by
      refine MeasureTheory.memLp_finsetSum (p := (2 : ENNReal)) (μ := μg) Finset.univ ?_
      intro i hi
      have hi' : MemLp (fun x : Fin n → ℝ => (a i) * x i) 2 μg :=
        (hcoord i).const_smul (a i)
      simpa [smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using hi'
    have hconst : MemLp (fun _ : Fin n → ℝ => expectedValue (n := n) w) 2 μg := by
      simpa using (MeasureTheory.memLp_const (p := (2 : ENNReal)) (μ := μg) (expectedValue (n := n) w))
    change MemLp
      ((w - (fun x : Fin n → ℝ => ∑ i : Fin n, x i * a i)) -
        fun _ : Fin n → ℝ => expectedValue (n := n) w) 2 μg
    exact (hw_L2.sub hlin).sub hconst

  have hparse_v :
      expectedValue (n := n) (fun x => (linear_approx v x) ^ 2) =
        ∑' α : Fin n → ℕ,
          (hermiteCoeff (n := n) (Hermite.linearApprox (n := n) v a) α) ^ 2 := by
    have hP := Hermite.hermiteCoeff_parseval (n := n) (Hermite.linearApprox (n := n) v a) hv_lin_L2
    rw [hlin v]
    change
      (∫ x : Fin n → ℝ, (Hermite.linearApprox (n := n) v a x) ^ 2 ∂μg) =
        ∑' α : Fin n → ℕ,
          (hermiteCoeff (n := n) (Hermite.linearApprox (n := n) v a) α) ^ 2
    simpa [hμg] using hP.symm

  have hparse_w :
      expectedValue (n := n) (fun x => (linear_approx w x) ^ 2) =
        ∑' α : Fin n → ℕ,
          (hermiteCoeff (n := n) (Hermite.linearApprox (n := n) w a) α) ^ 2 := by
    have hP := Hermite.hermiteCoeff_parseval (n := n) (Hermite.linearApprox (n := n) w a) hw_lin_L2
    rw [hlin w]
    change
      (∫ x : Fin n → ℝ, (Hermite.linearApprox (n := n) w a x) ^ 2 ∂μg) =
        ∑' α : Fin n → ℕ,
          (hermiteCoeff (n := n) (Hermite.linearApprox (n := n) w a) α) ^ 2
    simpa [hμg] using hP.symm

  -- Coordinate gradients and Hermite coefficients of `v` and `w`.
  let gv : Fin n → (Fin n → ℝ) → ℝ := fun i x => gradient' v x i
  let gw : Fin n → (Fin n → ℝ) → ℝ := fun i x => gradient' w x i
  let vCoeff : (Fin n → ℕ) → ℝ := fun β => hermiteCoeff (n := n) v β
  let wCoeff : (Fin n → ℕ) → ℝ := fun β => hermiteCoeff (n := n) w β
  let F : (Fin n → ℕ) → ℝ := fun β =>
    (vCoeff β) ^ 2 +
      (wCoeff β) ^ 2 -
        2 * ρ ^ (multiDegree (n := n) β - 1) * (vCoeff β) * (wCoeff β)

  -- Summability of the weighted coefficient series `∑_β βᵢ c_β²`.
  have hsum_weighted_v_sq :
      ∀ i : Fin n, Summable (fun β : Fin n → ℕ => (β i : ℝ) * (vCoeff β) ^ 2) := by
    intro i
    classical
    have hsum_gv_sq :
        Summable (fun α : Fin n → ℕ => (hermiteCoeff (n := n) (gv i) α) ^ 2) := by
      have hs :=
        (hermiteL2_orthonormal (n := n)).inner_products_summable
          (x := (hgradv_L2 i).toLp (gv i))
      refine hs.congr ?_
      intro α
      have hα :=
        Hermite.hermiteCoeff_eq_inner_hermiteL2_toLp (n := n) (gv i) (hgradv_L2 i) α
      simp only [hα, Real.norm_eq_abs, sq_abs]
    have hsum_alpha :
        Summable (fun α : Fin n → ℕ =>
          (α i + 1 : ℝ) * (vCoeff (addUnit (n := n) α i)) ^ 2) := by
      refine hsum_gv_sq.congr ?_
      intro α
      have hnonneg : (0 : ℝ) ≤ (α i + 1 : ℝ) := by positivity
      have hsqrt_mul (X : ℝ) :
          Real.sqrt (α i + 1 : ℝ) * (Real.sqrt (α i + 1 : ℝ) * X) = (α i + 1 : ℝ) * X := by
        have hsqrt :
            (Real.sqrt (α i + 1 : ℝ) * Real.sqrt (α i + 1 : ℝ) : ℝ) = (α i + 1 : ℝ) := by
          simpa [pow_two] using (Real.sq_sqrt hnonneg)
        calc
          Real.sqrt (α i + 1 : ℝ) * (Real.sqrt (α i + 1 : ℝ) * X) =
              (Real.sqrt (α i + 1 : ℝ) * Real.sqrt (α i + 1 : ℝ)) * X := by
                simp only [mul_assoc]
          _ = (α i + 1 : ℝ) * X := by simp only [hsqrt]
      simp only [gv, vCoeff, hv_gradCoeff, pow_two]
      have hsq : Real.sqrt (α i + 1 : ℝ) * Real.sqrt (α i + 1 : ℝ) = (α i + 1 : ℝ) :=
        Real.mul_self_sqrt hnonneg
      calc
        Real.sqrt (α i + 1 : ℝ) * hermiteCoeff v (addUnit α i) *
            (Real.sqrt (α i + 1 : ℝ) * hermiteCoeff v (addUnit α i))
          = Real.sqrt (α i + 1 : ℝ) * Real.sqrt (α i + 1 : ℝ) *
              (hermiteCoeff v (addUnit α i) * hermiteCoeff v (addUnit α i)) := by ring
        _ = (α i + 1 : ℝ) * (hermiteCoeff v (addUnit α i) * hermiteCoeff v (addUnit α i)) := by
              rw [hsq]
    let p : (Fin n → ℕ) → Prop := fun β => 1 ≤ β i
    have hsum_sub :
        Summable (fun β : {β : Fin n → ℕ // p β} => (β.1 i : ℝ) * (vCoeff β.1) ^ 2) := by
      let f_sub : {β : Fin n → ℕ // p β} → ℝ := fun β => (β.1 i : ℝ) * (vCoeff β.1) ^ 2
      have hcomp :
          Summable (fun α : Fin n → ℕ => f_sub ((Hermite.addUnitEquiv (n := n) i) α)) := by
        simpa [f_sub, Hermite.addUnitEquiv, addUnit, p] using hsum_alpha
      exact ((Hermite.addUnitEquiv (n := n) i).summable_iff (f := f_sub)).1 hcomp
    let e : {β : Fin n → ℕ // p β} ⊕ {β : Fin n → ℕ // ¬ p β} ≃ (Fin n → ℕ) := Equiv.sumCompl p
    have hsum_comp : Summable (fun s => (fun β : Fin n → ℕ => (β i : ℝ) * (vCoeff β) ^ 2) (e s)) := by
      refine Summable.sum _ ?_ ?_
      · change Summable (fun β : {β : Fin n → ℕ // p β} =>
          (β.1 i : ℝ) * (vCoeff β.1) ^ 2)
        exact hsum_sub
      · have : Summable (fun _ : {β : Fin n → ℕ // ¬ p β} => (0 : ℝ)) := summable_zero
        refine this.congr ?_
        intro β
        have hb0 : β.1 i = 0 := by
          cases h : β.1 i with
          | zero => rfl
          | succ m =>
              exfalso
              exact β.2 (by simp only [ge_iff_le, h, le_add_iff_nonneg_left, zero_le, p])
        simp only [Function.comp_apply, Equiv.sumCompl_apply_inr, hb0, CharP.cast_eq_zero, zero_mul, p, e, vCoeff]
    exact (e.summable_iff (f := fun β : Fin n → ℕ => (β i : ℝ) * (vCoeff β) ^ 2)).1 hsum_comp

  have hsum_weighted_w_sq :
      ∀ i : Fin n, Summable (fun β : Fin n → ℕ => (β i : ℝ) * (wCoeff β) ^ 2) := by
    intro i
    classical
    have hsum_gw_sq :
        Summable (fun α : Fin n → ℕ => (hermiteCoeff (n := n) (gw i) α) ^ 2) := by
      have hs :=
        (hermiteL2_orthonormal (n := n)).inner_products_summable
          (x := (hgradw_L2 i).toLp (gw i))
      refine hs.congr ?_
      intro α
      have hα :=
        Hermite.hermiteCoeff_eq_inner_hermiteL2_toLp (n := n) (gw i) (hgradw_L2 i) α
      simp only [hα, Real.norm_eq_abs, sq_abs]

    have hsum_alpha :
        Summable (fun α : Fin n → ℕ =>
          (α i + 1 : ℝ) * (wCoeff (addUnit (n := n) α i)) ^ 2) := by
      refine hsum_gw_sq.congr ?_
      intro α
      have hnonneg : (0 : ℝ) ≤ (α i + 1 : ℝ) := by positivity
      have hsqrt_mul (X : ℝ) :
          Real.sqrt (α i + 1 : ℝ) * (Real.sqrt (α i + 1 : ℝ) * X) = (α i + 1 : ℝ) * X := by
        have hsqrt :
            (Real.sqrt (α i + 1 : ℝ) * Real.sqrt (α i + 1 : ℝ) : ℝ) = (α i + 1 : ℝ) := by
          simpa [pow_two] using (Real.sq_sqrt hnonneg)
        calc
          Real.sqrt (α i + 1 : ℝ) * (Real.sqrt (α i + 1 : ℝ) * X) =
              (Real.sqrt (α i + 1 : ℝ) * Real.sqrt (α i + 1 : ℝ)) * X := by
                simp only [mul_assoc]
          _ = (α i + 1 : ℝ) * X := by simp only [hsqrt]
      simp only [gw, wCoeff, hw_gradCoeff, pow_two]
      have hsq : Real.sqrt (α i + 1 : ℝ) * Real.sqrt (α i + 1 : ℝ) = (α i + 1 : ℝ) :=
        Real.mul_self_sqrt hnonneg
      calc
        Real.sqrt (α i + 1 : ℝ) * hermiteCoeff w (addUnit α i) *
            (Real.sqrt (α i + 1 : ℝ) * hermiteCoeff w (addUnit α i))
          = Real.sqrt (α i + 1 : ℝ) * Real.sqrt (α i + 1 : ℝ) *
              (hermiteCoeff w (addUnit α i) * hermiteCoeff w (addUnit α i)) := by ring
        _ = (α i + 1 : ℝ) * (hermiteCoeff w (addUnit α i) * hermiteCoeff w (addUnit α i)) := by
              rw [hsq]
    let p : (Fin n → ℕ) → Prop := fun β => 1 ≤ β i
    have hsum_sub :
        Summable (fun β : {β : Fin n → ℕ // p β} => (β.1 i : ℝ) * (wCoeff β.1) ^ 2) := by
      let f_sub : {β : Fin n → ℕ // p β} → ℝ := fun β => (β.1 i : ℝ) * (wCoeff β.1) ^ 2
      have hcomp :
          Summable (fun α : Fin n → ℕ => f_sub ((Hermite.addUnitEquiv (n := n) i) α)) := by
        simpa [f_sub, Hermite.addUnitEquiv, addUnit, p] using hsum_alpha
      exact ((Hermite.addUnitEquiv (n := n) i).summable_iff (f := f_sub)).1 hcomp
    let e : {β : Fin n → ℕ // p β} ⊕ {β : Fin n → ℕ // ¬ p β} ≃ (Fin n → ℕ) := Equiv.sumCompl p
    have hsum_comp : Summable (fun s => (fun β : Fin n → ℕ => (β i : ℝ) * (wCoeff β) ^ 2) (e s)) := by
      refine Summable.sum _ ?_ ?_
      · change Summable (fun β : {β : Fin n → ℕ // p β} =>
          (β.1 i : ℝ) * (wCoeff β.1) ^ 2)
        exact hsum_sub
      · have : Summable (fun _ : {β : Fin n → ℕ // ¬ p β} => (0 : ℝ)) := summable_zero
        refine this.congr ?_
        intro β
        have hb0 : β.1 i = 0 := by
          cases h : β.1 i with
          | zero => rfl
          | succ m =>
              exfalso
              exact β.2 (by simp only [ge_iff_le, h, le_add_iff_nonneg_left, zero_le, p])
        simp only [Function.comp_apply, Equiv.sumCompl_apply_inr, hb0, CharP.cast_eq_zero, zero_mul, p, e, wCoeff]
    exact (e.summable_iff (f := fun β : Fin n → ℕ => (β i : ℝ) * (wCoeff β) ^ 2)).1 hsum_comp

  have hsum_weighted_cross :
      ∀ i : Fin n,
        Summable (fun β : Fin n → ℕ =>
          (β i : ℝ) * (ρ ^ (multiDegree (n := n) β - 1)) * (vCoeff β) * (wCoeff β)) := by
    intro i
    have h_bound_summ :
        Summable (fun β : Fin n → ℕ =>
          (1 / 2 : ℝ) * ((β i : ℝ) * (vCoeff β) ^ 2 + (β i : ℝ) * (wCoeff β) ^ 2)) := by
      simpa [mul_add, add_mul] using
        ((hsum_weighted_v_sq i).add (hsum_weighted_w_sq i)).mul_left (1 / 2 : ℝ)
    refine h_bound_summ.of_norm_bounded ?_
    intro β
    have hρpow : |ρ ^ (multiDegree (n := n) β - 1)| ≤ 1 := by
      have hρ0 : 0 ≤ ρ := le_of_lt hρ.1
      have hρ1 : ρ ≤ 1 := le_of_lt hρ.2
      simpa [abs_of_nonneg (pow_nonneg hρ0 _)] using
        (pow_le_one₀ (n := multiDegree (n := n) β - 1) hρ0 hρ1)
    have hab :
        |vCoeff β| * |wCoeff β| ≤ (1 / 2 : ℝ) * ((vCoeff β) ^ 2 + (wCoeff β) ^ 2) := by
      have h := two_mul_le_add_sq (|vCoeff β|) (|wCoeff β|)
      have : |vCoeff β| * |wCoeff β| ≤ (1 / 2 : ℝ) * (|vCoeff β| ^ 2 + |wCoeff β| ^ 2) := by
        nlinarith
      simpa [sq_abs] using this
    have hβi : 0 ≤ (β i : ℝ) := by positivity
    have hnab : 0 ≤ |vCoeff β| * |wCoeff β| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    calc
      ‖(β i : ℝ) * (ρ ^ (multiDegree (n := n) β - 1)) * (vCoeff β) * (wCoeff β)‖
          = ‖(β i : ℝ)‖ * (|ρ ^ (multiDegree (n := n) β - 1)| * (|vCoeff β| * |wCoeff β|)) := by
              simp only [mul_comm, mul_left_comm, norm_mul, norm_eq_abs, _root_.norm_natCast, norm_pow, abs_pow, mul_assoc]
      _ ≤ ‖(β i : ℝ)‖ * (1 * (|vCoeff β| * |wCoeff β|)) := by
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              refine mul_le_mul_of_nonneg_right ?_ hnab
              exact hρpow
      _ ≤ ‖(β i : ℝ)‖ * ((1 / 2 : ℝ) * ((vCoeff β) ^ 2 + (wCoeff β) ^ 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              simpa [one_mul] using hab
      _ = (1 / 2 : ℝ) * ((β i : ℝ) * (vCoeff β) ^ 2 + (β i : ℝ) * (wCoeff β) ^ 2) := by
              have : ‖(β i : ℝ)‖ = (β i : ℝ) := by simp
              simp only [_root_.norm_natCast, one_div, mul_add, mul_left_comm]

  have hsum_weighted_F :
      ∀ i : Fin n, Summable (fun β : Fin n → ℕ => (β i : ℝ) * F β) := by
    intro i
    have h1 : Summable (fun β : Fin n → ℕ => (β i : ℝ) * (vCoeff β) ^ 2) := hsum_weighted_v_sq i
    have h2 : Summable (fun β : Fin n → ℕ => (β i : ℝ) * (wCoeff β) ^ 2) := hsum_weighted_w_sq i
    have h3 :
        Summable (fun β : Fin n → ℕ =>
          (β i : ℝ) * (2 * ρ ^ (multiDegree (n := n) β - 1) * (vCoeff β) * (wCoeff β))) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        (hsum_weighted_cross i).mul_left (2 : ℝ)
    simpa [F, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm,
      mul_add, add_mul] using (h1.add h2).sub h3

  have ha (i : Fin n) :
      a i =
        (1 / 2 : ℝ) *
          (hermiteCoeff (n := n) v (unitMultiIndex (n := n) i) +
            hermiteCoeff (n := n) w (unitMultiIndex (n := n) i)) := by
    simp only [a, smul_eq_mul, Pi.smul_apply, Pi.add_apply]
    rw [hv_deg1 i, hw_deg1 i]

  -- LHS as a coefficient series (degree-0 vanishes; degree-1 collapses to (1/2)(b-c)^2).
  have hlhs :
      lhs =
        ∑' α : Fin n → ℕ,
          (if α = 0 then 0
          else if h : ∃ i : Fin n, α = unitMultiIndex (n := n) i then
            let i := Classical.choose h
            (1 / 2 : ℝ) *
              (hermiteCoeff (n := n) v α - hermiteCoeff (n := n) w α) ^ 2
          else
            (hermiteCoeff (n := n) v α) ^ 2 +
              (hermiteCoeff (n := n) w α) ^ 2) := by
    classical
    have hv_coeff := fun α =>
      Hermite.hermiteCoeff_linearApprox (n := n) v hv_L2 a α
    have hw_coeff := fun α =>
      Hermite.hermiteCoeff_linearApprox (n := n) w hw_L2 a α
    -- Rewrite `lhs` using Parseval, then combine the two `tsum`s into one `tsum`.
    let fv : (Fin n -> Nat) -> Real :=
      fun idx =>
        (hermiteCoeff (n := n) (Hermite.linearApprox (n := n) v a) idx) ^ 2
    let fw : (Fin n -> Nat) -> Real :=
      fun idx =>
        (hermiteCoeff (n := n) (Hermite.linearApprox (n := n) w a) idx) ^ 2
    have hsum_v : Summable fv := by
      -- Summability of squared Hermite coefficients in `L²` (orthonormality of `hermiteL2`).
      have hs :=
        (hermiteL2_orthonormal (n := n)).inner_products_summable
          (x := hv_lin_L2.toLp (Hermite.linearApprox (n := n) v a))
      refine hs.congr ?_
      intro idx
      have hidx :=
        Hermite.hermiteCoeff_eq_inner_hermiteL2_toLp (n := n)
          (Hermite.linearApprox (n := n) v a) hv_lin_L2 idx
      simp only [fv, hidx, Real.norm_eq_abs, sq_abs]

    have hsum_w : Summable fw := by
      have hs :=
        (hermiteL2_orthonormal (n := n)).inner_products_summable
          (x := hw_lin_L2.toLp (Hermite.linearApprox (n := n) w a))
      refine hs.congr ?_
      intro idx
      have hidx :=
        Hermite.hermiteCoeff_eq_inner_hermiteL2_toLp (n := n)
          (Hermite.linearApprox (n := n) w a) hw_lin_L2 idx
      simp only [fw, hidx, Real.norm_eq_abs, sq_abs]

    have h_add :
        (tsum fv) + (tsum fw) = tsum (fun idx => fv idx + fw idx) := by
      have hf : HasSum fv (tsum fv) := hsum_v.hasSum
      have hg : HasSum fw (tsum fw) := hsum_w.hasSum
      have hfg : HasSum (fun idx => fv idx + fw idx) ((tsum fv) + (tsum fw)) := hf.add hg
      simpa using hfg.tsum_eq.symm
    -- Turn the LHS into a single `tsum`, then simplify coefficients case-by-case.
    have hlhs0 :
        lhs = tsum (fun idx => fv idx + fw idx) := by
      simp only [lhs, hparse_v, hparse_w, fv, fw, h_add]
    refine hlhs0.trans ?_
    refine (tsum_congr ?_)
    intro α
    by_cases hα0 : α = 0
    · simp only [hv_coeff, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, dite_pow, hα0, ↓reduceIte,
        hw_coeff, add_zero, fv, fw]
    · by_cases hα1 : ∃ i : Fin n, α = unitMultiIndex (n := n) i
      · let i := Classical.choose hα1
        have hi : α = unitMultiIndex (n := n) i := Classical.choose_spec hα1
        have ha' :
            a i =
              (1 / 2 : ℝ) *
                (hermiteCoeff (n := n) v α + hermiteCoeff (n := n) w α) := by
          simpa [hi] using ha i
        have hvα :
            hermiteCoeff (n := n) (Hermite.linearApprox (n := n) v a) α =
              hermiteCoeff (n := n) v α - a i := by
          have hv := hv_coeff α
          simp only [hα0, ↓reduceIte] at hv
          simp only [hα1, ↓reduceDIte] at hv
          simpa [i] using hv
        have hwα :
            hermiteCoeff (n := n) (Hermite.linearApprox (n := n) w a) α =
              hermiteCoeff (n := n) w α - a i := by
          have hw := hw_coeff α
          simp only [hα0, ↓reduceIte] at hw
          simp only [hα1, ↓reduceDIte] at hw
          simpa [i] using hw
        simp only [hvα, hwα, hα0, ↓reduceIte, hα1, ↓reduceDIte, one_div, fv, fw]
        rw [ha']
        ring_nf
      · simp only [hv_coeff, ite_pow, pow_two, mul_zero, dite_pow, hα0, ↓reduceIte, hα1, ↓reduceDIte, hw_coeff, fv, fw]

  -- RHS series, from the coefficient shift identities and correlated Parseval.
  have hrhs :
      rhs =
        ∑' β : Fin n → ℕ,
          (multiDegree (n := n) β : ℝ) *
            ((hermiteCoeff (n := n) v β) ^ 2 +
              (hermiteCoeff (n := n) w β) ^ 2 -
                2 * ρ ^ (multiDegree (n := n) β - 1) *
                  (hermiteCoeff (n := n) v β) *
                    (hermiteCoeff (n := n) w β)) := by
    classical
    -- Expand the square and use:
    -- * marginal lemmas `gaussianExpectation_fst/snd` for the squared terms,
    -- * correlated Parseval for the cross term,
    -- * the coefficient shift identities for `∂ᵢv` and `∂ᵢw`,
    -- * `tsum_addUnit_sq_all`/`tsum_addUnit_mul_all` reindexing and `∑ i, β i = multiDegree β`.

    let gv : Fin n → (Fin n → ℝ) → ℝ := fun i x => gradient' v x i
    let gw : Fin n → (Fin n → ℝ) → ℝ := fun i x => gradient' w x i

    have hrhs_sum :
        rhs =
          ∑ i : Fin n,
            gaussianExpectation (n := n) ρ (fun x y => (gv i x - gw i y) ^ 2) := by
      classical
      unfold rhs gaussianExpectation
      let μbiv : Measure (Fin n → ℝ × ℝ) := Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
      have hint :
          ∀ i : Fin n,
            Integrable
              (fun xy : Fin n → ℝ × ℝ =>
                (gv i (fun j => (xy j).1) - gw i (fun j => (xy j).2)) ^ 2) μbiv := by
        intro i
        have hX : MeasurePreserving (fun xy : Fin n → ℝ × ℝ => fun j : Fin n => (xy j).1) μbiv (gaussianPi n) := by
          change MeasurePreserving (Hermite.X (n := n)) (Hermite.μbiv (n := n) ρ)
            (gaussianPi n)
          exact Hermite.measurePreserving_X (n := n) ρ
        have hY : MeasurePreserving (fun xy : Fin n → ℝ × ℝ => fun j : Fin n => (xy j).2) μbiv (gaussianPi n) := by
          change MeasurePreserving (Hermite.Y (n := n)) (Hermite.μbiv (n := n) ρ)
            (gaussianPi n)
          exact Hermite.measurePreserving_Y (n := n) ρ hρ
        have hgv_L2 :
            MemLp (fun xy : Fin n → ℝ × ℝ => gv i (fun j => (xy j).1)) 2 μbiv :=
          (hgradv_L2 i).comp_measurePreserving hX
        have hgw_L2 :
            MemLp (fun xy : Fin n → ℝ × ℝ => gw i (fun j => (xy j).2)) 2 μbiv :=
          (hgradw_L2 i).comp_measurePreserving hY
        have hdiff_L2 :
            MemLp (fun xy : Fin n → ℝ × ℝ =>
              gv i (fun j => (xy j).1) - gw i (fun j => (xy j).2)) 2 μbiv :=
          hgv_L2.sub hgw_L2
        simpa [pow_two] using hdiff_L2.integrable_sq
      have :=
        (MeasureTheory.integral_finsetSum (μ := μbiv) (s := Finset.univ)
          (f := fun i : Fin n => fun xy : Fin n → ℝ × ℝ =>
            (gv i (fun j => (xy j).1) - gw i (fun j => (xy j).2)) ^ 2)
          (by
            intro i hi
            simpa using hint i))
      simpa [μbiv, gaussianExpectation] using this

    -- Now compute each coordinate contribution via Hermite coefficients.
    have hrhs_i (i : Fin n) :
        gaussianExpectation (n := n) ρ (fun x y => (gv i x - gw i y) ^ 2) =
          ∑' β : Fin n → ℕ,
            (β i : ℝ) *
              ((hermiteCoeff (n := n) v β) ^ 2 +
                (hermiteCoeff (n := n) w β) ^ 2 -
                  2 * ρ ^ (multiDegree (n := n) β - 1) *
                    (hermiteCoeff (n := n) v β) *
                      (hermiteCoeff (n := n) w β)) := by
      have hsq (x y : Fin n → ℝ) :
          (gv i x - gw i y) ^ 2 =
            (gv i x) ^ 2 + (gw i y) ^ 2 - 2 * (gv i x * gw i y) := by
        ring
      -- Split into three expectations.
      have hsplit :
          gaussianExpectation (n := n) ρ (fun x y => (gv i x - gw i y) ^ 2) =
            gaussianExpectation (n := n) ρ (fun x y => (gv i x) ^ 2) +
              gaussianExpectation (n := n) ρ (fun x y => (gw i y) ^ 2) -
                2 * gaussianExpectation (n := n) ρ (fun x y => (gv i x) * (gw i y)) := by
        classical
        unfold gaussianExpectation
        let μbiv : Measure (Fin n → ℝ × ℝ) := Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
        have hX : MeasurePreserving (fun xy : Fin n → ℝ × ℝ => fun j : Fin n => (xy j).1) μbiv (gaussianPi n) := by
          change MeasurePreserving (Hermite.X (n := n)) (Hermite.μbiv (n := n) ρ)
            (gaussianPi n)
          exact Hermite.measurePreserving_X (n := n) ρ
        have hY : MeasurePreserving (fun xy : Fin n → ℝ × ℝ => fun j : Fin n => (xy j).2) μbiv (gaussianPi n) := by
          change MeasurePreserving (Hermite.Y (n := n)) (Hermite.μbiv (n := n) ρ)
            (gaussianPi n)
          exact Hermite.measurePreserving_Y (n := n) ρ hρ
        have hgv_L2 :
            MemLp (fun xy : Fin n → ℝ × ℝ => gv i (fun j => (xy j).1)) 2 μbiv :=
          (hgradv_L2 i).comp_measurePreserving hX
        have hgw_L2 :
            MemLp (fun xy : Fin n → ℝ × ℝ => gw i (fun j => (xy j).2)) 2 μbiv :=
          (hgradw_L2 i).comp_measurePreserving hY
        have hgv_sq : Integrable (fun xy : Fin n → ℝ × ℝ => (gv i (fun j => (xy j).1)) ^ 2) μbiv := by
          simpa [pow_two] using hgv_L2.integrable_sq
        have hgw_sq : Integrable (fun xy : Fin n → ℝ × ℝ => (gw i (fun j => (xy j).2)) ^ 2) μbiv := by
          simpa [pow_two] using hgw_L2.integrable_sq
        have hmul : Integrable (fun xy : Fin n → ℝ × ℝ =>
            (gv i (fun j => (xy j).1)) * (gw i (fun j => (xy j).2))) μbiv := by
          -- Hölder with `p=q=2`.
          have : ENNReal.HolderTriple (2 : ENNReal) (2 : ENNReal) (1 : ENNReal) := by
            infer_instance
          change Integrable
            ((fun xy : Fin n → ℝ × ℝ => gv i (fun j => (xy j).1)) *
              fun xy : Fin n → ℝ × ℝ => gw i (fun j => (xy j).2)) μbiv
          exact MeasureTheory.MemLp.integrable_mul (μ := μbiv) hgv_L2 hgw_L2
        have hadd : Integrable
            (fun xy : Fin n → ℝ × ℝ =>
              (gv i (fun j => (xy j).1)) ^ 2 + (gw i (fun j => (xy j).2)) ^ 2) μbiv :=
          hgv_sq.add hgw_sq
        have hmul2 : Integrable
            (fun xy : Fin n → ℝ × ℝ =>
              2 * ((gv i (fun j => (xy j).1)) * (gw i (fun j => (xy j).2)))) μbiv :=
          (hmul.const_mul 2)
        have hsub : Integrable
            (fun xy : Fin n → ℝ × ℝ =>
              (gv i (fun j => (xy j).1)) ^ 2 + (gw i (fun j => (xy j).2)) ^ 2 -
                2 * ((gv i (fun j => (xy j).1)) * (gw i (fun j => (xy j).2)))) μbiv := by
          exact hadd.sub hmul2
        have hcongr :
            (fun xy : Fin n → ℝ × ℝ =>
              (gv i (fun j => (xy j).1) - gw i (fun j => (xy j).2)) ^ 2) =
              fun xy =>
                (gv i (fun j => (xy j).1)) ^ 2 + (gw i (fun j => (xy j).2)) ^ 2 -
                  2 * ((gv i (fun j => (xy j).1)) * (gw i (fun j => (xy j).2))) := by
          funext xy
          simp only [hsq]
        simp only [hcongr, MeasureTheory.integral_sub hadd hmul2, MeasureTheory.integral_add hgv_sq hgw_sq,
          sub_right_inj, μbiv]
        simpa [μbiv] using
          (MeasureTheory.integral_const_mul (μ := μbiv) (2 : ℝ)
            (fun xy : Fin n → ℝ × ℝ =>
              (gv i (fun j => (xy j).1)) * (gw i (fun j => (xy j).2))))
      rw [hsplit]

      -- First term: marginal on X + Parseval for `gv i`.
      have hvX :
          gaussianExpectation (n := n) ρ (fun x _y => (gv i x) ^ 2) =
            gaussianMean n (fun x => (gv i x) ^ 2) := by
        have hmeas : AEStronglyMeasurable (fun x : Fin n → ℝ => (gv i x) ^ 2) (gaussianPi n) := by
          have h0 : AEStronglyMeasurable (gv i) (gaussianPi n) :=
            (hgradv_L2 i).aestronglyMeasurable
          have hmul : AEStronglyMeasurable (gv i * gv i) (gaussianPi n) := h0.mul h0
          rw [show (fun x : Fin n → ℝ => gv i x ^ 2) = gv i * gv i from funext fun x => pow_two _]
          exact hmul
        simpa using (Hermite.gaussianExpectation_fst (n := n) ρ (fun x => (gv i x) ^ 2) hmeas)
      have hv_parse :
          gaussianMean n (fun x => (gv i x) ^ 2) =
            ∑' α : Fin n → ℕ, (hermiteCoeff (n := n) (gv i) α) ^ 2 := by
        have := Hermite.hermiteCoeff_parseval (n := n) (gv i) (hgradv_L2 i)
        change (∫ x : Fin n → ℝ, gv i x ^ 2 ∂gaussianPi n) =
          ∑' α : Fin n → ℕ, (hermiteCoeff (n := n) (gv i) α) ^ 2
        exact this.symm

      -- Second term: marginal on Y + Parseval for `gw i`.
      have hwY :
          gaussianExpectation (n := n) ρ (fun _x y => (gw i y) ^ 2) =
            gaussianMean n (fun x => (gw i x) ^ 2) := by
        have hmeas : AEStronglyMeasurable (fun x : Fin n → ℝ => (gw i x) ^ 2) (gaussianPi n) := by
          have h0 : AEStronglyMeasurable (gw i) (gaussianPi n) :=
            (hgradw_L2 i).aestronglyMeasurable
          have hmul : AEStronglyMeasurable (gw i * gw i) (gaussianPi n) := h0.mul h0
          rw [show (fun x : Fin n → ℝ => gw i x ^ 2) = gw i * gw i from funext fun x => pow_two _]
          exact hmul
        simpa using (Hermite.gaussianExpectation_snd (n := n) ρ hρ (fun x => (gw i x) ^ 2) hmeas)
      have hw_parse :
          gaussianMean n (fun x => (gw i x) ^ 2) =
            ∑' α : Fin n → ℕ, (hermiteCoeff (n := n) (gw i) α) ^ 2 := by
        have := Hermite.hermiteCoeff_parseval (n := n) (gw i) (hgradw_L2 i)
        change (∫ x : Fin n → ℝ, gw i x ^ 2 ∂gaussianPi n) =
          ∑' α : Fin n → ℕ, (hermiteCoeff (n := n) (gw i) α) ^ 2
        exact this.symm

      -- Cross term: correlated Parseval for `(gv i, gw i)`.
      have hcorr :
          gaussianExpectation (n := n) ρ (fun x y => (gv i x) * (gw i y)) =
            ∑' α : Fin n → ℕ,
              (ρ ^ (multiDegree (n := n) α)) *
                (hermiteCoeff (n := n) (gv i) α) *
                  (hermiteCoeff (n := n) (gw i) α) := by
        simpa [gv, gw] using
          (Hermite.correlatedParseval (n := n) ρ hρ (gv i) (gw i) (hgradv_L2 i) (hgradw_L2 i))

      -- Coefficients of `∂ᵢv` and `∂ᵢw` via the shift identities.
      have hv_shift (α : Fin n → ℕ) :
          hermiteCoeff (n := n) (gv i) α =
            Real.sqrt (α i + 1 : ℝ) * hermiteCoeff (n := n) v (addUnit (n := n) α i) := by
        simpa [gv] using hv_gradCoeff i α
      have hw_shift (α : Fin n → ℕ) :
          hermiteCoeff (n := n) (gw i) α =
            Real.sqrt (α i + 1 : ℝ) * hermiteCoeff (n := n) w (addUnit (n := n) α i) := by
        simpa [gw] using hw_gradCoeff i α

      -- Convert each `tsum` over α into a `tsum` over β with coefficient `β i`.
      have hv_sq :
          (∑' α : Fin n → ℕ, (hermiteCoeff (n := n) (gv i) α) ^ 2) =
            ∑' β : Fin n → ℕ, (β i : ℝ) * (hermiteCoeff (n := n) v β) ^ 2 := by
        -- Substitute the shift formula, simplify `sqrt` squares, and reindex using `tsum_addUnit_sq_all`.
        have :
            (∑' α : Fin n → ℕ,
                (Real.sqrt (α i + 1 : ℝ) *
                    hermiteCoeff (n := n) v (addUnit (n := n) α i)) ^ 2) =
              ∑' β : Fin n → ℕ, (β i : ℝ) * (hermiteCoeff (n := n) v β) ^ 2 := by
          have hsq :
              (∑' α : Fin n → ℕ,
                  (Real.sqrt (α i + 1 : ℝ) *
                      hermiteCoeff (n := n) v (addUnit (n := n) α i)) ^ 2) =
                ∑' α : Fin n → ℕ,
                  (α i + 1 : ℝ) *
                    (hermiteCoeff (n := n) v (addUnit (n := n) α i)) ^ 2 := by
            refine tsum_congr ?_
            intro α
            have hnonneg : (0 : ℝ) ≤ (α i + 1 : ℝ) := by positivity
            -- `(√t * c)^2 = t * c^2` for `t ≥ 0`.
            simp only [mul_pow, Real.sq_sqrt hnonneg]
          -- Now reindex `α ↦ α + eᵢ`.
          simpa [hsq] using
            (Hermite.tsum_addUnit_sq_all (n := n) i
              (fun β => hermiteCoeff (n := n) v β))
        simpa [hv_shift] using this

      have hw_sq :
          (∑' α : Fin n → ℕ, (hermiteCoeff (n := n) (gw i) α) ^ 2) =
            ∑' β : Fin n → ℕ, (β i : ℝ) * (hermiteCoeff (n := n) w β) ^ 2 := by
        have :
            (∑' α : Fin n → ℕ,
                (Real.sqrt (α i + 1 : ℝ) *
                    hermiteCoeff (n := n) w (addUnit (n := n) α i)) ^ 2) =
              ∑' β : Fin n → ℕ, (β i : ℝ) * (hermiteCoeff (n := n) w β) ^ 2 := by
          have hsq :
              (∑' α : Fin n → ℕ,
                  (Real.sqrt (α i + 1 : ℝ) *
                      hermiteCoeff (n := n) w (addUnit (n := n) α i)) ^ 2) =
                ∑' α : Fin n → ℕ,
                  (α i + 1 : ℝ) *
                    (hermiteCoeff (n := n) w (addUnit (n := n) α i)) ^ 2 := by
            refine tsum_congr ?_
            intro α
            have hnonneg : (0 : ℝ) ≤ (α i + 1 : ℝ) := by positivity
            simp only [mul_pow, Real.sq_sqrt hnonneg]
          simpa [hsq] using
            (Hermite.tsum_addUnit_sq_all (n := n) i
              (fun β => hermiteCoeff (n := n) w β))
        simpa [hw_shift] using this

      -- Cross term.
      have hcross :
          (∑' α : Fin n → ℕ,
              (ρ ^ (multiDegree (n := n) α)) *
                (hermiteCoeff (n := n) (gv i) α) *
                  (hermiteCoeff (n := n) (gw i) α)) =
            ∑' β : Fin n → ℕ,
              (β i : ℝ) * ρ ^ (multiDegree (n := n) β - 1) *
                (hermiteCoeff (n := n) v β) *
                  (hermiteCoeff (n := n) w β) := by
        -- Substitute shift formulas, use `multiDegree_addUnit`, and reindex using `tsum_addUnit_mul_all`.
        have hpow (α : Fin n → ℕ) :
            ρ ^ (multiDegree (n := n) α) =
              ρ ^ (multiDegree (n := n) (addUnit (n := n) α i) - 1) := by
          have hdeg := multiDegree_addUnit (n := n) α i
          have hdeg' :
              multiDegree (n := n) (addUnit (n := n) α i) - 1 =
                multiDegree (n := n) α := by
            simp only [hdeg, add_tsub_cancel_right]
          simp only [hdeg']
        have hsq :
            (∑' α : Fin n → ℕ,
                (ρ ^ (multiDegree (n := n) α)) *
                  (Real.sqrt (α i + 1 : ℝ) *
                      hermiteCoeff (n := n) v (addUnit (n := n) α i)) *
                    (Real.sqrt (α i + 1 : ℝ) *
                      hermiteCoeff (n := n) w (addUnit (n := n) α i))) =
              ∑' α : Fin n → ℕ,
                (α i + 1 : ℝ) *
                  ((ρ ^ (multiDegree (n := n) (addUnit (n := n) α i) - 1)) *
                    (hermiteCoeff (n := n) v (addUnit (n := n) α i)) *
                      (hermiteCoeff (n := n) w (addUnit (n := n) α i))) := by
          refine tsum_congr ?_
          intro α
          have hnonneg : (0 : ℝ) ≤ (α i + 1 : ℝ) := by positivity
          rw [hpow]
          have hsqrt :
              Real.sqrt (↑(α i) + 1) * Real.sqrt (↑(α i) + 1) = (↑(α i) + 1) := by
            simpa using Real.mul_self_sqrt hnonneg
          calc
            ρ ^ (multiDegree (n := n) (addUnit (n := n) α i) - 1) *
                (Real.sqrt (↑(α i) + 1) * hermiteCoeff (n := n) v (addUnit (n := n) α i)) *
                  (Real.sqrt (↑(α i) + 1) * hermiteCoeff (n := n) w (addUnit (n := n) α i))
                =
                ρ ^ (multiDegree (n := n) (addUnit (n := n) α i) - 1) *
                  (Real.sqrt (↑(α i) + 1) * Real.sqrt (↑(α i) + 1)) *
                    (hermiteCoeff (n := n) v (addUnit (n := n) α i) *
                      hermiteCoeff (n := n) w (addUnit (n := n) α i)) := by
                  ring
            _ =
                ρ ^ (multiDegree (n := n) (addUnit (n := n) α i) - 1) *
                  (↑(α i) + 1) *
                    (hermiteCoeff (n := n) v (addUnit (n := n) α i) *
                      hermiteCoeff (n := n) w (addUnit (n := n) α i)) := by
                  simp only [hsqrt]
            _ =
                (↑(α i) + 1) *
                  (ρ ^ (multiDegree (n := n) (addUnit (n := n) α i) - 1) *
                    hermiteCoeff (n := n) v (addUnit (n := n) α i) *
                      hermiteCoeff (n := n) w (addUnit (n := n) α i)) := by
                  ring
        -- Now reindex along `α ↦ α + eᵢ`.
        have hreindex :
            (∑' α : Fin n → ℕ,
                (α i + 1 : ℝ) *
                  ((ρ ^ (multiDegree (n := n) (addUnit (n := n) α i) - 1)) *
                    (hermiteCoeff (n := n) v (addUnit (n := n) α i)) *
                      (hermiteCoeff (n := n) w (addUnit (n := n) α i)))) =
              ∑' β : Fin n → ℕ,
                (β i : ℝ) *
                  ((ρ ^ (multiDegree (n := n) β - 1)) *
                    (hermiteCoeff (n := n) v β) *
                      (hermiteCoeff (n := n) w β)) := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using
            (Hermite.tsum_addUnit_mul_all (n := n) i
              (fun β : Fin n → ℕ =>
                (ρ ^ (multiDegree (n := n) β - 1)) *
                  (hermiteCoeff (n := n) v β) *
                    (hermiteCoeff (n := n) w β)))
        simpa [hv_shift, hw_shift, mul_assoc, mul_left_comm, mul_comm] using (hsq.trans hreindex)

      -- Assemble the three coefficient series into one.
      have hvX' :
          gaussianExpectation (n := n) ρ (fun x y => (gv i x) ^ 2) =
            gaussianMean n (fun x => (gv i x) ^ 2) := by
        simpa using hvX
      have hwY' :
          gaussianExpectation (n := n) ρ (fun x y => (gw i y) ^ 2) =
            gaussianMean n (fun x => (gw i x) ^ 2) := by
        simpa using hwY

      let cV : (Fin n → ℕ) → ℝ := fun α => hermiteCoeff (n := n) (gv i) α
      let cW : (Fin n → ℕ) → ℝ := fun α => hermiteCoeff (n := n) (gw i) α
      let F : (Fin n → ℕ) → ℝ := fun β =>
        (hermiteCoeff (n := n) v β) ^ 2 +
          (hermiteCoeff (n := n) w β) ^ 2 -
            2 * ρ ^ (multiDegree (n := n) β - 1) *
              (hermiteCoeff (n := n) v β) *
                (hermiteCoeff (n := n) w β)

      -- Summability of the squared coefficient series for `gv i` and `gw i`.
      have hsum_cV_sq : Summable (fun α : Fin n → ℕ => (cV α) ^ 2) := by
        have hs :=
          (hermiteL2_orthonormal (n := n)).inner_products_summable
            (x := (hgradv_L2 i).toLp (gv i))
        refine hs.congr ?_
        intro α
        have hα :=
          Hermite.hermiteCoeff_eq_inner_hermiteL2_toLp (n := n) (gv i) (hgradv_L2 i) α
        simp only [norm_eq_abs, sq_abs, hα, cV]

      have hsum_cW_sq : Summable (fun α : Fin n → ℕ => (cW α) ^ 2) := by
        have hs :=
          (hermiteL2_orthonormal (n := n)).inner_products_summable
            (x := (hgradw_L2 i).toLp (gw i))
        refine hs.congr ?_
        intro α
        have hα :=
          Hermite.hermiteCoeff_eq_inner_hermiteL2_toLp (n := n) (gw i) (hgradw_L2 i) α
        simp only [norm_eq_abs, sq_abs, hα, cW]

      -- Summability of the cross series: `|ρ^|α| cV α cW α| ≤ (cV α² + cW α²)/2`.
      have hsum_cross :
          Summable (fun α : Fin n → ℕ => (ρ ^ (multiDegree (n := n) α)) * cV α * cW α) := by
        have h_bound_summ :
            Summable (fun α : Fin n → ℕ => (1 / 2 : ℝ) * ((cV α) ^ 2 + (cW α) ^ 2)) := by
          simpa [mul_add, add_mul] using (hsum_cV_sq.add hsum_cW_sq).mul_left (1 / 2 : ℝ)
        refine h_bound_summ.of_norm_bounded ?_
        intro α
        have hρpow : |ρ ^ (multiDegree (n := n) α)| ≤ 1 := by
          have hρ0 : 0 ≤ ρ := le_of_lt hρ.1
          have hρ1 : ρ ≤ 1 := le_of_lt hρ.2
          simpa [abs_of_nonneg (pow_nonneg hρ0 _)] using
            (pow_le_one₀ (n := multiDegree (n := n) α) hρ0 hρ1)
        have hab :
            |cV α| * |cW α| ≤ (1 / 2 : ℝ) * ((cV α) ^ 2 + (cW α) ^ 2) := by
          have h := two_mul_le_add_sq (|cV α|) (|cW α|)
          have : (|cV α|) * (|cW α|) ≤ (1 / 2 : ℝ) * (|cV α| ^ 2 + |cW α| ^ 2) := by
            nlinarith
          simpa [sq_abs] using this
        have hnab : 0 ≤ |cV α| * |cW α| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
        calc
          ‖(ρ ^ (multiDegree (n := n) α)) * cV α * cW α‖
              = ‖ρ ^ (multiDegree (n := n) α)‖ * (|cV α| * |cW α|) := by
                  simp only [mul_assoc, norm_mul, norm_pow, Real.norm_eq_abs]
          _ ≤ 1 * (|cV α| * |cW α|) := by
                  refine mul_le_mul_of_nonneg_right ?_ hnab
                  simpa [Real.norm_eq_abs] using hρpow
          _ ≤ (1 / 2 : ℝ) * ((cV α) ^ 2 + (cW α) ^ 2) := by
                  simpa using hab

      -- Put the three series under a single `tsum`.
      have htsum_split :
          (∑' α : Fin n → ℕ, (cV α) ^ 2) + (∑' α : Fin n → ℕ, (cW α) ^ 2) -
              2 * (∑' α : Fin n → ℕ, (ρ ^ (multiDegree (n := n) α)) * cV α * cW α) =
            ∑' α : Fin n → ℕ,
              ((cV α) ^ 2 + (cW α) ^ 2 -
                2 * ((ρ ^ (multiDegree (n := n) α)) * cV α * cW α)) := by
        have hA : HasSum (fun α : Fin n → ℕ => (cV α) ^ 2) (∑' α : Fin n → ℕ, (cV α) ^ 2) :=
          hsum_cV_sq.hasSum
        have hB : HasSum (fun α : Fin n → ℕ => (cW α) ^ 2) (∑' α : Fin n → ℕ, (cW α) ^ 2) :=
          hsum_cW_sq.hasSum
        have hC :
            HasSum (fun α : Fin n → ℕ => (ρ ^ (multiDegree (n := n) α)) * cV α * cW α)
              (∑' α : Fin n → ℕ, (ρ ^ (multiDegree (n := n) α)) * cV α * cW α) :=
          hsum_cross.hasSum
        have hD :
            HasSum
              (fun α : Fin n → ℕ =>
                (cV α) ^ 2 + (cW α) ^ 2 - 2 * ((ρ ^ (multiDegree (n := n) α)) * cV α * cW α))
              ((∑' α : Fin n → ℕ, (cV α) ^ 2) + (∑' α : Fin n → ℕ, (cW α) ^ 2) -
                  2 * (∑' α : Fin n → ℕ, (ρ ^ (multiDegree (n := n) α)) * cV α * cW α)) := by
          simpa only [mul_assoc, mul_left_comm, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using
            (hA.add hB).sub (hC.mul_left 2)
        simpa only [mul_assoc, sub_eq_add_neg, add_comm, add_left_comm, mul_left_comm,
          add_assoc] using hD.tsum_eq.symm

      -- `ρ^|α| = ρ^(|α + eᵢ| - 1)`.
      have hpow (α : Fin n → ℕ) :
          ρ ^ (multiDegree (n := n) α) =
            ρ ^ (multiDegree (n := n) (addUnit (n := n) α i) - 1) := by
        have hdeg := multiDegree_addUnit (n := n) α i
        have hdeg' :
            multiDegree (n := n) (addUnit (n := n) α i) - 1 =
              multiDegree (n := n) α := by
          simp only [hdeg, add_tsub_cancel_right]
        simp only [hdeg']

      rw [hvX', hwY', hv_parse, hw_parse, hcorr]
      simp only [cV, cW] at htsum_split
      have htsum0 :
          (∑' α : Fin n → ℕ, hermiteCoeff (n := n) (gv i) α ^ 2) +
              (∑' α : Fin n → ℕ, hermiteCoeff (n := n) (gw i) α ^ 2) -
                2 * (∑' α : Fin n → ℕ,
                  (ρ ^ (multiDegree (n := n) α)) *
                    (hermiteCoeff (n := n) (gv i) α) *
                      (hermiteCoeff (n := n) (gw i) α)) =
            ∑' α : Fin n → ℕ,
              (hermiteCoeff (n := n) (gv i) α ^ 2 +
                hermiteCoeff (n := n) (gw i) α ^ 2 -
                  2 *
                    ((ρ ^ (multiDegree (n := n) α)) *
                      hermiteCoeff (n := n) (gv i) α *
                        hermiteCoeff (n := n) (gw i) α)) := by
          simpa [cV, cW] using htsum_split
      rw [htsum0]
      have hsummand :
          (fun α : Fin n → ℕ =>
              (hermiteCoeff (n := n) (gv i) α) ^ 2 +
                (hermiteCoeff (n := n) (gw i) α) ^ 2 -
                  2 *
                    ((ρ ^ (multiDegree (n := n) α)) *
                      (hermiteCoeff (n := n) (gv i) α) *
                        (hermiteCoeff (n := n) (gw i) α))) =
            fun α : Fin n → ℕ =>
              (α i + 1 : ℝ) * F (addUnit (n := n) α i) := by
        funext α
        have hnonneg : (0 : ℝ) ≤ (α i + 1 : ℝ) := by positivity
        have hsqrt_mul (X : ℝ) :
            Real.sqrt (α i + 1 : ℝ) * (Real.sqrt (α i + 1 : ℝ) * X) = (α i + 1 : ℝ) * X := by
          have hsqrt :
              (Real.sqrt (α i + 1 : ℝ) * Real.sqrt (α i + 1 : ℝ) : ℝ) = (α i + 1 : ℝ) := by
            simpa [pow_two] using (Real.sq_sqrt hnonneg)
          calc
            Real.sqrt (α i + 1 : ℝ) * (Real.sqrt (α i + 1 : ℝ) * X) =
                (Real.sqrt (α i + 1 : ℝ) * Real.sqrt (α i + 1 : ℝ)) * X := by
                  simp only [mul_assoc]
            _ = (α i + 1 : ℝ) * X := by simp only [hsqrt]
        -- Expand the squares and cross term using the shift identities, then cancel the `sqrt` factors.
        simp only [hv_shift, hw_shift, pow_two, hpow, F]
        have hnonneg' : (0 : ℝ) ≤ 1 + (α i : ℝ) := by linarith
        have hsq : Real.sqrt (1 + (α i : ℝ)) ^ 2 = 1 + (α i : ℝ) := Real.sq_sqrt hnonneg'
        ring_nf
        rw [hsq]
        ring
      have hreindexF :
          (∑' α : Fin n → ℕ, (α i + 1 : ℝ) * F (addUnit (n := n) α i)) =
            ∑' β : Fin n → ℕ, (β i : ℝ) * F β := by
        simpa using (Hermite.tsum_addUnit_mul_all (n := n) i F)
      have htsum_summand :
          (∑' α : Fin n → ℕ,
              (hermiteCoeff (n := n) (gv i) α ^ 2 +
                hermiteCoeff (n := n) (gw i) α ^ 2 -
                  2 *
                    ((ρ ^ (multiDegree (n := n) α)) *
                      hermiteCoeff (n := n) (gv i) α *
                        hermiteCoeff (n := n) (gw i) α))) =
            ∑' α : Fin n → ℕ, (α i + 1 : ℝ) * F (addUnit (n := n) α i) := by
        simpa using congrArg tsum hsummand
      simpa [htsum_summand] using hreindexF

    -- Sum over `i` and use `∑ i, (β i : ℝ) = multiDegree β`.
    rw [hrhs_sum]

    have hswap :
        (∑ i : Fin n, ∑' β : Fin n → ℕ, (β i : ℝ) * F β) =
          ∑' β : Fin n → ℕ, ∑ i : Fin n, (β i : ℝ) * F β := by
      classical
      have hswap0 :
          (∑' β : Fin n → ℕ,
                ∑ i ∈ (Finset.univ : Finset (Fin n)), (β i : ℝ) * F β) =
              ∑ i ∈ (Finset.univ : Finset (Fin n)),
                ∑' β : Fin n → ℕ, (β i : ℝ) * F β :=
        Summable.tsum_finsetSum (f := fun i β => (β i : ℝ) * F β) (s := Finset.univ)
          (by
            intro i hi
            simpa using hsum_weighted_F i)
      simpa using hswap0.symm

    calc
      ∑ i : Fin n, gaussianExpectation (n := n) ρ (fun x y => (gv i x - gw i y) ^ 2)
          = ∑ i : Fin n, ∑' β : Fin n → ℕ, (β i : ℝ) * F β := by
            simp only [hrhs_i, F, vCoeff, wCoeff, mul_left_comm, mul_comm]
      _ = ∑' β : Fin n → ℕ, ∑ i : Fin n, (β i : ℝ) * F β := hswap
      _ = ∑' β : Fin n → ℕ, (∑ i : Fin n, (β i : ℝ)) * F β := by
          refine tsum_congr ?_
          intro β
          simpa using
            (Finset.sum_mul (s := (Finset.univ : Finset (Fin n)))
              (f := fun i : Fin n => (β i : ℝ)) (a := F β)).symm
      _ = ∑' β : Fin n → ℕ, (multiDegree (n := n) β : ℝ) * F β := by
          refine tsum_congr ?_
          intro β
          simp only [multiDegree, Nat.cast_sum]

  -- Apply the coefficientwise inequality and sum.
  -- Degree 0 is trivial; degree 1 uses `1 ≤ (1-ρ)⁻¹`; degree ≥ 2 uses `coeff_bound_pow_div`.
  have hterm :
      ∀ β : Fin n → ℕ,
        (if β = 0 then 0
        else if h : ∃ i : Fin n, β = unitMultiIndex (n := n) i then
          let i := Classical.choose h
          (1 / 2 : ℝ) * (hermiteCoeff (n := n) v β - hermiteCoeff (n := n) w β) ^ 2
        else
          (hermiteCoeff (n := n) v β) ^ 2 +
            (hermiteCoeff (n := n) w β) ^ 2) ≤
          (1 / (2 * (1 - ρ))) *
            ((multiDegree (n := n) β : ℝ) *
              ((hermiteCoeff (n := n) v β) ^ 2 +
                (hermiteCoeff (n := n) w β) ^ 2 -
                  2 * ρ ^ (multiDegree (n := n) β - 1) *
                    (hermiteCoeff (n := n) v β) *
                      (hermiteCoeff (n := n) w β))) := by
    intro β
    classical
    by_cases hβ0 : β = 0
    · simp only [hβ0, ↓reduceIte, one_div, mul_inv_rev, multiDegree_zero, CharP.cast_eq_zero, zero_le,
        Nat.sub_eq_zero_of_le, pow_zero, mul_one, zero_mul, mul_zero, Std.le_refl]
    · by_cases hβ1 : ∃ i : Fin n, β = unitMultiIndex (n := n) i
      · rcases hβ1 with ⟨i, rfl⟩
        -- Degree 1: the RHS is `(1/(2(1-ρ))) * (vβ - wβ)^2`.
        set a :=
          hermiteCoeff (n := n) v (unitMultiIndex (n := n) i)
        set b :=
          hermiteCoeff (n := n) w (unitMultiIndex (n := n) i)
        have hsq : a ^ 2 + b ^ 2 - 2 * a * b = (a - b) ^ 2 := by ring
        have hfac : (2⁻¹ : ℝ) ≤ (1 / (2 * (1 - ρ))) := by
          have hpos : (0 : ℝ) < 2 * (1 - ρ) := by nlinarith [h1_minus_ρ_pos]
          refine (le_div_iff₀' hpos).2 ?_
          have hle : (1 - ρ) ≤ 1 := by linarith [hρ.2]
          simpa [mul_assoc, mul_left_comm, mul_comm, sub_eq_add_neg] using hle
        have hmul :
            (2⁻¹ : ℝ) * (a - b) ^ 2 ≤ (1 / (2 * (1 - ρ))) * (a - b) ^ 2 := by
          exact mul_le_mul_of_nonneg_right hfac (sq_nonneg (a - b))
        have h_exists :
            ∃ i_1 : Fin n,
              unitMultiIndex (n := n) i = unitMultiIndex (n := n) i_1 := ⟨i, rfl⟩
        simpa only [hβ0, ↓reduceIte, h_exists, ↓reduceDIte, one_div, mul_inv_rev, multiDegree_unitMultiIndex, Nat.cast_one,
          tsub_self, pow_zero, mul_one, hsq, one_mul, ge_iff_le] using hmul
      · -- Degree ≥ 2: apply `coeff_bound_pow_div` at exponent `multiDegree β - 1`.
        have hdeg0 : multiDegree (n := n) β ≠ 0 := by
          intro hdeg0
          have hsum : (∑ i : Fin n, β i) = 0 := by
            dsimp only [multiDegree] at hdeg0
            exact hdeg0
          have hterm0 :=
            (Finset.sum_eq_zero_iff (s := Finset.univ) (f := fun i : Fin n => β i)).1 hsum
          have : β = 0 := by
            funext j
            simpa [Pi.zero_apply] using (hterm0 j (Finset.mem_univ j))
          exact hβ0 this
        have hdeg1 : multiDegree (n := n) β ≠ 1 := by
          intro hdeg1
          have hsum : (∑ i : Fin n, β i) = 1 := by
            dsimp only [multiDegree] at hdeg1
            exact hdeg1
          have hsum_ne0 : (∑ i : Fin n, β i) ≠ 0 := by
            rw [hsum]
            exact one_ne_zero
          obtain ⟨i, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne0
          have hi_ge1 : β i ≥ 1 := Nat.one_le_iff_ne_zero.2 hi.2
          have hsub_deg :
              multiDegree (n := n) (subUnit (n := n) β i) = 0 := by
            have := multiDegree_subUnit (n := n) β i hi_ge1
            -- `multiDegree (subUnit β i) = multiDegree β - 1 = 0`.
            simpa [hdeg1] using this
          have hsub_zero : subUnit (n := n) β i = 0 := by
            have hsum0 : (∑ j : Fin n, subUnit (n := n) β i j) = 0 := by
              dsimp only [multiDegree] at hsub_deg
              exact hsub_deg
            have hterm0 :=
              (Finset.sum_eq_zero_iff (s := Finset.univ)
                (f := fun j : Fin n => subUnit (n := n) β i j)).1 hsum0
            funext j
            simpa [Pi.zero_apply] using (hterm0 j (Finset.mem_univ j))
          rcases (subUnit_eq_zero_iff (n := n) β i).1 hsub_zero with hβ0' | hβ1'
          · exact hβ0 hβ0'
          · exact hβ1 ⟨i, hβ1'⟩

        have hdeg_ge2 : 2 ≤ multiDegree (n := n) β := by
          cases hdeg : multiDegree (n := n) β with
          | zero => cases hdeg0 hdeg
          | succ m =>
              cases m with
              | zero =>
                  have : multiDegree (n := n) β = 1 := by simp only [hdeg, zero_add]
                  cases hdeg1 this
              | succ m =>
                  exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m))

        have hk : 1 ≤ multiDegree (n := n) β - 1 := by
          have := Nat.sub_le_sub_right hdeg_ge2 1
          simpa using this

        set a := hermiteCoeff (n := n) v β
        set b := hermiteCoeff (n := n) w β
        set d : ℕ := multiDegree (n := n) β
        have hcoeff : a ^ 2 + b ^ 2 ≤ (a ^ 2 + b ^ 2 - 2 * ρ ^ (d - 1) * a * b) / (1 - ρ) := by
          simpa [a, b, d] using coeff_bound_pow_div a b ρ hρ (d - 1) hk

        have hX_nonneg : 0 ≤ (a ^ 2 + b ^ 2 - 2 * ρ ^ (d - 1) * a * b) / (1 - ρ) := by
          have hab0 : 0 ≤ a ^ 2 + b ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg b]
          exact le_trans hab0 hcoeff
        have hfac : (1 : ℝ) ≤ (d : ℝ) / 2 := by
          have : (2 : ℝ) ≤ (d : ℝ) := by
            exact_mod_cast hdeg_ge2
          nlinarith
        have hbig :
            a ^ 2 + b ^ 2 ≤ (d : ℝ) / 2 * ((a ^ 2 + b ^ 2 - 2 * ρ ^ (d - 1) * a * b) / (1 - ρ)) := by
          refine le_trans hcoeff ?_
          simpa [mul_comm] using (le_mul_of_one_le_left hX_nonneg hfac)

        have hbig' :
            a ^ 2 + b ^ 2 ≤
              (1 / (2 * (1 - ρ))) *
                ((d : ℝ) * (a ^ 2 + b ^ 2 - 2 * ρ ^ (d - 1) * a * b)) := by
          have :
              (d : ℝ) / 2 * ((a ^ 2 + b ^ 2 - 2 * ρ ^ (d - 1) * a * b) / (1 - ρ)) =
                (1 / (2 * (1 - ρ))) * ((d : ℝ) * (a ^ 2 + b ^ 2 - 2 * ρ ^ (d - 1) * a * b)) := by
            field_simp [h1_minus_ρ_ne]
          simpa [this] using hbig

        simpa [hβ0, hβ1, a, b, d] using hbig'

  -- Sum the coefficientwise inequality.
  rw [hlhs, hrhs]
  -- Convert to an `ENNReal` inequality to use monotonicity of `tsum`.
  let f : (Fin n → ℕ) → ℝ := fun β =>
    (if β = 0 then 0
    else if h : ∃ i : Fin n, β = unitMultiIndex (n := n) i then
      let i := Classical.choose h
      (1 / 2 : ℝ) * (hermiteCoeff (n := n) v β - hermiteCoeff (n := n) w β) ^ 2
    else
      (hermiteCoeff (n := n) v β) ^ 2 +
        (hermiteCoeff (n := n) w β) ^ 2)
  let g0 : (Fin n → ℕ) → ℝ := fun β =>
    (multiDegree (n := n) β : ℝ) *
      ((hermiteCoeff (n := n) v β) ^ 2 +
        (hermiteCoeff (n := n) w β) ^ 2 -
          2 * ρ ^ (multiDegree (n := n) β - 1) *
            (hermiteCoeff (n := n) v β) *
              (hermiteCoeff (n := n) w β))
  let g : (Fin n → ℕ) → ℝ := fun β => (1 / (2 * (1 - ρ))) * g0 β

  have hf_nonneg : ∀ β : Fin n → ℕ, 0 ≤ f β := by
    intro β
    classical
    by_cases hβ0 : β = 0
    · simp only [one_div, dite_eq_ite, hβ0, ↓reduceIte, Std.le_refl, f]
    · by_cases hβ1 : ∃ i : Fin n, β = unitMultiIndex (n := n) i
      · rcases hβ1 with ⟨i, rfl⟩
        have hβ1' :
            ∃ i_1 : Fin n,
              unitMultiIndex (n := n) i = unitMultiIndex (n := n) i_1 := ⟨i, rfl⟩
        have hhalf : (0 : ℝ) ≤ (2⁻¹ : ℝ) := by positivity
        have hsq :
            0 ≤
              (hermiteCoeff (n := n) v (unitMultiIndex (n := n) i) -
                  hermiteCoeff (n := n) w (unitMultiIndex (n := n) i)) ^ 2 :=
          sq_nonneg _
        simp [f, hβ0, hβ1', one_div]
        nlinarith
      · have hv : 0 ≤ (hermiteCoeff (n := n) v β) ^ 2 := sq_nonneg _
        have hw : 0 ≤ (hermiteCoeff (n := n) w β) ^ 2 := sq_nonneg _
        simpa [f, hβ0, hβ1] using add_nonneg hv hw

  have hg0_summable : Summable g0 := by
    classical
    -- `g0 β = (∑ i, (β i : ℝ)) * F β = ∑ i, (β i : ℝ) * F β`.
    have hsum_each : ∀ i : Fin n, Summable (fun β : Fin n → ℕ => (β i : ℝ) * F β) := by
      intro i
      simpa using hsum_weighted_F i
    have hsum_finset :
        Summable (fun β : Fin n → ℕ => ∑ i ∈ (Finset.univ : Finset (Fin n)), (β i : ℝ) * F β) := by
      refine Finset.induction ?_ ?_ (s := (Finset.univ : Finset (Fin n)))
      · exact summable_zero
      · intro i s his hsumm
        have hi : Summable (fun β : Fin n → ℕ => (β i : ℝ) * F β) := by
          exact hsum_each i
        simpa [Finset.sum_insert, his, add_comm, add_left_comm, add_assoc] using hi.add hsumm
    have hg0' :
        Summable (fun β : Fin n → ℕ => (∑ i : Fin n, (β i : ℝ)) * F β) := by
      simpa [Finset.sum_mul] using hsum_finset
    -- `multiDegree` is the same sum in `ℕ`, coerced to `ℝ`.
    refine hg0'.congr ?_
    intro β
    simp only [g0, F, vCoeff, wCoeff, multiDegree]
    congr 1
    exact (Nat.cast_sum Finset.univ β).symm

  have hg_summable : Summable g := hg0_summable.mul_left (1 / (2 * (1 - ρ)))
  have hg_nonneg : ∀ β : Fin n → ℕ, 0 ≤ g β := by
    intro β
    exact le_trans (hf_nonneg β) (by simpa [f, g] using hterm β)

  have hf_summable : Summable f :=
    Summable.of_nonneg_of_le (f := g) (g := f) hf_nonneg (by
      intro β
      simpa [f, g] using hterm β) hg_summable

  have htsum_le : (∑' β : Fin n → ℕ, f β) ≤ ∑' β : Fin n → ℕ, g β := by
    have h_ofReal :
        ENNReal.ofReal (∑' β : Fin n → ℕ, f β) ≤ ENNReal.ofReal (∑' β : Fin n → ℕ, g β) := by
      rw [ENNReal.ofReal_tsum_of_nonneg hf_nonneg hf_summable,
        ENNReal.ofReal_tsum_of_nonneg hg_nonneg hg_summable]
      refine ENNReal.tsum_le_tsum ?_
      intro β
      exact ENNReal.ofReal_le_ofReal (by
        simpa [f, g] using hterm β)
    have hg_tsum_nonneg : 0 ≤ (∑' β : Fin n → ℕ, g β) := tsum_nonneg hg_nonneg
    exact (ENNReal.ofReal_le_ofReal_iff hg_tsum_nonneg).1 h_ofReal

  have hg_tsum :
      (∑' β : Fin n → ℕ, g β) = (1 / (2 * (1 - ρ))) * (∑' β : Fin n → ℕ, g0 β) := by
    simpa [g, mul_assoc] using
      (tsum_mul_left (a := (1 / (2 * (1 - ρ)))) (f := g0))
  have htsum_le' :
      (∑' β : Fin n → ℕ, f β) ≤ (1 / (2 * (1 - ρ))) * (∑' β : Fin n → ℕ, g0 β) := by
    calc
      (∑' β : Fin n → ℕ, f β) ≤ ∑' β : Fin n → ℕ, g β := htsum_le
      _ = (1 / (2 * (1 - ρ))) * (∑' β : Fin n → ℕ, g0 β) := hg_tsum
  simpa only [f, g0] using htsum_le'

set_option maxHeartbeats 200000
/--
**Poincaré-type inequality for correlated gradients** (the two-function Poincaré lemma of the
robust Borell argument).

If the gradients of `v` and `w` are close on `ρ`-correlated inputs, then `v` and `w` are close
to the affine functions with slope `a = (𝔼[∇v] + 𝔼[∇w])/2`:
  `𝔼[(v - ⟨x, a⟩ - 𝔼v)²] + 𝔼[(w - ⟨x, a⟩ - 𝔼w)²] ≤ (1/(2(1-ρ))) · 𝔼_ρ[|∇v(X) - ∇w(Y)|²]`
for `0 < ρ < 1`. The hypotheses are those of `hermite_coefficient_bound`: `v, w` and their
coordinate gradients lie in `L²(γⁿ)`, and the Hermite coefficients satisfy the
integration-by-parts identities (degree-1 coefficients equal the expected gradient; the
coefficients of `∂ᵢu` at `α` are `√(αᵢ + 1)` times those of `u` at `α + eᵢ`).

Proof idea: expand `v = ∑ b_α H_α` and `w = ∑ c_α H_α`. The left side is
`∑_{|α| ≥ 2} (b_α² + c_α²)` plus `∑_{|α| = 1} (b_α - c_α)²/2`, and by correlated Parseval
`𝔼_ρ[|∇v(X) - ∇w(Y)|²] = ∑_α |α| (b_α² + c_α² - 2ρ^{|α|-1} b_α c_α)`; the inequality then holds
coefficient by coefficient. The proof is `hermite_coefficient_bound`.
-/
theorem poincare_gradient_correlated
    (v w : (Fin n → ℝ) → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (hv_L2 : MemLp v 2 (gaussianPi n))
    (hw_L2 : MemLp w 2 (gaussianPi n))
    (hgradv_L2 : ∀ i : Fin n, MemLp (fun x => gradient' v x i) 2 (gaussianPi n))
    (hgradw_L2 : ∀ i : Fin n, MemLp (fun x => gradient' w x i) 2 (gaussianPi n))
    (hv_deg1 : ∀ i : Fin n,
      expectedGradient (n := n) v i =
        hermiteCoeff (n := n) v (unitMultiIndex (n := n) i))
    (hw_deg1 : ∀ i : Fin n,
      expectedGradient (n := n) w i =
        hermiteCoeff (n := n) w (unitMultiIndex (n := n) i))
    (hv_gradCoeff : ∀ i : Fin n, ∀ α : Fin n → ℕ,
      hermiteCoeff (n := n) (fun x => gradient' v x i) α =
        Real.sqrt (α i + 1 : ℝ) *
          hermiteCoeff (n := n) v (addUnit (n := n) α i))
    (hw_gradCoeff : ∀ i : Fin n, ∀ α : Fin n → ℕ,
      hermiteCoeff (n := n) (fun x => gradient' w x i) α =
        Real.sqrt (α i + 1 : ℝ) *
          hermiteCoeff (n := n) w (addUnit (n := n) α i)) :
    let a := (1/2 : ℝ) • (expectedGradient v + expectedGradient w)
    let linear_approx (u : (Fin n → ℝ) → ℝ) := fun x => u x - (∑ i, x i * a i) - expectedValue u
    expectedValue (fun x => (linear_approx v x)^2) +
    expectedValue (fun x => (linear_approx w x)^2) ≤
    (1 / (2 * (1 - ρ))) * gaussianExpectation ρ (fun x y =>
      ∑ i, (gradient' v x i - gradient' w y i)^2) := by
    exact hermite_coefficient_bound v w ρ hρ hv_L2 hw_L2 hgradv_L2 hgradw_L2
      hv_deg1 hw_deg1 hv_gradCoeff hw_gradCoeff

/-- **Ornstein–Uhlenbeck semigroup on a general halfspace.**

For the halfspace `B = {x | ⟨a, x⟩ ≥ b}` with `σ² = ∑ᵢ aᵢ² > 0` and `t > 0`,
  `P_t 1_B(x) = Φ((⟨a, e^{-t}x⟩ - b) / (σ·√(1 - e^{-2t})))`.

This generalizes `ornsteinUhlenbeck_firstCoord_halfspace` to arbitrary halfspace directions.

Proof outline:
1. `P_t 1_B(x) = ∫ 1_B(e^{-t}x + √(1-e^{-2t}) z) dγⁿ(z)`.
2. The condition `⟨a, e^{-t}x + √(1-e^{-2t}) z⟩ ≥ b` is equivalent to
   `⟨a, z⟩ ≥ (b - ⟨a, e^{-t}x⟩)/√(1-e^{-2t})`.
3. Under `γⁿ` the linear form `⟨a, z⟩` has law `N(0, σ²)` (`gaussianMeasure_halfspace_linearForm`).
4. Hence `P_t 1_B(x) = 1 - Φ((b - ⟨a, e^{-t}x⟩)/(σ√(1-e^{-2t})))`, which is
   `Φ((⟨a, e^{-t}x⟩ - b)/(σ√(1-e^{-2t})))`.
-/
lemma ornsteinUhlenbeck_general_halfspace (n : ℕ) (t : ℝ) (ht : 0 < t)
    (a : Fin n → ℝ) (b : ℝ) (hσ_pos : 0 < ∑ i, (a i)^2)
    (x : Fin n → ℝ) :
    let σ := Real.sqrt (∑ i, (a i)^2)
    let B : Set (Fin n → ℝ) := {y | ∑ i, a i * y i ≥ b}
    ornsteinUhlenbeck' n t (setIndicator' B) x =
    stdNormalCDF ((∑ i, a i * (Real.exp (-t) * x i) - b) / (σ * Real.sqrt (1 - Real.exp (-2*t)))) := by
  intro σ B
  simp only [ornsteinUhlenbeck', gaussianNoiseOp, setIndicator']

  let ρ := Real.exp (-t)
  let τ := Real.sqrt (1 - ρ^2)  -- noise scale
  have hρ_pos : 0 < ρ := Real.exp_pos _
  have hρ_lt_one : ρ < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hρ_sq_lt_one : ρ^2 < 1 := by
    calc ρ^2 < 1^2 := sq_lt_sq' (by linarith) hρ_lt_one
      _ = 1 := one_pow 2
  have hτ_sq_pos : 0 < 1 - ρ^2 := by linarith
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr hτ_sq_pos
  have hτ_ne_zero : τ ≠ 0 := ne_of_gt hτ_pos
  have hσ_pos' : 0 < σ := Real.sqrt_pos_of_pos hσ_pos

  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)

  have hρ_eq : ρ = Real.exp (-t) := rfl
  have hρ_sq_eq : ρ^2 = Real.exp (-2*t) := by
    simp only [ρ]; rw [sq, ← Real.exp_add]; ring_nf
  have hτ_sq_eq : 1 - ρ^2 = 1 - Real.exp (-2*t) := by rw [hρ_sq_eq]
  have hτ_eq : τ = Real.sqrt (1 - Real.exp (-2*t)) := by rw [← hτ_sq_eq]

  -- The condition `⟨a, ρx + τz⟩ ≥ b` is equivalent to `⟨a, z⟩ ≥ b' = (b - ρ⟨a, x⟩)/τ`.
  let b' := (b - ρ * ∑ i, a i * x i) / τ

  have h_sum_dist : ∀ z : Fin n → ℝ, ∑ i, a i * (ρ * x i + τ * z i) =
      ρ * ∑ i, a i * x i + τ * ∑ i, a i * z i := fun z => by
    have h1 : ∑ i, a i * (ρ * x i + τ * z i) = ∑ i, (a i * ρ * x i + a i * τ * z i) := by
      congr 1; ext i; ring
    have h2 : ∑ i, (a i * ρ * x i + a i * τ * z i) =
        ∑ i, a i * ρ * x i + ∑ i, a i * τ * z i := Finset.sum_add_distrib
    have h3 : ∑ i, a i * ρ * x i = ρ * ∑ i, a i * x i := by
      rw [Finset.mul_sum]; congr 1; ext i; ring
    have h4 : ∑ i, a i * τ * z i = τ * ∑ i, a i * z i := by
      rw [Finset.mul_sum]; congr 1; ext i; ring
    rw [h1, h2, h3, h4]

  have h_set_eq : {z : Fin n → ℝ | (fun i => ρ * x i + τ * z i) ∈ B} =
      {z : Fin n → ℝ | ∑ i, a i * z i ≥ b'} := by
    ext z
    simp only [Set.mem_ofPred_eq, B, b']
    rw [h_sum_dist]
    constructor
    · intro h
      have h1 : τ * ∑ i, a i * z i ≥ b - ρ * ∑ i, a i * x i := by linarith
      have h2 : b - ρ * ∑ i, a i * x i ≤ (∑ i, a i * z i) * τ := by
        have : b - ρ * ∑ i, a i * x i ≤ τ * ∑ i, a i * z i := by linarith
        simpa [mul_comm, mul_left_comm, mul_assoc] using this
      exact (div_le_iff₀ hτ_pos).2 h2
    · intro h
      have h2 : b - ρ * ∑ i, a i * x i ≤ (∑ i, a i * z i) * τ :=
        (div_le_iff₀ hτ_pos).1 h
      have : b - ρ * ∑ i, a i * x i ≤ τ * ∑ i, a i * z i := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using h2
      linarith

  -- `⟨a, z⟩` has law `N(0, σ²)` under `γⁿ`.
  have h_measure := gaussianMeasure_halfspace_linearForm n a b' hσ_pos

  have hB'_meas : MeasurableSet {z : Fin n → ℝ | ∑ i, a i * z i ≥ b'} := by
    apply measurableSet_le
    · exact measurable_const
    · apply Finset.measurable_sum; intro i _
      exact measurable_const.mul (measurable_pi_apply i)

  have h_B_meas : MeasurableSet {z : Fin n → ℝ | (fun i => ρ * x i + τ * z i) ∈ B} := by
    rw [h_set_eq]; exact hB'_meas

  have h_integral_eq_measure :
      ∫ (w : Fin n → ℝ), (if (fun i => ρ * x i + τ * w i) ∈ B then (1 : ℝ) else 0) ∂γn =
      (γn {w : Fin n → ℝ | ∑ i, a i * w i ≥ b'}).toReal := by
    have h_ite_eq_indicator : (fun (w : Fin n → ℝ) => if (fun i => ρ * x i + τ * w i) ∈ B then (1 : ℝ) else 0) =
        {w : Fin n → ℝ | (fun i => ρ * x i + τ * w i) ∈ B}.indicator (1 : (Fin n → ℝ) → ℝ) := by
      ext w; simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq]
    rw [h_ite_eq_indicator, MeasureTheory.integral_indicator_one h_B_meas, h_set_eq]
    rfl

  -- Rewrite the OU kernel into the `ρ/τ` notation before applying `h_integral_eq_measure`.
  have h_integral_eq_measure' :
      ∫ (w : Fin n → ℝ),
          (if (fun i => Real.exp (-t) * x i + Real.sqrt (1 - Real.exp (-t) ^ 2) * w i) ∈ B then (1 : ℝ) else 0) ∂γn =
        (γn {w : Fin n → ℝ | ∑ i, a i * w i ≥ b'}).toReal := by
    simpa [ρ, τ] using h_integral_eq_measure

  have h_integral_eq_measure'' :
      ∫ (w : Fin n → ℝ),
          (if (fun i => Real.exp (-t) * x i + Real.sqrt (1 - Real.exp (-t) ^ 2) * w i) ∈ B then (1 : ℝ) else 0) ∂
            MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1) =
        (γn {w : Fin n → ℝ | ∑ i, a i * w i ≥ b'}).toReal := by
    simpa [γn] using h_integral_eq_measure'

  have h_lhs :
      (∫ (z : Fin n → ℝ),
          if (fun i => Real.exp (-t) * x i + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i) ∈ B then (1 : ℝ) else 0 ∂
            MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) =
        1 - stdNormalCDF (b' / σ) := by
    calc
      (∫ (z : Fin n → ℝ),
          if (fun i => Real.exp (-t) * x i + Real.sqrt (1 - Real.exp (-t) ^ 2) * z i) ∈ B then (1 : ℝ) else 0 ∂
            MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)) =
          (γn {w : Fin n → ℝ | ∑ i, a i * w i ≥ b'}).toReal := by
        simpa using h_integral_eq_measure''
      _ = 1 - stdNormalCDF (b' / σ) := h_measure

  refine h_lhs.trans ?_

  -- `1 - Φ(y) = Φ(-y)`
  have h_neg : 1 - stdNormalCDF (b' / σ) = stdNormalCDF (-(b' / σ)) := by
    rw [← stdNormalCDF_neg]
  rw [h_neg]

  -- Simplify `-(b'/σ) = (ρ⟨a, x⟩ - b)/(σ τ)`
  congr 1
  simp only [b', hρ_eq, hτ_eq]
  have hσ_ne : (σ : ℝ) ≠ 0 := ne_of_gt hσ_pos'
  have hτ_ne' : Real.sqrt (1 - Real.exp (-2 * t)) ≠ 0 := by
    have h_one_sub_pos : 0 < 1 - Real.exp (-2 * t) := by
      have h_exp_lt_one : Real.exp (-2 * t) < 1 := by
        rw [Real.exp_lt_one_iff]
        linarith
      linarith
    exact ne_of_gt (Real.sqrt_pos_of_pos h_one_sub_pos)
  field_simp [hσ_ne, hτ_ne']
  have h_sum_scale_left :
      (∑ i : Fin n, Real.exp (-t) * a i * x i) = Real.exp (-t) * (∑ i : Fin n, a i * x i) := by
    rw [Finset.mul_sum]
    congr 1
    ext i
    ring
  have h_sum_scale_right :
      (∑ i : Fin n, a i * (x i * Real.exp (-t))) = Real.exp (-t) * (∑ i : Fin n, a i * x i) := by
    have :
        (∑ i : Fin n, a i * (x i * Real.exp (-t))) =
          ∑ i : Fin n, Real.exp (-t) * (a i * x i) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    rw [this]
    simpa only using (Finset.mul_sum (s := Finset.univ) (a := Real.exp (-t)) (f := fun i : Fin n => a i * x i)).symm
  simp only [h_sum_scale_left, sub_eq_add_neg]
  ring

/-- **Ornstein–Uhlenbeck semigroup outside a centered halfspace.**

For the centered halfspace `B = {x | ⟨a, x⟩ ≥ 0}` (so `γⁿ(B) = 1/2`) with `∑ᵢ aᵢ² > 0`, `t > 0`
and `x ∉ B` (that is, `⟨a, x⟩ < 0`), we have `P_t 1_B(x) < 1/2`.

By `ornsteinUhlenbeck_general_halfspace` with `b = 0`, `P_t 1_B(x) = Φ(ρ⟨a, x⟩/(σ√(1-ρ²)))` with
`ρ = e^{-t}`, and the argument is negative.

Centering is needed: for `b < 0` we have `γⁿ(B) > 1/2`, and `P_t 1_B(x) → γⁿ(B)` as `t → ∞`
for every `x`. -/
lemma ornsteinUhlenbeck_centered_halfspace_outside_lt_half (n : ℕ) (t : ℝ) (ht : 0 < t)
    (a : Fin n → ℝ) (hσ_pos : 0 < ∑ i, (a i)^2) (x : Fin n → ℝ)
    (hx : ∑ i, a i * x i < 0) :
    let B : Set (Fin n → ℝ) := {y | ∑ i, a i * y i ≥ 0}
    ornsteinUhlenbeck' n t (setIndicator' B) x < 1/2 := by
  intro B

  let ρ := Real.exp (-t)
  let σ := Real.sqrt (∑ i, (a i)^2)

  have hρ_pos : 0 < ρ := Real.exp_pos _
  have hρ_lt_one : ρ < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hσ_pos' : 0 < σ := Real.sqrt_pos_of_pos hσ_pos

  have h_arg_neg : ρ * (∑ i, a i * x i) < 0 := mul_neg_of_pos_of_neg hρ_pos hx

  have hρ_sq_lt_one : ρ^2 < 1 := by
    calc ρ^2 < 1^2 := sq_lt_sq' (by linarith) hρ_lt_one
      _ = 1 := one_pow 2
  have h_one_sub_pos : 0 < 1 - ρ^2 := by linarith
  have h_sqrt_pos : 0 < Real.sqrt (1 - ρ^2) := Real.sqrt_pos_of_pos h_one_sub_pos
  have h_denom_pos : σ * Real.sqrt (1 - ρ^2) > 0 := mul_pos hσ_pos' h_sqrt_pos

  let c := - ρ * (∑ i, a i * x i) / Real.sqrt (1 - ρ^2)
  have hc_pos : c > 0 := by
    simp only [c, neg_mul]
    apply div_pos
    · exact neg_pos.mpr (mul_neg_of_pos_of_neg hρ_pos hx)
    · exact h_sqrt_pos

  -- The explicit formula `ornsteinUhlenbeck_general_halfspace` with `b = 0`.
  have h_formula :
      ornsteinUhlenbeck' n t (setIndicator' B) x =
        stdNormalCDF
          ((∑ i, a i * (Real.exp (-t) * x i) - (0 : ℝ)) /
            (σ * Real.sqrt (1 - Real.exp (-2 * t)))) :=
    ornsteinUhlenbeck_general_halfspace (n := n) (t := t) (ht := ht)
      (a := a) (b := 0) (hσ_pos := hσ_pos) (x := x)
  -- Simplify the argument: it is a positive constant times ⟨a,x⟩, hence negative.
  have h_denom_pos :
      0 < σ * Real.sqrt (1 - Real.exp (-2 * t)) := by
    have hσ_pos'' : 0 < σ := Real.sqrt_pos_of_pos hσ_pos
    have h2t_pos : 0 < 2 * t := by linarith
    have h_exp_gt_one : 1 < Real.exp (2 * t) := Real.one_lt_exp_iff.mpr h2t_pos
    have h_one_sub_pos : 0 < 1 - Real.exp (-2 * t) := by
      have h_exp_lt_one : Real.exp (-2 * t) < 1 := by
        rw [Real.exp_lt_one_iff]
        linarith
      linarith
    exact mul_pos hσ_pos'' (Real.sqrt_pos_of_pos h_one_sub_pos)
  have h_arg_neg :
      ((∑ i, a i * (Real.exp (-t) * x i)) / (σ * Real.sqrt (1 - Real.exp (-2 * t)))) < 0 := by
    have h_sum_scale :
        (∑ i, a i * (Real.exp (-t) * x i)) = Real.exp (-t) * (∑ i, a i * x i) := by
      rw [Finset.mul_sum]
      congr 1
      ext i
      ring
    have hρ_pos : 0 < Real.exp (-t) := Real.exp_pos _
    have h_num_neg : Real.exp (-t) * (∑ i, a i * x i) < 0 := mul_neg_of_pos_of_neg hρ_pos hx
    have h_den_pos : 0 < σ * Real.sqrt (1 - Real.exp (-2 * t)) := h_denom_pos
    simpa [h_sum_scale, div_eq_mul_inv] using (div_neg_of_neg_of_pos h_num_neg h_den_pos)
  -- Conclude via strict monotonicity of Φ and Φ(0)=1/2.
  have h_lt :
      stdNormalCDF
          ((∑ i, a i * (Real.exp (-t) * x i)) / (σ * Real.sqrt (1 - Real.exp (-2 * t)))) <
        stdNormalCDF 0 :=
    stdNormalCDF_strictMono h_arg_neg
  have h0 : stdNormalCDF 0 = (1 / 2 : ℝ) := by simpa using stdNormalCDF_zero
  have h_simp :
      ((∑ i, a i * (Real.exp (-t) * x i) - (0 : ℝ)) /
            (σ * Real.sqrt (1 - Real.exp (-2 * t)))) =
        ((∑ i, a i * (Real.exp (-t) * x i)) / (σ * Real.sqrt (1 - Real.exp (-2 * t)))) := by
    ring
  rw [h_formula, h_simp]
  have : stdNormalCDF
      ((∑ i, a i * (Real.exp (-t) * x i)) / (σ * Real.sqrt (1 - Real.exp (-2 * t)))) < (1 / 2 : ℝ) := by
    simpa [h0] using h_lt
  simpa using this

/-!
### A coupling identity for self-adjointness of the Ornstein–Uhlenbeck semigroup

A two-function variant of `Gaussian.bivariateGaussian_pi_integral_eq`, used to write
`𝔼[(P_t f)(X) g(X)]` as an integral against the `ρ`-correlated bivariate Gaussian.
-/

/-- Two-function coupling identity: for the product of `n` bivariate Gaussians with
correlation `ρ`, `𝔼[f(X) g(Y)] = ∫∫ f(z₁) g(ρz₁ + √(1-ρ²) z₂) dγⁿ(z₂) dγⁿ(z₁)`. -/
lemma bivariateGaussian_pi_integral_eq_two (n : ℕ) (ρ : ℝ)
    (f g : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hfg_int : MeasureTheory.Integrable
        (fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) =>
          f z₁z₂.1 * g (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ^2) * z₁z₂.2 i))
        ((MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)).prod
         (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)))) :
    let μn := MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    let γn := MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
    ∫ (xy : Fin n → ℝ × ℝ), f (fun i => (xy i).1) * g (fun i => (xy i).2) ∂μn =
    ∫ (z₁ : Fin n → ℝ), ∫ (z₂ : Fin n → ℝ),
      f z₁ * g (fun i => ρ * z₁ i + Real.sqrt (1 - ρ^2) * z₂ i) ∂γn ∂γn := by
  -- Same argument as `Gaussian.bivariateGaussian_pi_integral_eq`, with two functions.
  classical
  let γ := ProbabilityTheory.gaussianReal 0 1
  let γn := MeasureTheory.Measure.pi (fun _ : Fin n => γ)
  let γγ : MeasureTheory.Measure (ℝ × ℝ) := γ.prod γ
  let prodγγ := MeasureTheory.Measure.pi (fun _ : Fin n => γγ)

  have hcoupling_meas : Measurable (gaussianCoupling ρ) := by
    exact (gaussianCoupling ρ).measurable

  have hcoord_meas :
      Measurable (fun (xy : Fin n → ℝ × ℝ) (i : Fin n) => gaussianCoupling ρ (xy i)) := by
    apply Measurable.of_eval
    intro i
    exact hcoupling_meas.comp (measurable_pi_apply i)

  have : ∀ i : Fin n, MeasureTheory.SigmaFinite ((γγ).map (gaussianCoupling ρ)) := by
    intro i; infer_instance

  have hμn_eq :
      MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ) =
        prodγγ.map (fun xy i => gaussianCoupling ρ (xy i)) := by
    conv_lhs =>
      rw [show (fun _ : Fin n => bivariateGaussian ρ) =
        (fun i => (γγ).map (gaussianCoupling ρ)) by ext i; rfl]
    rw [← MeasureTheory.Measure.pi_map_pi]
    intro i
    exact hcoupling_meas.aemeasurable

  have hMeasPres : MeasureTheory.MeasurePreserving
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n))
      prodγγ (γn.prod γn) :=
    MeasureTheory.measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n) (fun _ => γ) (fun _ => γ)

  let integrand : (Fin n → ℝ × ℝ) → ℝ := fun xy =>
    f (fun i => (xy i).1) * g (fun i => (xy i).2)

  have step1 :
      ∫ (xy : Fin n → ℝ × ℝ), integrand xy ∂(MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) =
        ∫ (zw : Fin n → ℝ × ℝ), integrand (fun i => gaussianCoupling ρ (zw i)) ∂prodγγ := by
    rw [hμn_eq]
    have hproj1 : Measurable (fun (xy : Fin n → ℝ × ℝ) (i : Fin n) => (xy i).1) :=
      Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i))
    have hproj2 : Measurable (fun (xy : Fin n → ℝ × ℝ) (i : Fin n) => (xy i).2) :=
      Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i))
    have hintegrand_meas : Measurable integrand :=
      (hf_meas.comp hproj1).mul (hg_meas.comp hproj2)
    rw [MeasureTheory.integral_map hcoord_meas.aemeasurable hintegrand_meas.aestronglyMeasurable]

  have step2 : ∀ zw : Fin n → ℝ × ℝ,
      integrand (fun i => gaussianCoupling ρ (zw i)) =
        f (fun i => (zw i).1) * g (fun i => ρ * (zw i).1 + Real.sqrt (1 - ρ^2) * (zw i).2) := by
    intro zw
    simp only [integrand, gaussianCoupling_apply]

  have step3 :
      ∫ (zw : Fin n → ℝ × ℝ), integrand (fun i => gaussianCoupling ρ (zw i)) ∂prodγγ =
        ∫ (zw : Fin n → ℝ × ℝ),
          f (fun i => (zw i).1) * g (fun i => ρ * (zw i).1 + Real.sqrt (1 - ρ^2) * (zw i).2) ∂prodγγ := by
    congr 1

  have step4 :
      ∫ (zw : Fin n → ℝ × ℝ),
          f (fun i => (zw i).1) * g (fun i => ρ * (zw i).1 + Real.sqrt (1 - ρ^2) * (zw i).2) ∂prodγγ =
        ∫ (z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ)),
          f z₁z₂.1 * g (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ^2) * z₁z₂.2 i) ∂(γn.prod γn) := by
    have h := hMeasPres.symm.integral_comp
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).symm.measurableEmbedding
      (fun zw =>
        f (fun i => (zw i).1) * g (fun i => ρ * (zw i).1 + Real.sqrt (1 - ρ^2) * (zw i).2))
    rw [← h]
    congr 1

  have step5 :
      ∫ (z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ)),
          f z₁z₂.1 * g (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ^2) * z₁z₂.2 i) ∂(γn.prod γn) =
        ∫ (z₁ : Fin n → ℝ), ∫ (z₂ : Fin n → ℝ),
          f z₁ * g (fun i => ρ * z₁ i + Real.sqrt (1 - ρ^2) * z₂ i) ∂γn ∂γn := by
    rw [MeasureTheory.integral_prod]
    exact hfg_int

  simp only
  calc
    ∫ (xy : Fin n → ℝ × ℝ), f (fun i => (xy i).1) * g (fun i => (xy i).2)
        ∂(MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ))
        = ∫ (zw : Fin n → ℝ × ℝ), integrand (fun i => gaussianCoupling ρ (zw i)) ∂prodγγ := by
            simpa only [integrand] using step1
    _ = ∫ (zw : Fin n → ℝ × ℝ),
          f (fun i => (zw i).1) * g (fun i => ρ * (zw i).1 + Real.sqrt (1 - ρ^2) * (zw i).2) ∂prodγγ := by
            simp only [step2]
    _ = ∫ (z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ)),
          f z₁z₂.1 * g (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ^2) * z₁z₂.2 i) ∂(γn.prod γn) := step4
    _ = ∫ (z₁ : Fin n → ℝ), ∫ (z₂ : Fin n → ℝ),
          f z₁ * g (fun i => ρ * z₁ i + Real.sqrt (1 - ρ^2) * z₂ i) ∂γn ∂γn := step5

/-- **Self-adjointness of the Ornstein–Uhlenbeck semigroup** with respect to the Gaussian
measure: for bounded measurable `f, g` and `t ≥ 0`, `𝔼_γ[(P_t f) · g] = 𝔼_γ[f · (P_t g)]`.

Proof outline: with `ρ = e^{-t}`, both sides are integrals of `g(X) f(Y)` and `f(X) g(Y)` against
the product `μn` of `n` bivariate Gaussians with correlation `ρ`
(`bivariateGaussian_pi_integral_eq_two`). The coordinate swap `(x, y) ↦ (y, x)` preserves `μn`
(`gaussianCoupling_swap_invariant`, coordinatewise), so the two integrals agree. -/
lemma ornsteinUhlenbeck_selfAdjoint (f g : (Fin n → ℝ) → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bdd : ∃ M : ℝ, ∀ x, |f x| ≤ M) (hg_bdd : ∃ M : ℝ, ∀ x, |g x| ≤ M) :
    gaussianMean n (fun x => ornsteinUhlenbeck' n t f x * g x) =
    gaussianMean n (fun x => f x * ornsteinUhlenbeck' n t g x) := by
  classical
  let ρ : ℝ := Real.exp (-t)
  let γn : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  let μn : MeasureTheory.Measure (Fin n → ℝ × ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => bivariateGaussian ρ)

  have hf_int : MeasureTheory.Integrable f γn := by
    obtain ⟨M, hM⟩ := hf_bdd
    exact MeasureTheory.Integrable.of_bound hf_meas.aestronglyMeasurable M
      (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hM x))
  have hg_int : MeasureTheory.Integrable g γn := by
    obtain ⟨M, hM⟩ := hg_bdd
    exact MeasureTheory.Integrable.of_bound hg_meas.aestronglyMeasurable M
      (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hM x))

  have hg_f_int :
      MeasureTheory.Integrable
        (fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) =>
          g z₁z₂.1 *
            f (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ ^ 2) * z₁z₂.2 i))
        (γn.prod γn) := by
    obtain ⟨Mg, hMg⟩ := hg_bdd
    obtain ⟨Mf, hMf⟩ := hf_bdd
    have hmeas :
        Measurable (fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) =>
          g z₁z₂.1 *
            f (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ ^ 2) * z₁z₂.2 i)) := by
      apply Measurable.mul
      · exact hg_meas.comp measurable_fst
      ·
        apply hf_meas.comp
        apply Measurable.of_eval
        intro i
        exact (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
          (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
    have hbdd :
        ∀ z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ),
          ‖g z₁z₂.1 *
              f (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ ^ 2) * z₁z₂.2 i)‖ ≤ Mg * Mf := by
      intro z₁z₂
      rw [Real.norm_eq_abs, abs_mul]
      have hg' : |g z₁z₂.1| ≤ Mg := hMg _
      have hf' :
          |f (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ ^ 2) * z₁z₂.2 i)| ≤ Mf := hMf _
      have hMg_nn : 0 ≤ Mg := le_trans (abs_nonneg _) hg'
      exact mul_le_mul hg' hf' (abs_nonneg _) hMg_nn
    exact MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable (Mg * Mf)
      (Filter.Eventually.of_forall hbdd)

  have hf_g_int :
      MeasureTheory.Integrable
        (fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) =>
          f z₁z₂.1 *
            g (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ ^ 2) * z₁z₂.2 i))
        (γn.prod γn) := by
    obtain ⟨Mf, hMf⟩ := hf_bdd
    obtain ⟨Mg, hMg⟩ := hg_bdd
    have hmeas :
        Measurable (fun z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ) =>
          f z₁z₂.1 *
            g (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ ^ 2) * z₁z₂.2 i)) := by
      apply Measurable.mul
      · exact hf_meas.comp measurable_fst
      ·
        apply hg_meas.comp
        apply Measurable.of_eval
        intro i
        exact (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
          (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd))
    have hbdd :
        ∀ z₁z₂ : (Fin n → ℝ) × (Fin n → ℝ),
          ‖f z₁z₂.1 *
              g (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ ^ 2) * z₁z₂.2 i)‖ ≤ Mf * Mg := by
      intro z₁z₂
      rw [Real.norm_eq_abs, abs_mul]
      have hf' : |f z₁z₂.1| ≤ Mf := hMf _
      have hg' :
          |g (fun i => ρ * z₁z₂.1 i + Real.sqrt (1 - ρ ^ 2) * z₁z₂.2 i)| ≤ Mg := hMg _
      have hMf_nn : 0 ≤ Mf := le_trans (abs_nonneg _) hf'
      exact mul_le_mul hf' hg' (abs_nonneg _) hMf_nn
    exact MeasureTheory.Integrable.of_bound hmeas.aestronglyMeasurable (Mf * Mg)
      (Filter.Eventually.of_forall hbdd)

  -- Coupling identities.
  have h_coup_gf :=
    bivariateGaussian_pi_integral_eq_two (n := n) (ρ := ρ) (f := g) (g := f)
      hg_meas hf_meas hg_f_int
  have h_coup_fg :=
    bivariateGaussian_pi_integral_eq_two (n := n) (ρ := ρ) (f := f) (g := g)
      hf_meas hg_meas hf_g_int

  -- Rewrite both sides as integrals against μn.
  have hLHS :
      gaussianMean n (fun x => ornsteinUhlenbeck' n t f x * g x) =
        ∫ (xy : Fin n → ℝ × ℝ), g (fun i => (xy i).1) * f (fun i => (xy i).2) ∂μn := by
    unfold gaussianMean ornsteinUhlenbeck' gaussianNoiseOp
    simp
    have h_inner :
        (fun x : Fin n → ℝ =>
          (∫ z : Fin n → ℝ,
              f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) ∂γn) * g x) =
        (fun x : Fin n → ℝ =>
          ∫ z : Fin n → ℝ,
              g x * f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) ∂γn) := by
      funext x
      have := (MeasureTheory.integral_mul_const (μ := γn) (r := g x)
        (f := fun z : Fin n → ℝ => f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i)))
      simpa [mul_comm, mul_left_comm, mul_assoc] using this.symm
    have h_coup_gf' :
        (∫ (z₁ : Fin n → ℝ), ∫ (z₂ : Fin n → ℝ),
            g z₁ * f (fun i => ρ * z₁ i + Real.sqrt (1 - ρ ^ 2) * z₂ i) ∂γn ∂γn) =
          ∫ (xy : Fin n → ℝ × ℝ), g (fun i => (xy i).1) * f (fun i => (xy i).2) ∂μn := by
      simpa [μn, γn] using h_coup_gf.symm
    have h_rewrite :
        (∫ (x : Fin n → ℝ),
            (∫ (z : Fin n → ℝ),
                f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) ∂γn) * g x ∂γn) =
          ∫ (x : Fin n → ℝ), ∫ (z : Fin n → ℝ),
              g x * f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) ∂γn ∂γn := by
      simp (config := { failIfUnchanged := false }) [h_inner]
    calc
      (∫ (x : Fin n → ℝ),
          (∫ (z : Fin n → ℝ),
              f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) ∂γn) * g x ∂γn)
          =
        ∫ (x : Fin n → ℝ), ∫ (z : Fin n → ℝ),
            g x * f (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) ∂γn ∂γn := h_rewrite
      _ = ∫ (xy : Fin n → ℝ × ℝ), g (fun i => (xy i).1) * f (fun i => (xy i).2) ∂μn := by
        simpa using h_coup_gf'

  have hRHS :
      gaussianMean n (fun x => f x * ornsteinUhlenbeck' n t g x) =
        ∫ (xy : Fin n → ℝ × ℝ), f (fun i => (xy i).1) * g (fun i => (xy i).2) ∂μn := by
    unfold gaussianMean ornsteinUhlenbeck' gaussianNoiseOp
    simp
    have h_inner :
        (fun x : Fin n → ℝ =>
          f x *
            (∫ z : Fin n → ℝ,
              g (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) ∂γn)) =
        (fun x : Fin n → ℝ =>
          ∫ z : Fin n → ℝ,
            f x * g (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) ∂γn) := by
      funext x
      simpa [mul_assoc] using
        (MeasureTheory.integral_const_mul (μ := γn) (r := f x)
          (f := fun z : Fin n → ℝ => g (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i))).symm
    have h_coup_fg' :
        (∫ (z₁ : Fin n → ℝ), ∫ (z₂ : Fin n → ℝ),
            f z₁ * g (fun i => ρ * z₁ i + Real.sqrt (1 - ρ ^ 2) * z₂ i) ∂γn ∂γn) =
          ∫ (xy : Fin n → ℝ × ℝ), f (fun i => (xy i).1) * g (fun i => (xy i).2) ∂μn := by
      simpa [μn, γn] using h_coup_fg.symm
    have h_rewrite :
        (∫ (x : Fin n → ℝ),
            f x *
              (∫ (z : Fin n → ℝ),
                g (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) ∂γn) ∂γn) =
          ∫ (x : Fin n → ℝ), ∫ (z : Fin n → ℝ),
              f x * g (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) ∂γn ∂γn := by
      simp (config := { failIfUnchanged := false }) [h_inner]
    calc
      (∫ (x : Fin n → ℝ),
          f x *
            (∫ (z : Fin n → ℝ),
              g (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) ∂γn) ∂γn)
          =
        ∫ (x : Fin n → ℝ), ∫ (z : Fin n → ℝ),
            f x * g (fun i => ρ * x i + Real.sqrt (1 - ρ ^ 2) * z i) ∂γn ∂γn := h_rewrite
      _ = ∫ (xy : Fin n → ℝ × ℝ), f (fun i => (xy i).1) * g (fun i => (xy i).2) ∂μn := by
        simpa using h_coup_fg'

  -- Swap invariance of μn.
  let swapXY : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) := fun xy i => Prod.swap (xy i)
  have hswap_meas : Measurable swapXY := by
    apply Measurable.of_eval
    intro i
    exact measurable_swap.comp (measurable_pi_apply i)

  have hbiv_swap : (bivariateGaussian ρ).map Prod.swap = bivariateGaussian ρ := by
    let μ : MeasureTheory.Measure ℝ := ProbabilityTheory.gaussianReal 0 1
    have hρ_sq_le_one : ρ ^ 2 ≤ 1 := by
      have hρ_pos : 0 < ρ := Real.exp_pos _
      have hρ_le_one : ρ ≤ 1 := by
        have : (-t) ≤ 0 := by linarith
        simpa [ρ] using (Real.exp_le_one_iff.2 this)
      nlinarith [hρ_pos, hρ_le_one]
    have hcoupling_meas : Measurable (gaussianCoupling ρ) := by
      exact (gaussianCoupling ρ).measurable
    calc
      (bivariateGaussian ρ).map Prod.swap
          = ((μ.prod μ).map (gaussianCoupling ρ)).map Prod.swap := rfl
      _ = (μ.prod μ).map (Prod.swap ∘ gaussianCoupling ρ) := by
            simpa using (MeasureTheory.Measure.map_map measurable_swap hcoupling_meas)
      _ = (μ.prod μ).map (gaussianCoupling ρ) := by
            simpa using gaussianCoupling_swap_invariant ρ hρ_sq_le_one
      _ = bivariateGaussian ρ := rfl

  have hμn_swap : μn.map swapXY = μn := by
    have h1 :
        μn.map (fun xy i => Prod.swap (xy i)) =
          MeasureTheory.Measure.pi (fun _ : Fin n => (bivariateGaussian ρ).map Prod.swap) := by
      simpa [μn] using
        (MeasureTheory.Measure.pi_map_pi (fun _ : Fin n => measurable_swap.aemeasurable))
    simpa [μn, hbiv_swap] using h1

  have h_swap_integral :
      (∫ (xy : Fin n → ℝ × ℝ), g (fun i => (xy i).1) * f (fun i => (xy i).2) ∂μn)
        =
      (∫ (xy : Fin n → ℝ × ℝ), f (fun i => (xy i).1) * g (fun i => (xy i).2) ∂μn) := by
    -- Replace μn with μn.map swapXY, then pull back.
    have hproj1 : Measurable (fun (xy : Fin n → ℝ × ℝ) (i : Fin n) => (xy i).1) :=
      Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i))
    have hproj2 : Measurable (fun (xy : Fin n → ℝ × ℝ) (i : Fin n) => (xy i).2) :=
      Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i))
    have hintegrand_meas :
        Measurable (fun xy : Fin n → ℝ × ℝ =>
          g (fun i => (xy i).1) * f (fun i => (xy i).2)) :=
      (hg_meas.comp hproj1).mul (hf_meas.comp hproj2)
    have hintegrand_aesm :
        MeasureTheory.AEStronglyMeasurable
          (fun xy : Fin n → ℝ × ℝ => g (fun i => (xy i).1) * f (fun i => (xy i).2))
          (μn.map swapXY) :=
      hintegrand_meas.aestronglyMeasurable
    calc
      (∫ (xy : Fin n → ℝ × ℝ), g (fun i => (xy i).1) * f (fun i => (xy i).2) ∂μn)
          =
        (∫ (xy : Fin n → ℝ × ℝ), g (fun i => (xy i).1) * f (fun i => (xy i).2) ∂(μn.map swapXY)) := by
          simp only [hμn_swap]
      _ = (∫ (xy : Fin n → ℝ × ℝ),
            (fun xy => g (fun i => (xy i).1) * f (fun i => (xy i).2)) (swapXY xy) ∂μn) := by
          rw [MeasureTheory.integral_map hswap_meas.aemeasurable hintegrand_aesm]
      _ = (∫ (xy : Fin n → ℝ × ℝ), f (fun i => (xy i).1) * g (fun i => (xy i).2) ∂μn) := by
          -- swapXY exchanges the coordinates; then commute multiplication
          simp only [swapXY, Prod.swap, mul_comm]

  calc
    gaussianMean n (fun x => ornsteinUhlenbeck' n t f x * g x)
        = ∫ (xy : Fin n → ℝ × ℝ), g (fun i => (xy i).1) * f (fun i => (xy i).2) ∂μn := hLHS
    _ = ∫ (xy : Fin n → ℝ × ℝ), f (fun i => (xy i).1) * g (fun i => (xy i).2) ∂μn := h_swap_integral
    _ = gaussianMean n (fun x => f x * ornsteinUhlenbeck' n t g x) := by
        symm
        exact hRHS

end Gaussian
