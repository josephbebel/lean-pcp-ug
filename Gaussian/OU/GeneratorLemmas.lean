import Gaussian.Isoperimetry.Bobkov.FunctionalInequality
import Gaussian.Calculus.Gradient.Bridge
open Finset

namespace Gaussian

open BigOperators Real _root_.MeasureTheory ProbabilityTheory
open Classical

noncomputable section

/-!
# Elementary properties of the Ornstein–Uhlenbeck generator

Lemmas about the Ornstein–Uhlenbeck generator `ouGenerator`:
- it agrees with the generator `ouGeneratorEuc` on the Euclidean model `GaussianSpaceEuc`;
- it vanishes on constant functions;
- for `C²` `h`, it is unchanged by subtracting a constant and commutes with multiplication by a
  constant.
-/

namespace BakryLedouxFSubsolution

variable {n : ℕ} (f : (Fin n → ℝ) → ℝ)

/-- The coordinate generator `ouGenerator g x` equals `ouGeneratorEuc` for the lifted function. -/
lemma ouGenerator_eq_ouGeneratorEuc (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    ouGenerator g x =
      ouGeneratorEuc (fun y : GaussianSpaceEuc n => g y.ofLp) (WithLp.toLp 2 x) := by
  simp only [ouGeneratorEuc, ouGenerator]

/-- The Ornstein–Uhlenbeck generator vanishes on constant functions: the Hessian and the gradient
of a constant are `0`. -/
lemma ouGenerator_const (c : ℝ) (x : Fin n → ℝ) :
    ouGenerator (fun _ : Fin n → ℝ => c) x = 0 := by
  simp only [ouGenerator]
  -- gradient' of constant is 0
  have h_grad : ∀ i, gradient' (fun _ : Fin n → ℝ => c) x i = 0 := fun i =>
    gradient'_const c x i
  -- iteratedFDeriv 2 of constant is 0, since constant function has zero second derivative
  have h_hess : ∀ v, iteratedFDeriv ℝ 2 (fun _ : Fin n → ℝ => c) x v = 0 := fun v => by
    rw [iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0)]
    rfl
  simp only [h_grad, h_hess, sub_zero, mul_zero, Finset.sum_const_zero]

/-- For `C²` `h` and a constant `c`, `L(h - c) = L h`. -/
lemma ouGenerator_sub_const (h : (Fin n → ℝ) → ℝ) (c : ℝ) (x : Fin n → ℝ)
    (hh : ContDiff ℝ 2 h) :
    ouGenerator (fun y => h y - c) x = ouGenerator h x := by
  simp only [ouGenerator]
  -- gradient' of (h - c) equals gradient' of h (fderiv of constant is 0)
  have h_grad : ∀ y j, gradient' (fun z => h z - c) y j = gradient' h y j := fun y j => by
    simp only [gradient']
    -- fderiv of (f - c) = fderiv of f by fderiv_sub_const
    have : fderiv ℝ ((fun z => h z - c) ∘ fun t => Function.update y j t) (y j) =
           fderiv ℝ ((fun z => h z) ∘ fun t => Function.update y j t) (y j) := by
      simp only [Function.comp_def]
      exact fderiv_sub_const c
    simp only [Function.comp_def] at this ⊢
    rw [this]
  -- iteratedFDeriv 2 of (h - c) equals iteratedFDeriv 2 of h
  have h_hess : ∀ j, iteratedFDeriv ℝ 2 (fun y => h y - c) x ![Pi.single j 1, Pi.single j 1] =
      iteratedFDeriv ℝ 2 h x ![Pi.single j 1, Pi.single j 1] := fun j => by
    have h_eq : (fun y => h y - c) = (fun y => h y + (-c)) := by ext y; ring
    rw [h_eq]
    have hh_at : ContDiffAt ℝ 2 h x := hh.contDiffAt
    have hconst_at : ContDiffAt ℝ 2 (fun _ : Fin n → ℝ => (-c : ℝ)) x := contDiff_const.contDiffAt
    have h_add := fun_iteratedFDeriv_add_apply hh_at hconst_at
    rw [h_add]
    -- iteratedFDeriv 2 const = 0
    have h_const_zero : (iteratedFDeriv ℝ 2 (fun _ : Fin n → ℝ => (-c : ℝ))) = 0 :=
      iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0) (-c)
    simp only [h_const_zero, Pi.zero_apply, add_zero]
  congr 1
  ext j
  rw [h_hess j, h_grad x j]

/-- For `C²` `h` and a constant `c`, `L(c · h) = c · L h`. -/
lemma ouGenerator_const_smul {n : ℕ} (c : ℝ) (h : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hh : ContDiff ℝ 2 h) :
    ouGenerator (fun y => c * h y) x = c * ouGenerator h x := by
  simp only [ouGenerator]
  -- The gradient and the Hessian are linear under scalar multiplication
  have h_grad : ∀ y j, gradient' (fun z => c * h z) y j = c * gradient' h y j := by
    intro y k
    simp only [gradient']
    let line := fun t : ℝ => Function.update y k t
    have h_eq : (fun z => c * h z) ∘ line = fun t => c * ((h ∘ line) t) := rfl
    show (fderiv ℝ ((fun z => c * h z) ∘ line) (y k)) 1 = c * (fderiv ℝ (h ∘ line) (y k)) 1
    rw [h_eq]
    -- `fderiv_const_mul`
    have h_comp_diff : DifferentiableAt ℝ (h ∘ line) (y k) := by
      apply DifferentiableAt.comp
      · exact (hh.differentiable (by decide)).differentiableAt
      · exact (hasFDerivAt_update y (y k)).differentiableAt
    rw [fderiv_const_mul h_comp_diff]
    simp only [FunLike.coe_smul, Pi.smul_apply, fderiv_eq_smul_deriv, smul_eq_mul,
      one_mul]
  have h_hess : ∀ j, iteratedFDeriv ℝ 2 (fun y => c * h y) x ![Pi.single j 1, Pi.single j 1] =
      c * iteratedFDeriv ℝ 2 h x ![Pi.single j 1, Pi.single j 1] := by
    intro j
    -- `iteratedFDeriv_const_smul_apply'`
    have hf_at : ContDiffAt ℝ 2 h x := hh.contDiffAt
    have h_fun_eq : (fun y => c * h y) = (fun y => c • h y) := by ext y; simp only [smul_eq_mul]
    have h_eq := iteratedFDeriv_const_smul_apply' (a := c) (i := 2) hf_at
    calc iteratedFDeriv ℝ 2 (fun y => c * h y) x ![Pi.single j 1, Pi.single j 1]
        = iteratedFDeriv ℝ 2 (fun y => c • h y) x ![Pi.single j 1, Pi.single j 1] := by rw [h_fun_eq]
      _ = (c • iteratedFDeriv ℝ 2 h x) ![Pi.single j 1, Pi.single j 1] := by rw [h_eq]
      _ = c * (iteratedFDeriv ℝ 2 h x) ![Pi.single j 1, Pi.single j 1] := by
          simp only [smul_apply, smul_eq_mul]
  conv_lhs =>
    arg 2; ext j
    rw [h_hess j, h_grad x j]
  -- `∑ⱼ (c · hess - xⱼ · (c · grad)) = c · ∑ⱼ (hess - xⱼ · grad)`
  conv_rhs => rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  ring

end BakryLedouxFSubsolution

end

end Gaussian
