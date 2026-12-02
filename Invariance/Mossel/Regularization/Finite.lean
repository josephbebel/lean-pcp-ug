import Invariance.Mossel.CorrelatedSpaces.Basic

/-!
# Finite regularization estimates

This file formalizes the scalar finite-probability estimate behind
Mossel's Lemma 6.10: for a `[0,1]`-valued function on a finite
atom-lower-bounded probability space, replacing a fiber by its maximum raises
the mean by at least `α` times the variance, and replacing it by its minimum
lowers the mean by the same amount.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Ω : Type*}

/-- Weighted variance in the finite setting, as `E[f²] - E[f]²`. -/
def variance [Fintype Ω] (P : FiniteProbabilityMass Ω) (f : Ω → ℝ) : ℝ :=
  P.secondMoment f - P.avg f ^ (2 : ℕ)

theorem avg_const_sub [Fintype Ω] (P : FiniteProbabilityMass Ω)
    (c : ℝ) (f : Ω → ℝ) :
    P.avg (fun ω : Ω => c - f ω) = c - P.avg f := by
  unfold Probability.FiniteProbabilityMass.avg
  calc
    (∑ ω : Ω, P.weight ω * (c - f ω))
        =
      ∑ ω : Ω, (P.weight ω * c - P.weight ω * f ω) := by
        refine Finset.sum_congr rfl ?_
        intro ω _hω
        ring
    _ = ∑ ω : Ω, P.weight ω * c -
        ∑ ω : Ω, P.weight ω * f ω := by
        rw [Finset.sum_sub_distrib]
    _ = c - ∑ ω : Ω, P.weight ω * f ω := by
        rw [← Finset.sum_mul, P.total]
        ring

theorem avg_const_mul [Fintype Ω] (P : FiniteProbabilityMass Ω)
    (c : ℝ) (f : Ω → ℝ) :
    P.avg (fun ω : Ω => c * f ω) = c * P.avg f := by
  unfold Probability.FiniteProbabilityMass.avg
  calc
    (∑ ω : Ω, P.weight ω * (c * f ω))
        = ∑ ω : Ω, c * (P.weight ω * f ω) := by
        refine Finset.sum_congr rfl ?_
        intro ω _hω
        ring
    _ = c * ∑ ω : Ω, P.weight ω * f ω := by
        rw [Finset.mul_sum]

theorem avg_affine [Fintype Ω] (P : FiniteProbabilityMass Ω)
    (a b : ℝ) (f : Ω → ℝ) :
    P.avg (fun ω : Ω => a * f ω + b) = a * P.avg f + b := by
  rw [Probability.FiniteProbabilityMass.avg_add]
  rw [avg_const_mul, Probability.FiniteProbabilityMass.avg_const]

theorem avg_affine_sub [Fintype Ω] (P : FiniteProbabilityMass Ω)
    (a b : ℝ) (f : Ω → ℝ) :
    P.avg (fun ω : Ω => a * f ω - b) = a * P.avg f - b := by
  simpa [sub_eq_add_neg] using avg_affine P a (-b) f

theorem atom_weight_le_one [Fintype Ω] (P : FiniteProbabilityMass Ω)
    (ω : Ω) :
    P.weight ω ≤ 1 := by
  have hle : P.weight ω ≤ ∑ ω' : Ω, P.weight ω' :=
    Finset.single_le_sum
      (fun ω' _hω' => P.nonneg ω')
      (Finset.mem_univ ω)
  rw [P.total] at hle
  exact hle

theorem atomMassAtLeast_le_one [Fintype Ω] {P : FiniteProbabilityMass Ω}
    {α : ℝ} (hα : atomMassAtLeast P α) (ω : Ω) :
    α ≤ 1 :=
  (hα ω).trans (atom_weight_le_one P ω)

/-- Bhatia–Davis inequality on a finite probability space: if `lo ≤ f ≤ hi` pointwise, then
`Var(f) ≤ (E f - lo) * (hi - E f)`. -/
theorem variance_le_range_product [Fintype Ω]
    (P : FiniteProbabilityMass Ω) (f : Ω → ℝ) {lo hi : ℝ}
    (hlo : ∀ ω : Ω, lo ≤ f ω) (hhi : ∀ ω : Ω, f ω ≤ hi) :
    variance P f ≤ (P.avg f - lo) * (hi - P.avg f) := by
  let μ := P.avg f
  have hsq_point :
      ∀ ω : Ω, f ω ^ (2 : ℕ) ≤ (hi + lo) * f ω - lo * hi := by
    intro ω
    have hloω := hlo ω
    have hhiω := hhi ω
    nlinarith
  have hsecond_le :
      P.secondMoment f ≤
        P.avg (fun ω : Ω => (hi + lo) * f ω - lo * hi) := by
    unfold Probability.FiniteProbabilityMass.secondMoment
    exact Probability.FiniteProbabilityMass.avg_le_of_pointwise P hsq_point
  have haff :
      P.avg (fun ω : Ω => (hi + lo) * f ω - lo * hi)
        = (hi + lo) * P.avg f - lo * hi :=
    avg_affine_sub P (hi + lo) (lo * hi) f
  unfold variance
  rw [haff] at hsecond_le
  nlinarith

theorem avg_le_const_of_pointwise [Fintype Ω] (P : FiniteProbabilityMass Ω)
    {f : Ω → ℝ} {c : ℝ} (hf : ∀ ω : Ω, f ω ≤ c) :
    P.avg f ≤ c := by
  have hle : P.avg f ≤ P.avg (fun _ : Ω => c) :=
    Probability.FiniteProbabilityMass.avg_le_of_pointwise P hf
  rw [Probability.FiniteProbabilityMass.avg_const] at hle
  exact hle

/--
Scalar maximum-fiber half of Mossel's Lemma 6.10.

If every atom has mass at least `α`, `f` is `[0,1]`-valued, and `ωmax`
maximizes `f`, then replacing the fiber by this maximum raises the mean by at
least `α Var(f)`.
-/
theorem alpha_mul_variance_le_avg_max_sub
    [Fintype Ω] {P : FiniteProbabilityMass Ω} {α : ℝ}
    (hα_nonneg : 0 ≤ α) (hα : atomMassAtLeast P α)
    (f : Ω → ℝ) (ωmax : Ω)
    (hf0 : ∀ ω : Ω, 0 ≤ f ω)
    (hf1 : ∀ ω : Ω, f ω ≤ 1)
    (hmax : ∀ ω : Ω, f ω ≤ f ωmax) :
    α * variance P f ≤ P.avg (fun ω : Ω => f ωmax - f ω) := by
  let M := f ωmax
  let μ := P.avg f
  have hμ_nonneg : 0 ≤ μ := Probability.FiniteProbabilityMass.avg_nonneg P hf0
  have hμ_le_one : μ ≤ 1 := avg_le_const_of_pointwise P hf1
  have hμ_le_M : μ ≤ M := by
    have hle : P.avg f ≤ P.avg (fun _ : Ω => M) :=
      Probability.FiniteProbabilityMass.avg_le_of_pointwise P hmax
    rw [Probability.FiniteProbabilityMass.avg_const] at hle
    exact hle
  have hα_le_one : α ≤ 1 := atomMassAtLeast_le_one hα ωmax
  have hvar_le :
      variance P f ≤ (μ - 0) * (M - μ) := by
    simpa [μ, M] using
      variance_le_range_product P f hf0 hmax
  have hgap_nonneg : 0 ≤ M - μ := by
    linarith
  have hmain : α * variance P f ≤ M - μ := by
    have hαμ_le_one : α * μ ≤ 1 := by
      calc
        α * μ ≤ α * 1 := by
          exact mul_le_mul_of_nonneg_left hμ_le_one hα_nonneg
        _ = α := by ring
        _ ≤ 1 := hα_le_one
    calc
      α * variance P f ≤ α * ((μ - 0) * (M - μ)) := by
        exact mul_le_mul_of_nonneg_left hvar_le hα_nonneg
      _ = (α * μ) * (M - μ) := by ring
      _ ≤ 1 * (M - μ) := by
        exact mul_le_mul_of_nonneg_right hαμ_le_one hgap_nonneg
      _ = M - μ := by ring
  have havg : P.avg (fun ω : Ω => f ωmax - f ω) = M - μ := by
    simpa [M, μ] using avg_const_sub P (f ωmax) f
  rw [havg]
  exact hmain

/--
Scalar minimum-fiber half of Mossel's Lemma 6.10.

If every atom has mass at least `α`, `f` is `[0,1]`-valued, and `ωmin`
minimizes `f`, then replacing the fiber by this minimum lowers the mean by at
least `α Var(f)`.
-/
theorem alpha_mul_variance_le_avg_sub_min
    [Fintype Ω] {P : FiniteProbabilityMass Ω} {α : ℝ}
    (hα_nonneg : 0 ≤ α) (hα : atomMassAtLeast P α)
    (f : Ω → ℝ) (ωmin : Ω)
    (hf0 : ∀ ω : Ω, 0 ≤ f ω)
    (hf1 : ∀ ω : Ω, f ω ≤ 1)
    (hmin : ∀ ω : Ω, f ωmin ≤ f ω) :
    α * variance P f ≤ P.avg (fun ω : Ω => f ω - f ωmin) := by
  let m := f ωmin
  let μ := P.avg f
  have hμ_nonneg : 0 ≤ μ := Probability.FiniteProbabilityMass.avg_nonneg P hf0
  have hμ_le_one : μ ≤ 1 := avg_le_const_of_pointwise P hf1
  have hm_le_μ : m ≤ μ := by
    have hle : P.avg (fun _ : Ω => m) ≤ P.avg f :=
      Probability.FiniteProbabilityMass.avg_le_of_pointwise P hmin
    rw [Probability.FiniteProbabilityMass.avg_const] at hle
    exact hle
  have hα_le_one : α ≤ 1 := atomMassAtLeast_le_one hα ωmin
  have hvar_le :
      variance P f ≤ (μ - m) * (1 - μ) := by
    simpa [μ, m] using
      variance_le_range_product P f hmin hf1
  have hgap_nonneg : 0 ≤ μ - m := by
    linarith
  have hmain : α * variance P f ≤ μ - m := by
    have hone_sub_nonneg : 0 ≤ 1 - μ := by
      linarith
    have hone_sub_le_one : 1 - μ ≤ 1 := by
      linarith
    have hα_one_sub_le_one : α * (1 - μ) ≤ 1 := by
      calc
        α * (1 - μ) ≤ α * 1 := by
          exact mul_le_mul_of_nonneg_left hone_sub_le_one hα_nonneg
        _ = α := by ring
        _ ≤ 1 := hα_le_one
    calc
      α * variance P f ≤ α * ((μ - m) * (1 - μ)) := by
        exact mul_le_mul_of_nonneg_left hvar_le hα_nonneg
      _ = (α * (1 - μ)) * (μ - m) := by ring
      _ ≤ 1 * (μ - m) := by
        exact mul_le_mul_of_nonneg_right hα_one_sub_le_one hgap_nonneg
      _ = μ - m := by ring
  have havg : P.avg (fun ω : Ω => f ω - f ωmin) = μ - m := by
    simpa [m, μ] using Probability.FiniteProbabilityMass.avg_sub_const P f (f ωmin)
  rw [havg]
  exact hmain

theorem avg_max_sub_ge_of_variance_ge
    [Fintype Ω] {P : FiniteProbabilityMass Ω} {α τ : ℝ}
    (hα_nonneg : 0 ≤ α) (hα : atomMassAtLeast P α)
    {f : Ω → ℝ} {ωmax : Ω}
    (hf0 : ∀ ω : Ω, 0 ≤ f ω)
    (hf1 : ∀ ω : Ω, f ω ≤ 1)
    (hmax : ∀ ω : Ω, f ω ≤ f ωmax)
    (hvar : τ ≤ variance P f) :
    α * τ ≤ P.avg (fun ω : Ω => f ωmax - f ω) := by
  exact (mul_le_mul_of_nonneg_left hvar hα_nonneg).trans
    (alpha_mul_variance_le_avg_max_sub hα_nonneg hα f ωmax hf0 hf1 hmax)

theorem avg_sub_min_ge_of_variance_ge
    [Fintype Ω] {P : FiniteProbabilityMass Ω} {α τ : ℝ}
    (hα_nonneg : 0 ≤ α) (hα : atomMassAtLeast P α)
    {f : Ω → ℝ} {ωmin : Ω}
    (hf0 : ∀ ω : Ω, 0 ≤ f ω)
    (hf1 : ∀ ω : Ω, f ω ≤ 1)
    (hmin : ∀ ω : Ω, f ωmin ≤ f ω)
    (hvar : τ ≤ variance P f) :
    α * τ ≤ P.avg (fun ω : Ω => f ω - f ωmin) := by
  exact (mul_le_mul_of_nonneg_left hvar hα_nonneg).trans
    (alpha_mul_variance_le_avg_sub_min hα_nonneg hα f ωmin hf0 hf1 hmin)

end FiniteProbabilityMass

end

end Invariance.Mossel
