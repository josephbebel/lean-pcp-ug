import Gaussian.RobustBorell.Poincare.HermiteData
import Gaussian.Hermite.Expansion.CoefficientBound

/-!
# Paper-faithful set-level Poincare starting point (borell.tex)

This file is the dedicated entry point for finishing `borell.tex` Section 6 via the
paper's GMT/per-level Poincare route, avoiding the older boundary-functional proxy plumbing.

The key analytic input is Lemma `lem:2-funcs-poincare` from `borell.tex`, which already exists in
this repository as `Gaussian.poincare_gradient_correlated` (proved by Hermite analysis).

The remaining GMT work (tracked in `borelltodo.md` under S6-SD-1) is to apply this lemma to
smooth approximations of indicator functions of strict superlevel sets and pass to BV/finite
perimeter limits, producing the per-level boundary-normal energy inequality used in the paper.
-/

namespace Gaussian

open RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

local notation3 "Rn(" n ")" => (Fin n → ℝ)

noncomputable section

/-!
## Lemma 2-funcs-poincare (paper statement)

We restate `Gaussian.poincare_gradient_correlated` in the exact algebraic shape used in `borell.tex`.
-/

theorem twoFuncsPoincare
    (v w : Rn(n) → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (hvData : HermitePoincareData n v)
    (hwData : HermitePoincareData n w) :
    let a : Rn(n) := (1 / 2 : ℝ) • (expectedGradient v + expectedGradient w)
    let lin (u : Rn(n) → ℝ) : Rn(n) → ℝ :=
      fun x => u x - (∑ i : Fin n, x i * a i) - expectedValue (n := n) u
    expectedValue (n := n) (fun x => (lin v x) ^ 2) +
      expectedValue (n := n) (fun x => (lin w x) ^ 2) ≤
      (1 / (2 * (1 - ρ))) *
        gaussianExpectation ρ (fun x y => ∑ i, (gradient' v x i - gradient' w y i) ^ 2) := by
  -- This is exactly `poincare_gradient_correlated`, but we expose it under a paper-aligned name.
  simpa using
    (poincare_gradient_correlated (n := n) (v := v) (w := w) (ρ := ρ) (hρ := hρ)
      (hv_L2 := hvData.memLp) (hw_L2 := hwData.memLp)
      (hgradv_L2 := hvData.gradMemLp) (hgradw_L2 := hwData.gradMemLp)
      (hv_deg1 := hvData.deg1) (hw_deg1 := hwData.deg1)
      (hv_gradCoeff := hvData.gradCoeff) (hw_gradCoeff := hwData.gradCoeff))

theorem oneFuncPoincare
    (v : Rn(n) → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (hvData : HermitePoincareData n v) :
    let a : Rn(n) := expectedGradient v
    let lin : Rn(n) → ℝ :=
      fun x => v x - (∑ i : Fin n, x i * a i) - expectedValue (n := n) v
    expectedValue (n := n) (fun x => (lin x) ^ 2) ≤
      (1 / (4 * (1 - ρ))) *
        gaussianExpectation ρ (fun x y => ∑ i, (gradient' v x i - gradient' v y i) ^ 2) := by
  classical
  -- Apply the two-function lemma with `w = v`, then simplify.
  have h2 :=
    twoFuncsPoincare (n := n) (v := v) (w := v) (ρ := ρ) (hρ := hρ)
      (hvData := hvData) (hwData := hvData)
  -- Unfold the `let`s and simplify the average slope:
  -- `(1/2) • (E∇v + E∇v) = E∇v`.
  dsimp at h2
  have hhalf :
      ∀ i : Fin n,
        (expectedGradient (n := n) v i + expectedGradient (n := n) v i) * (2⁻¹ : ℝ) =
          expectedGradient (n := n) v i := by
    intro i
    -- `((a+a) * 2⁻¹) = a`.
    ring
  have h2' :
      2 *
          expectedValue (n := n)
            (fun x : Rn(n) =>
              (v x - (∑ i : Fin n, x i * (expectedGradient (n := n) v i)) -
                    expectedValue (n := n) v) ^ 2) ≤
        (1 / (2 * (1 - ρ))) *
          gaussianExpectation ρ (fun x y => ∑ i, (gradient' v x i - gradient' v y i) ^ 2) := by
    -- Turn `L + L` into `2 * L`, and simplify the linear part.
    -- Keep `simp`-only rewriting here; no `simpa using` with a complex term.
    -- The `simp` normalization is important for downstream GMT limits.
    simpa [two_mul, hhalf, sub_eq_add_neg, add_assoc, add_comm, add_left_comm, mul_assoc,
      mul_left_comm, mul_comm] using h2
  have hfinal :
      expectedValue (n := n)
          (fun x : Rn(n) =>
            (v x - (∑ i : Fin n, x i * (expectedGradient (n := n) v i)) -
                  expectedValue (n := n) v) ^ 2) ≤
        (1 / (4 * (1 - ρ))) *
          gaussianExpectation ρ (fun x y => ∑ i, (gradient' v x i - gradient' v y i) ^ 2) := by
    -- Multiply both sides of `h2'` by `1/2` on the left to divide by `2`.
    set L : ℝ :=
      expectedValue (n := n)
        (fun x : Rn(n) =>
          (v x - (∑ i : Fin n, x i * (expectedGradient (n := n) v i)) -
                expectedValue (n := n) v) ^ 2)
    set E : ℝ :=
      gaussianExpectation ρ (fun x y => ∑ i, (gradient' v x i - gradient' v y i) ^ 2)
    have hscale :
        (1 / (2 : ℝ)) * (2 * L) ≤ (1 / (2 : ℝ)) * ((1 / (2 * (1 - ρ))) * E) := by
      have hnonneg : 0 ≤ (1 / (2 : ℝ)) := by norm_num
      simpa [L, E] using (mul_le_mul_of_nonneg_left h2' hnonneg)
    -- Simplify the scaled inequality.
    -- Left: `(1/2) * (2 * L) = L`.
    have htmp0 :
        L ≤ (1 - ρ)⁻¹ * (2⁻¹ * (2⁻¹ * E)) := by
      simpa [L, E, mul_assoc, mul_left_comm, mul_comm] using hscale
    have htwo : (2⁻¹ : ℝ) * (2⁻¹ : ℝ) = (4⁻¹ : ℝ) := by
      norm_num
    have htmp :
        L ≤ (1 - ρ)⁻¹ * (4⁻¹ * E) := by
      -- consolidate the constants `2⁻¹ * 2⁻¹ = 4⁻¹` and reassociate
      have hmul : (2⁻¹ : ℝ) * (2⁻¹ * E) = (4⁻¹ : ℝ) * E := by
        calc
          (2⁻¹ : ℝ) * (2⁻¹ * E) = ((2⁻¹ : ℝ) * (2⁻¹ : ℝ)) * E := by ring
          _ = (4⁻¹ : ℝ) * E := by simp [htwo]
      have hmul' :
          (1 - ρ)⁻¹ * (2⁻¹ * (2⁻¹ * E)) = (1 - ρ)⁻¹ * (4⁻¹ * E) := by
        simp [hmul]
      simpa [hmul'] using htmp0
    -- Convert to the paper-facing coefficient `1 / (4 * (1 - ρ))`.
    simpa [L, E, mul_assoc, mul_left_comm, mul_comm] using htmp
  -- Conclude: the target `lin` is exactly the displayed expression above.
  simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm, mul_assoc, mul_left_comm, mul_comm] using
    hfinal

end

end Gaussian
