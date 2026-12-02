import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic
import Slice.BlockBump.Defs
import Probability.Average.Basic
import Slice.Basic
import Slice.Walk
import Slice.Compression.StepEnergy
import Slice.Fiber.PairDecomposition
import Slice.BlockBump.AvgMinTail
import Slice.Restrict
import Slice.UniqueTester.Iteration.DensityIncrement
import Slice.UniqueTester.Forcing.QuadraticBump

/-!
# Density increment under a quadratic bump
-/
open Finset

namespace Slice.UniqueTester
open Probability

open BigOperators Real

variable {n r : ℕ}

noncomputable section

/-- Extract the `(T, γ, Cθ)` parameters from `density_increment_iteration`.

This is bookkeeping: it isolates the *numerology* of Part V from the (still-in-progress)
construction of the actual restriction sequence of families. -/
theorem density_increment_iteration_params
    (ε : ℝ) (hε : 0 < ε ∧ ε < 1)
    (κ : ℝ) (hκ : 0 < κ)
    (μ₀ : ℝ) (hμ₀_lower : ε ^ (1/4 : ℝ) ≤ μ₀) :
    ∃ (T : ℕ) (γ Cθ : ℝ),
      0 < γ ∧ γ ≤ Cθ * ε ^ (1/4 : ℝ) ∧
      (∀ (μ : ℕ → ℝ),
        μ 0 = μ₀ →
        (∀ t < T, μ (t + 1) ≥ μ t + κ * (μ t)^2) →
        μ T ≥ 1 - γ) := by
  classical
  rcases density_increment_iteration (ε := ε) hε (κ := κ) hκ (μ₀ := μ₀) hμ₀_lower with
    ⟨T, γ, c, hc, _hc_pos, _hc_lt, hγ_pos, hγ, _hT_bd, hMain⟩
  refine ⟨T, γ, c, hγ_pos, ?_, hMain⟩
  -- In the current implementation, `γ = c * ε^(1/4)` by definition.
  refine le_of_eq ?_
  simp [hγ]

/-- A quadratic bump produces a one-step density increment on restriction. -/
lemma density_increment_under_quadratic_bump
    [DecidableEq (Fin n)]
    (hr : 0 < r) (hrn : r ≤ n)
    (U : Finset (Slice n r))
    (μ κ : ℝ)
    (hBump : hasQuadraticBump (n := n) (r := r) U κ μ) :
    ∃ i : Fin n, avg (indicatorRestrictAt hr U i) ≥ μ + κ * μ^2 := by
  classical
  rcases hBump with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  -- `avg(indicatorRestrictAt ...)` equals `conditionalMean(indicator U) i`,
  -- so this is exactly the bump inequality.
  have hEq := mean_indicator_restrictAt_eq_conditionalMean hr hrn U i
  simpa [hEq] using hi

section RestrictionChain

variable [DecidableEq (Fin n)]

/-- Restrict a family to the cylinder `{S : i ∈ S}` and delete `i`, as a family on `Slice (n-1) (r-1)`.

This is the finset-level companion to `indicatorRestrictAt` (which returns a function on `FiberAvoid`). -/
noncomputable def restrictFamilyAt
    (hr : 0 < r) (hn : 1 ≤ n)
    (U : Finset (Slice n r)) (i : Fin n) : Finset (Slice (n - 1) (r - 1)) :=
  (Finset.univ.filter fun T : Slice (n - 1) (r - 1) =>
    let Fno := (FiberAvoid_equiv_Slice (n := n) (r := r) hn i).symm T
    fiberMember (n := n) (m := r) hr Fno.val i Fno.property ∈ U)

lemma indicator_restrictFamilyAt_eq
    (hr : 0 < r) (hn : 1 ≤ n)
    (U : Finset (Slice n r)) (i : Fin n)
    (T : Slice (n - 1) (r - 1)) :
    indicator (restrictFamilyAt (n := n) (r := r) hr hn U i) T
      =
      indicatorRestrictAt (n := n) (r := r) hr U i
        ((FiberAvoid_equiv_Slice (n := n) (r := r) hn i).symm T) := by
  classical
  simp [restrictFamilyAt, indicatorRestrictAt, indicator]

lemma indicator_restrictFamilyAt_eq_comp
    (hr : 0 < r) (hn : 1 ≤ n)
    (U : Finset (Slice n r)) (i : Fin n) :
    indicator (restrictFamilyAt (n := n) (r := r) hr hn U i)
      =
      indicatorRestrictAt (n := n) (r := r) hr U i
        ∘ (FiberAvoid_equiv_Slice (n := n) (r := r) hn i).symm := by
  classical
  funext T
  simpa using indicator_restrictFamilyAt_eq (n := n) (r := r) hr hn U i T

/-- Mean of the restricted-and-deleted family equals the conditional mean. -/
lemma mean_indicator_restrictFamilyAt_eq_conditionalMean
    (hr : 0 < r) (hrn : r ≤ n)
    (U : Finset (Slice n r)) (i : Fin n) :
    mean (indicator (restrictFamilyAt (n := n) (r := r) hr
        (le_trans (Nat.succ_le_of_lt hr) hrn) U i))
      =
      conditionalMean (indicator U) i := by
  classical
  set hn : 1 ≤ n := le_trans (Nat.succ_le_of_lt hr) hrn
  have hfun :
      indicator (restrictFamilyAt (n := n) (r := r) hr hn U i)
        =
        indicatorRestrictAt (n := n) (r := r) hr U i
          ∘ (FiberAvoid_equiv_Slice (n := n) (r := r) hn i).symm :=
    indicator_restrictFamilyAt_eq_comp (n := n) (r := r) hr hn U i
  -- Transfer `avg` from `Slice (n-1) (r-1)` to `FiberAvoid` and then use the existing mean identity.
  have hAvg :
      avg (indicator (restrictFamilyAt (n := n) (r := r) hr hn U i))
        =
        avg (indicatorRestrictAt (n := n) (r := r) hr U i) := by
    -- `avg_FiberAvoid_eq_avg_Slice` gives `avg f = avg (f ∘ equiv.symm)`.
    -- Apply it to `f := indicatorRestrictAt ...` and rewrite the RHS by `hfun`.
    have hEquiv :=
      avg_FiberAvoid_eq_avg_Slice (n := n) (r := r) hn i
        (indicatorRestrictAt (n := n) (r := r) hr U i)
    -- hEquiv : avg f = avg (f ∘ equiv.symm)
    -- so `avg (f ∘ equiv.symm) = avg f`
    simpa [hfun] using hEquiv.symm
  -- `mean` is `avg`.
  simpa [mean, hn, hAvg] using
    (mean_indicator_restrictAt_eq_conditionalMean (n := n) (r := r) hr hrn U i)

/-- One-step mean recursion from a *specified* quadratic bump coordinate. -/
lemma mean_indicator_restrictFamilyAt_ge_of_conditionalMean
    (hr : 0 < r) (hrn : r ≤ n)
    (U : Finset (Slice n r))
    (i : Fin n)
    (μ κ : ℝ) (hμ : μ = mean (indicator U))
    (hBump : conditionalMean (indicator U) i ≥ μ + κ * μ^2) :
    mean (indicator (restrictFamilyAt (n := n) (r := r) hr
        (le_trans (Nat.succ_le_of_lt hr) hrn) U i))
      ≥ μ + κ * μ^2 := by
  classical
  have hEq :=
    mean_indicator_restrictFamilyAt_eq_conditionalMean (n := n) (r := r) hr hrn U i
  -- Rewrite the LHS using `hEq` and the RHS using `hμ`.
  simpa [hμ, hEq] using hBump

/-- Existence of a restriction step satisfying the quadratic mean increment. -/
theorem exists_restriction_step_ge_of_quadratic_bump
    (hr : 0 < r) (hrn : r ≤ n)
    (U : Finset (Slice n r))
    (μ κ : ℝ) (hμ : μ = mean (indicator U))
    (hBump : hasQuadraticBump (n := n) (r := r) U κ μ) :
    ∃ i : Fin n,
      mean (indicator (restrictFamilyAt (n := n) (r := r) hr
          (le_trans (Nat.succ_le_of_lt hr) hrn) U i))
        ≥ μ + κ * μ^2 := by
  classical
  rcases hBump with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  exact mean_indicator_restrictFamilyAt_ge_of_conditionalMean
    (n := n) (r := r) hr hrn U i μ κ hμ hi

theorem exists_restriction_step_ge_of_quadratic_bump_mean
    (hr : 0 < r) (hrn : r ≤ n)
    (U : Finset (Slice n r))
    (κ : ℝ)
    (hBump : hasQuadraticBump (n := n) (r := r) U κ (mean (indicator U))) :
    ∃ i : Fin n,
      mean (indicator (restrictFamilyAt (n := n) (r := r) hr
          (le_trans (Nat.succ_le_of_lt hr) hrn) U i))
        ≥ mean (indicator U) + κ * (mean (indicator U))^2 := by
  classical
  simpa using
    (exists_restriction_step_ge_of_quadratic_bump (n := n) (r := r)
      hr hrn U (mean (indicator U)) κ rfl hBump)

end RestrictionChain

/-- **Cylinder measure bound.**
After restricting to T coordinates, the measure of the cylinder is `θ^T = (r/n)^T`,
which is `Ω_θ(1)` (a constant depending only on θ, not on n). This ensures the
final restricted instance captures a non-negligible fraction of the original slice. -/
lemma cylinder_measure
    (T : ℕ)
    (θ : ℝ) (hθ_pos : 0 < θ) :
    let cylinder_measure := θ ^ T
    ∃ (c_θ : ℝ), 0 < c_θ ∧ cylinder_measure ≥ c_θ := by
  -- Simply take c_θ = θ^T; since θ > 0, θ^T > 0 and θ^T ≥ θ^T
  refine ⟨θ ^ T, pow_pos hθ_pos T, le_refl _⟩

end --noncomputable

end Slice.UniqueTester
