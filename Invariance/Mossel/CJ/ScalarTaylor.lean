import Invariance.Mossel.SmoothedTruncation.ExplicitZeta
import Invariance.Mossel.MIST.Recursive.ProductInfluence
import UniqueGames.LongCodeMOO.Zeta.Gluing
import Boolean.Polynomial.LindebergSwap

/-!
# Scalar Taylor remainder for the smoothed truncation `ζ`

This file supplies an analytic ingredient for Theorems 4.1 and 4.2 of Mossel, *Gaussian bounds
for noise correlation of functions*. The explicit one-dimensional smoothing used to approximate
the truncation functional `ζ = trunc` has a uniform third-derivative bound; the results below
turn that bound into the one-coordinate Taylor remainder estimate, in the ordered-triple form
`∑_{a,b,c} E |inc_a inc_b inc_c|` used in the proof of Theorem 4.1.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

/-- The degree-two Taylor term for a scalar smooth function on one vector coordinate. -/
def scalarTaylor2Term {k : ℕ} (ψ : ℝ → ℝ)
    (base inc : Fin k → ℝ) (j : Fin k) : ℝ :=
  ψ (base j) + deriv ψ (base j) * inc j +
    iteratedDeriv 2 ψ (base j) * (inc j) ^ (2 : ℕ) / 2

/-- Sum of coordinatewise degree-two Taylor terms. -/
def scalarTaylor2Sum {k : ℕ} (ψ : ℝ → ℝ)
    (base inc : Fin k → ℝ) : ℝ :=
  ∑ j : Fin k, scalarTaylor2Term ψ base inc j

theorem third_deriv_bound_nonneg {ψ : ℝ → ℝ} {M : ℝ}
    (hM : ∀ x : ℝ, |iteratedDeriv 3 ψ x| ≤ M) :
    0 ≤ M :=
  (abs_nonneg (iteratedDeriv 3 ψ 0)).trans (hM 0)

/--
Pointwise coordinatewise Taylor remainder for a vector sum of scalar smooth
functions.
-/
theorem abs_sum_smooth_add_sub_scalarTaylor2Sum_le_diagonal
    {k : ℕ} {ψ : ℝ → ℝ} {M : ℝ}
    (hψ : ContDiff ℝ 3 ψ)
    (hM : ∀ x : ℝ, |iteratedDeriv 3 ψ x| ≤ M)
    (base inc : Fin k → ℝ) :
    |(∑ j : Fin k, ψ (base j + inc j)) -
        scalarTaylor2Sum ψ base inc|
      ≤ M / 6 * ∑ j : Fin k, |inc j| ^ (3 : ℕ) := by
  unfold scalarTaylor2Sum
  calc
    |(∑ j : Fin k, ψ (base j + inc j)) -
        ∑ j : Fin k, scalarTaylor2Term ψ base inc j|
        =
      |∑ j : Fin k, (ψ (base j + inc j) -
        scalarTaylor2Term ψ base inc j)| := by
        rw [Finset.sum_sub_distrib]
    _ ≤ ∑ j : Fin k,
          |ψ (base j + inc j) - scalarTaylor2Term ψ base inc j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin k, M / 6 * |inc j| ^ (3 : ℕ) := by
        refine Finset.sum_le_sum ?_
        intro j _hj
        have h :=
          Boolean.Lindeberg.taylor_remainder_pointwise_bound
            hψ M hM (base j) 1 (inc j)
        simpa [scalarTaylor2Term] using h
    _ = M / 6 * ∑ j : Fin k, |inc j| ^ (3 : ℕ) := by
        rw [Finset.mul_sum]

/--
The diagonal cubic sum is bounded by the ordered triple absolute product sum. This puts the
Taylor remainder in the shape used in the proof of Theorem 4.1 of Mossel.
-/
theorem sum_abs_cube_le_orderedTriple_abs {k : ℕ} (v : Fin k → ℝ) :
    (∑ j : Fin k, |v j| ^ (3 : ℕ))
      ≤ ∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k, |v a * v b * v c| := by
  refine Finset.sum_le_sum ?_
  intro j _hj
  have hdiag : |v j| ^ (3 : ℕ) = |v j * v j * v j| := by
    rw [abs_mul, abs_mul]
    ring
  have hc_nonneg :
      ∀ c ∈ (Finset.univ : Finset (Fin k)), 0 ≤ |v j * v j * v c| := by
    intro c _hc
    exact abs_nonneg _
  have hc :
      |v j * v j * v j|
        ≤ ∑ c : Fin k, |v j * v j * v c| := by
    simpa using
      Finset.single_le_sum hc_nonneg (Finset.mem_univ j)
  have hb_nonneg :
      ∀ b ∈ (Finset.univ : Finset (Fin k)),
        0 ≤ ∑ c : Fin k, |v j * v b * v c| := by
    intro b _hb
    exact Finset.sum_nonneg fun c _hc => abs_nonneg _
  have hb :
      (∑ c : Fin k, |v j * v j * v c|)
        ≤ ∑ b : Fin k, ∑ c : Fin k, |v j * v b * v c| := by
    simpa using
      Finset.single_le_sum hb_nonneg (Finset.mem_univ j)
  exact (le_of_eq hdiag).trans (hc.trans hb)

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

/--
Finite weighted expectation version of the scalar Taylor remainder, bounded by the diagonal
cubic moments `∑_j E |inc_j|^3`.
-/
theorem abs_avg_smoothSum_add_sub_avg_scalarTaylor_le_diagonal
    (mu : FiniteProbabilityMass Ω) {k : ℕ} {ψ : ℝ → ℝ} {M : ℝ}
    (hψ : ContDiff ℝ 3 ψ)
    (hM : ∀ x : ℝ, |iteratedDeriv 3 ψ x| ≤ M)
    (base inc : Ω → Fin k → ℝ) :
    |mu.avg (fun ω : Ω => ∑ j : Fin k, ψ (base ω j + inc ω j)) -
        mu.avg (fun ω : Ω => scalarTaylor2Sum ψ (base ω) (inc ω))|
      ≤ M / 6 * ∑ j : Fin k, mu.avg (fun ω : Ω => |inc ω j| ^ (3 : ℕ)) := by
  calc
    |mu.avg (fun ω : Ω => ∑ j : Fin k, ψ (base ω j + inc ω j)) -
        mu.avg (fun ω : Ω => scalarTaylor2Sum ψ (base ω) (inc ω))|
        =
      |mu.avg (fun ω : Ω =>
        (∑ j : Fin k, ψ (base ω j + inc ω j)) -
          scalarTaylor2Sum ψ (base ω) (inc ω))| := by
        rw [avg_sub]
    _ ≤ mu.avg (fun ω : Ω =>
          |(∑ j : Fin k, ψ (base ω j + inc ω j)) -
            scalarTaylor2Sum ψ (base ω) (inc ω)|) :=
        abs_avg_le_avg_abs mu _
    _ ≤ mu.avg (fun ω : Ω =>
          M / 6 * ∑ j : Fin k, |inc ω j| ^ (3 : ℕ)) := by
        exact mu.avg_le_of_pointwise fun ω =>
          abs_sum_smooth_add_sub_scalarTaylor2Sum_le_diagonal hψ hM
            (base ω) (inc ω)
    _ = M / 6 * mu.avg (fun ω : Ω =>
          ∑ j : Fin k, |inc ω j| ^ (3 : ℕ)) := by
        rw [avg_const_mul]
    _ = M / 6 * ∑ j : Fin k,
          mu.avg (fun ω : Ω => |inc ω j| ^ (3 : ℕ)) := by
        congr 1
        exact Invariance.Mossel.FiniteProbabilityMass.avg_sum mu
          (fun j : Fin k => fun ω : Ω => |inc ω j| ^ (3 : ℕ))

/--
The expected diagonal cubic sum is bounded by the sum of ordered triple absolute moments.
-/
theorem sum_avg_abs_cube_le_orderedTriple_avg_abs
    (mu : FiniteProbabilityMass Ω) {k : ℕ} (inc : Ω → Fin k → ℝ) :
    (∑ j : Fin k, mu.avg (fun ω : Ω => |inc ω j| ^ (3 : ℕ)))
      ≤ ∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
          mu.avg (fun ω : Ω => |inc ω a * inc ω b * inc ω c|) := by
  refine Finset.sum_le_sum ?_
  intro j _hj
  have hpoint :
      ∀ ω : Ω,
        |inc ω j| ^ (3 : ℕ)
          ≤ ∑ b : Fin k, ∑ c : Fin k,
              |inc ω j * inc ω b * inc ω c| := by
    intro ω
    have hdiag : |inc ω j| ^ (3 : ℕ) = |inc ω j * inc ω j * inc ω j| := by
      rw [abs_mul, abs_mul]
      ring
    have hc_nonneg :
        ∀ c ∈ (Finset.univ : Finset (Fin k)),
          0 ≤ |inc ω j * inc ω j * inc ω c| := by
      intro c _hc
      exact abs_nonneg _
    have hc :
        |inc ω j * inc ω j * inc ω j|
          ≤ ∑ c : Fin k, |inc ω j * inc ω j * inc ω c| := by
      simpa using
        Finset.single_le_sum hc_nonneg (Finset.mem_univ j)
    have hb_nonneg :
        ∀ b ∈ (Finset.univ : Finset (Fin k)),
          0 ≤ ∑ c : Fin k, |inc ω j * inc ω b * inc ω c| := by
      intro b _hb
      exact Finset.sum_nonneg fun c _hc => abs_nonneg _
    have hb :
        (∑ c : Fin k, |inc ω j * inc ω j * inc ω c|)
          ≤ ∑ b : Fin k, ∑ c : Fin k,
              |inc ω j * inc ω b * inc ω c| := by
      simpa using
        Finset.single_le_sum hb_nonneg (Finset.mem_univ j)
    exact (le_of_eq hdiag).trans (hc.trans hb)
  calc
    mu.avg (fun ω : Ω => |inc ω j| ^ (3 : ℕ))
        ≤ mu.avg (fun ω : Ω =>
            ∑ b : Fin k, ∑ c : Fin k,
              |inc ω j * inc ω b * inc ω c|) :=
        mu.avg_le_of_pointwise hpoint
    _ = ∑ b : Fin k, ∑ c : Fin k,
          mu.avg (fun ω : Ω => |inc ω j * inc ω b * inc ω c|) := by
        calc
          mu.avg (fun ω : Ω =>
              ∑ b : Fin k, ∑ c : Fin k,
                |inc ω j * inc ω b * inc ω c|)
              =
            ∑ b : Fin k,
              mu.avg (fun ω : Ω =>
                ∑ c : Fin k, |inc ω j * inc ω b * inc ω c|) := by
              exact Invariance.Mossel.FiniteProbabilityMass.avg_sum mu
                (fun b : Fin k => fun ω : Ω =>
                  ∑ c : Fin k, |inc ω j * inc ω b * inc ω c|)
          _ = ∑ b : Fin k, ∑ c : Fin k,
              mu.avg (fun ω : Ω => |inc ω j * inc ω b * inc ω c|) := by
              refine Finset.sum_congr rfl ?_
              intro b _hb
              exact Invariance.Mossel.FiniteProbabilityMass.avg_sum mu
                (fun c : Fin k => fun ω : Ω => |inc ω j * inc ω b * inc ω c|)

/--
Finite expectation scalar Taylor remainder in the ordered-triple form used in the proof of
Theorem 4.1 of Mossel.
-/
theorem abs_avg_smoothSum_add_sub_avg_scalarTaylor_le_orderedTriple
    (mu : FiniteProbabilityMass Ω) {k : ℕ} {ψ : ℝ → ℝ} {M : ℝ}
    (hψ : ContDiff ℝ 3 ψ)
    (hM : ∀ x : ℝ, |iteratedDeriv 3 ψ x| ≤ M)
    (base inc : Ω → Fin k → ℝ) :
    |mu.avg (fun ω : Ω => ∑ j : Fin k, ψ (base ω j + inc ω j)) -
        mu.avg (fun ω : Ω => scalarTaylor2Sum ψ (base ω) (inc ω))|
      ≤ M / 6 * (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
          mu.avg (fun ω : Ω => |inc ω a * inc ω b * inc ω c|)) := by
  have hdiag :=
    abs_avg_smoothSum_add_sub_avg_scalarTaylor_le_diagonal mu hψ hM base inc
  have hbudget := sum_avg_abs_cube_le_orderedTriple_avg_abs mu inc
  have hcoef : 0 ≤ M / 6 := by
    have hM_nonneg : 0 ≤ M := third_deriv_bound_nonneg hM
    nlinarith
  exact hdiag.trans (mul_le_mul_of_nonneg_left hbudget hcoef)

/--
Concrete ordered-triple Taylor remainder for the explicit zeta smoothing patch
used to approximate `trunc`.
-/
theorem abs_avg_truncSmoothApprox_add_sub_avg_scalarTaylor_le_orderedTriple
    (mu : FiniteProbabilityMass Ω) {k : ℕ} {lam : ℝ}
    (hlam : 0 < lam) (base inc : Ω → Fin k → ℝ) :
    |mu.avg (fun ω : Ω =>
          truncSmoothApprox lam (fun j : Fin k => base ω j + inc ω j)) -
        mu.avg (fun ω : Ω =>
          scalarTaylor2Sum (UniqueGames.mooExplicitZeta lam) (base ω) (inc ω))|
      ≤ (40 / lam) / 6 * (∑ a : Fin k, ∑ b : Fin k, ∑ c : Fin k,
          mu.avg (fun ω : Ω => |inc ω a * inc ω b * inc ω c|)) := by
  rcases UniqueGames.mooExplicitZetaC3Bound lam hlam with ⟨hψ, hM⟩
  simpa [truncSmoothApprox] using
    abs_avg_smoothSum_add_sub_avg_scalarTaylor_le_orderedTriple mu
      hψ hM base inc

end FiniteProbabilityMass

end

end Invariance.Mossel
