import Invariance.Mossel.SmoothedTruncation.LowDegreeApproximation
import UniqueGames.LongCodeMOO.Zeta.Explicit

/-!
# Explicit smoothing of Mossel's truncation functional `ζ`

This file applies the explicit one-dimensional smoothing `UniqueGames.mooExplicitZeta` of the
squared distance to `[0,1]` (from `UniqueGames.LongCodeMOO.Zeta.Explicit`) coordinatewise to the
vector truncation functional `ζ = trunc` of Theorem 4.2 of Mossel, *Gaussian bounds for noise
correlation of functions*. The smoothing `truncSmoothApprox λ` is within `6kλ²` of `ζ`
pointwise. Consequently, if the invariance principle (Theorem 4.1, called CJ in Lean names)
controls the difference of averages of `truncSmoothApprox λ` by `C₁ A^d λ^{-1} √τ` for every
`λ > 0`, then the averages of `ζ` differ by `O(A^d τ^{1/3})`
(`abs_avg_trunc_twoMass_le_of_explicitZeta_cj`).
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

theorem clamp01_eq_ust_clamp01 (x : ℝ) :
    clamp01 x = Gaussian.clamp01 x := by
  unfold clamp01 Gaussian.clamp01
  by_cases hx0 : x ≤ 0
  · have hx1 : x ≤ 1 := by linarith
    rw [max_eq_right hx0, min_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
    rw [min_eq_left hx1, max_eq_left hx0]
  · have hx0' : 0 ≤ x := le_of_not_ge hx0
    by_cases hx1 : x ≤ 1
    · rw [max_eq_left hx0', min_eq_left hx1]
      rw [max_eq_right hx0']
    · have hx1' : 1 ≤ x := le_of_not_ge hx1
      rw [max_eq_left hx0', min_eq_right hx1']
      rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

theorem truncScalar_eq_distToUnitInterval_sq (x : ℝ) :
    truncScalar x = (Gaussian.distToUnitInterval x) ^ (2 : ℕ) := by
  unfold truncScalar
  rw [Gaussian.distToUnitInterval_eq_abs_sub_clamp, ← clamp01_eq_ust_clamp01 x]
  rw [sq_abs]

/--
The smooth approximation `∑ᵢ mooExplicitZeta λ (xᵢ)` of Mossel's vector truncation functional
`ζ = trunc`.
-/
def truncSmoothApprox (lam : ℝ) {k : ℕ} (x : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, UniqueGames.mooExplicitZeta lam (x i)

theorem abs_truncScalar_sub_mooExplicitZeta_le
    {lam x : ℝ} (hlam : 0 < lam) :
    |truncScalar x - UniqueGames.mooExplicitZeta lam x| ≤ 6 * lam ^ (2 : ℕ) := by
  have h :=
    UniqueGames.mooExplicitZeta_uniformApprox (lam := lam) (x := x) hlam
  simpa [truncScalar_eq_distToUnitInterval_sq, abs_sub_comm] using h

/--
Pointwise bound `|ζ(x) - truncSmoothApprox λ x| ≤ 6kλ²` for `λ > 0`.
-/
theorem abs_trunc_sub_truncSmoothApprox_le
    {k : ℕ} {lam : ℝ} (hlam : 0 < lam) (x : Fin k → ℝ) :
    |trunc x - truncSmoothApprox lam x| ≤ 6 * (k : ℝ) * lam ^ (2 : ℕ) := by
  unfold trunc truncSmoothApprox
  calc
    |(∑ i : Fin k, truncScalar (x i)) -
        ∑ i : Fin k, UniqueGames.mooExplicitZeta lam (x i)|
        =
      |∑ i : Fin k, (truncScalar (x i) -
        UniqueGames.mooExplicitZeta lam (x i))| := by
        rw [Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin k,
          |truncScalar (x i) - UniqueGames.mooExplicitZeta lam (x i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin k, 6 * lam ^ (2 : ℕ) := by
        exact Finset.sum_le_sum fun i _hi =>
          abs_truncScalar_sub_mooExplicitZeta_le (lam := lam) (x := x i) hlam
    _ = 6 * (k : ℝ) * lam ^ (2 : ℕ) := by
        simp
        ring

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

/--
The averages of `ζ(R)` and `truncSmoothApprox λ (R)` under any finite law differ by at most
`6kλ²`.
-/
theorem abs_avg_trunc_sub_avg_truncSmoothApprox_le
    (μ : FiniteProbabilityMass Ω) {k : ℕ} {lam : ℝ}
    (hlam : 0 < lam) (R : Ω → Fin k → ℝ) :
    |μ.avg (fun x : Ω => trunc (R x)) -
        μ.avg (fun x : Ω => truncSmoothApprox lam (R x))|
      ≤ 6 * (k : ℝ) * lam ^ (2 : ℕ) := by
  calc
    |μ.avg (fun x : Ω => trunc (R x)) -
        μ.avg (fun x : Ω => truncSmoothApprox lam (R x))|
        =
      |μ.avg (fun x : Ω => trunc (R x) - truncSmoothApprox lam (R x))| := by
        rw [avg_sub]
    _ ≤ μ.avg (fun x : Ω => |trunc (R x) - truncSmoothApprox lam (R x)|) :=
        abs_avg_le_avg_abs μ _
    _ ≤ μ.avg (fun _x : Ω => 6 * (k : ℝ) * lam ^ (2 : ℕ)) := by
        exact μ.avg_le_of_pointwise fun x =>
          abs_trunc_sub_truncSmoothApprox_le (k := k) hlam (R x)
    _ = 6 * (k : ℝ) * lam ^ (2 : ℕ) := by
        rw [FiniteProbabilityMass.avg_const]

variable {ΩR ΩS : Type*} [Fintype ΩR] [Fintype ΩS]

/--
Low-degree `ζ = trunc` estimate of Mossel's Theorem 4.2 from the explicit smoothing. If `A ≥ 1`,
`τ > 0`, and for every `λ > 0` the averages of `truncSmoothApprox λ (R)` and
`truncSmoothApprox λ (S)` differ by at most `C₁ A^d λ^{-1} √τ`, then the averages of `ζ(R)` and
`ζ(S)` differ by at most `(12k + C₁) A^d τ^{1/3}`.
-/
theorem abs_avg_trunc_twoMass_le_of_explicitZeta_cj
    {k d : ℕ}
    (PR : FiniteProbabilityMass ΩR) (PS : FiniteProbabilityMass ΩS)
    (R : ΩR → Fin k → ℝ) (S : ΩS → Fin k → ℝ)
    {C₁ A τ : ℝ}
    (hA : 1 ≤ A) (hτ : 0 < τ)
    (hcj : ∀ lam : ℝ, 0 < lam →
      |PR.avg (fun x : ΩR => truncSmoothApprox lam (R x)) -
          PS.avg (fun x : ΩS => truncSmoothApprox lam (S x))|
        ≤ C₁ * A ^ d * ((1 / lam) * Real.sqrt τ)) :
    |PR.avg (fun x : ΩR => trunc (R x)) -
        PS.avg (fun x : ΩS => trunc (S x))|
      ≤ (2 * (6 * (k : ℝ)) + C₁) * A ^ d * τ ^ (1 / 3 : ℝ) := by
  refine abs_avg_trunc_twoMass_le_of_smoothApproximation
    PR PS R S
    (fun lam => PR.avg fun x : ΩR => truncSmoothApprox lam (R x))
    (fun lam => PS.avg fun x : ΩS => truncSmoothApprox lam (S x))
    (by positivity) hA hτ ?_ ?_ hcj
  · intro lam hlam
    exact abs_avg_trunc_sub_avg_truncSmoothApprox_le PR hlam R
  · intro lam hlam
    have h := abs_avg_trunc_sub_avg_truncSmoothApprox_le PS hlam S
    simpa [abs_sub_comm] using h

end FiniteProbabilityMass

end

end Invariance.Mossel
