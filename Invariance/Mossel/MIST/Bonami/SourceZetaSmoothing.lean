import Invariance.Mossel.SmoothedTruncation.ExplicitZeta

/-!
# Smoothed truncation on `[0,1]`-valued inputs

In the proof of the Majority is Stablest (MIST) theorem via Mossel's invariance principle, the
truncation functional `ζ = trunc` (squared distance to `[0,1]^k`) is replaced by the explicit
smooth approximation `ζ_λ` (`truncSmoothApprox`, and `UniqueGames.mooExplicitZeta` in the
scalar case), which is uniformly within `6 k λ²` of `ζ`. On vectors with entries in `[0,1]` the
truncation `ζ` vanishes, so `ζ_λ ≤ 6 k λ²` there. This file proves that bound pointwise and in
expectation over a finite probability space.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

/--
If every entry of `x` lies in `[0,1]`, then `truncSmoothApprox lam x ≤ 6 k λ²`, since
`trunc x = 0` and `ζ_λ` is uniformly within `6 k λ²` of `trunc`.
-/
theorem truncSmoothApprox_le_of_mem_Icc
    {k : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {x : Fin k → ℝ} (hx : ∀ i : Fin k, 0 ≤ x i ∧ x i ≤ 1) :
    truncSmoothApprox lam x ≤ 6 * (k : ℝ) * lam ^ (2 : ℕ) := by
  have htrunc : trunc x = 0 := by
    unfold trunc
    rw [Finset.sum_eq_zero]
    intro i _hi
    exact truncScalar_eq_zero_of_mem_Icc (hx i).1 (hx i).2
  calc
    truncSmoothApprox lam x
        ≤ |truncSmoothApprox lam x| := le_abs_self _
    _ = |trunc x - truncSmoothApprox lam x| := by
        rw [htrunc]
        simp
    _ ≤ 6 * (k : ℝ) * lam ^ (2 : ℕ) :=
        abs_trunc_sub_truncSmoothApprox_le (k := k) hlam x

/--
Scalar case: for `x ∈ [0,1]`, `mooExplicitZeta lam x ≤ 6 λ²`, since the squared distance of `x`
to `[0,1]` is zero and `mooExplicitZeta` is uniformly within `6 λ²` of it.
-/
theorem mooExplicitZeta_le_of_mem_Icc
    {lam x : ℝ} (hlam : 0 < lam) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    UniqueGames.mooExplicitZeta lam x ≤ 6 * lam ^ (2 : ℕ) := by
  have htrunc : truncScalar x = 0 :=
    truncScalar_eq_zero_of_mem_Icc hx0 hx1
  calc
    UniqueGames.mooExplicitZeta lam x
        ≤ |UniqueGames.mooExplicitZeta lam x| := le_abs_self _
    _ = |truncScalar x - UniqueGames.mooExplicitZeta lam x| := by
        rw [htrunc]
        simp
    _ ≤ 6 * lam ^ (2 : ℕ) :=
        abs_truncScalar_sub_mooExplicitZeta_le (lam := lam) (x := x) hlam

namespace FiniteProbabilityMass

variable {Ω : Type*} [Fintype Ω]

/--
Expectation form of `truncSmoothApprox_le_of_mem_Icc`: if `R` takes values in `[0,1]^k`, then
`E[ζ_λ(R)] ≤ 6 k λ²`.
-/
theorem avg_truncSmoothApprox_le_of_mem_Icc
    (μ : FiniteProbabilityMass Ω) {k : ℕ} {lam : ℝ}
    (hlam : 0 < lam) (R : Ω → Fin k → ℝ)
    (hR : ∀ x : Ω, ∀ i : Fin k, 0 ≤ R x i ∧ R x i ≤ 1) :
    μ.avg (fun x : Ω => truncSmoothApprox lam (R x))
      ≤ 6 * (k : ℝ) * lam ^ (2 : ℕ) := by
  calc
    μ.avg (fun x : Ω => truncSmoothApprox lam (R x))
        ≤ μ.avg (fun _x : Ω => 6 * (k : ℝ) * lam ^ (2 : ℕ)) := by
        exact μ.avg_le_of_pointwise fun x =>
          truncSmoothApprox_le_of_mem_Icc (k := k) hlam (hR x)
    _ = 6 * (k : ℝ) * lam ^ (2 : ℕ) := by
        rw [μ.avg_const]

/--
Expectation form of `mooExplicitZeta_le_of_mem_Icc`: if `R` takes values in `[0,1]`, then
`E[mooExplicitZeta lam R] ≤ 6 λ²`.
-/
theorem avg_mooExplicitZeta_le_of_mem_Icc
    (μ : FiniteProbabilityMass Ω) {lam : ℝ}
    (hlam : 0 < lam) (R : Ω → ℝ)
    (hR : ∀ x : Ω, 0 ≤ R x ∧ R x ≤ 1) :
    μ.avg (fun x : Ω => UniqueGames.mooExplicitZeta lam (R x))
      ≤ 6 * lam ^ (2 : ℕ) := by
  calc
    μ.avg (fun x : Ω => UniqueGames.mooExplicitZeta lam (R x))
        ≤ μ.avg (fun _x : Ω => 6 * lam ^ (2 : ℕ)) := by
        exact μ.avg_le_of_pointwise fun x =>
          mooExplicitZeta_le_of_mem_Icc hlam (hR x).1 (hR x).2
    _ = 6 * lam ^ (2 : ℕ) := by
        rw [μ.avg_const]

end FiniteProbabilityMass

end

end Invariance.Mossel
