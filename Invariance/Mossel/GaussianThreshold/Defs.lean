import Gaussian.Borell.J.Basic
import Gaussian.Borell.J.ContinuousAtBoundary

/-!
# Gaussian threshold stability from Mossel's paper

This file defines the quantities `StabThrmax` and `StabThrmin` of Definition 1.12 of Mossel,
"Gaussian bounds for noise correlation of functions", in terms of the bivariate Gaussian
function `borellJ`, together with their recursive list versions.
-/

namespace Invariance.Mossel
open Gaussian

noncomputable section

/--
Two-function upper Gaussian threshold stability from Mossel's Definition 1.12:
`Pr[X ≤ Φ⁻¹(μ), Y ≤ Φ⁻¹(ν)]` for `ρ`-correlated standard Gaussians `X, Y`.
-/
def stabThrMax₂ (ρ μ ν : ℝ) : ℝ :=
  borellJ μ ν ρ

theorem stabThrMax₂_continuousAt_right_Icc
    {ρ μ ν : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hμ : 0 ≤ μ ∧ μ ≤ 1) (hν : 0 ≤ ν ∧ ν ≤ 1) :
    ContinuousAt (fun v : ℝ => stabThrMax₂ ρ μ v) ν := by
  have hJ :
      ContinuousAt (fun p : ℝ × ℝ => borellJ p.1 p.2 ρ) (μ, ν) :=
    Gaussian.borellJ_continuousAt_Icc μ ν ρ hμ hν hρ
  have hpair : ContinuousAt (fun v : ℝ => (μ, v)) ν :=
    continuousAt_const.prodMk continuousAt_id
  simpa [stabThrMax₂, Function.comp_def] using hJ.comp hpair

theorem stabThrMax₂_continuousOn_right_Icc
    {ρ μ : ℝ} (hρ : 0 < ρ ∧ ρ < 1)
    (hμ : 0 ≤ μ ∧ μ ≤ 1) :
    ContinuousOn (fun v : ℝ => stabThrMax₂ ρ μ v) (Set.Icc (0 : ℝ) 1) := by
  intro ν hν
  exact (stabThrMax₂_continuousAt_right_Icc hρ hμ hν).continuousWithinAt

/--
Two-function lower Gaussian threshold stability from Mossel's Definition 1.12:
`Pr[X ≤ Φ⁻¹(μ), Y ≥ Φ⁻¹(1 - ν)]`.

The paper uses the closed square `[0,1]²`. We define it as the complement
`μ - borellJ μ (1 - ν) ρ`, which has the right values at the boundary, rather than directly
using the raw quantile halfspace, whose endpoint convention is not the Gaussian `±∞` extension.
-/
def stabThrMin₂ (ρ μ ν : ℝ) : ℝ :=
  μ - borellJ μ (1 - ν) ρ

/--
Recursive finite-list version of `StabThrmax` from Mossel's Definition 1.12.

The paper defines this for `k ≥ 2` by recursively combining the first mean with the threshold
value of the remaining means. Ill-shaped lists are assigned `0`; theorem statements should use
the well-shaped case `ρs.length + 1 = μs.length`.
-/
def stabThrMaxList : List ℝ → List ℝ → ℝ
  | [], [μ] => μ
  | ρ :: ρs, μ :: μs => stabThrMax₂ ρ μ (stabThrMaxList ρs μs)
  | _, _ => 0

/-- Recursive finite-list version of `StabThrmin` from Mossel's Definition 1.12. -/
def stabThrMinList : List ℝ → List ℝ → ℝ
  | [], [μ] => μ
  | ρ :: ρs, μ :: μs => stabThrMin₂ ρ μ (stabThrMinList ρs μs)
  | _, _ => 0

@[simp] theorem stabThrMaxList_singleton (μ : ℝ) :
    stabThrMaxList [] [μ] = μ := by
  rfl

@[simp] theorem stabThrMinList_singleton (μ : ℝ) :
    stabThrMinList [] [μ] = μ := by
  rfl

@[simp] theorem stabThrMaxList_cons (ρ μ : ℝ) (ρs μs : List ℝ) :
    stabThrMaxList (ρ :: ρs) (μ :: μs) =
      stabThrMax₂ ρ μ (stabThrMaxList ρs μs) := by
  rfl

@[simp] theorem stabThrMinList_cons (ρ μ : ℝ) (ρs μs : List ℝ) :
    stabThrMinList (ρ :: ρs) (μ :: μs) =
      stabThrMin₂ ρ μ (stabThrMinList ρs μs) := by
  rfl

/-- Balanced `q`-ary Gaussian benchmark `Γ_q(ρ) = q J_ρ(1/q,1/q)`, where `J_ρ = stabThrMax₂ ρ`. -/
def qaryGaussianBenchmark (q : ℕ) [NeZero q] (ρ : ℝ) : ℝ :=
  (q : ℝ) * stabThrMax₂ ρ (1 / q) (1 / q)

end

end Invariance.Mossel
