import Invariance.FKMW.CubeGaussian.Swap.Smooth
import Invariance.FKMW.CubeGaussian.Telescoped
open Finset

/-!
# Cube → Gaussian invariance: the telescope for smooth test functions

This file proves the Lindeberg telescope for the cube-to-Gaussian step of Filmus–Kindler–Mossel–
Wimmer (*Invariance principle on the slice*), for a smooth test function `ψ` with bounded
derivatives up to order three:

* the common product space is `Ω n = (Fin n → Bool × ℝ)` with measure `CubeGaussian.μ`;
* the telescope runs from `replaceOn ∅` (all coordinates standardized Bernoulli) to
  `replaceOn univ` (all coordinates Gaussian);
* each one-coordinate swap is bounded by `CubeGaussian.singleSwap_bound_poly_replaceOn_moments`,
  and `LindebergTelescope.stepSup` takes the maximum over the set of coordinates already swapped.

The resulting right-hand side is bounded in terms of influences, using hypercontractivity and the
low-influence hypothesis, in `Invariance.FKMW.CubeGaussian.Endgame.Smooth` and
`Invariance.FKMW.CubeGaussian.Endgame.LipschitzSumInfluence`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian
open Boolean

variable {n : ℕ}

/-! ### Telescoping the single-swap bound for bounded test functions -/

/-- Cube → Gaussian telescope for a `C³` test function `ψ` with `|ψ'''| ≤ M` and `ψ`, `ψ'`,
`ψ''` bounded, for `0 < p0 < 1`: the difference between `E[ψ(poly(Gaussian))]` and
`E[ψ(poly(standardized Bernoulli))]` is at most the sum over `k` of the maximum over `s ∌ k` of
`(M/6) · E[|polySplitB poly k (Z_s)|³ · (|Z_s(k)|³ + |Z_{insert k s}(k)|³)]`, where
`Z_s = replaceOn (X n p0) (Y n) s`. -/
theorem abs_integral_eval_replaceOn_univ_sub_empty_le_sum_stepSup_singleSwap
    (poly : MultilinearPoly n) (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 3 ψ) (M : ℝ) (hM : ∀ z, |iteratedDeriv 3 ψ z| ≤ M)
    -- Bounds on `ψ`, `ψ'` and `ψ''`; they make all the integrals in the argument finite.
    (A0 A1 A2 : ℝ)
    (hψ_bdd : ∀ t : ℝ, |ψ t| ≤ A0)
    (hderiv_bdd : ∀ t : ℝ, |deriv ψ t| ≤ A1)
    (hderiv2_bdd : ∀ t : ℝ, |iteratedDeriv 2 ψ t| ≤ A2) :
    |∫ ω, ψ (poly.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) Finset.univ i ω))
          ∂(μΩ (n := n) p0)
        - ∫ ω, ψ (poly.eval (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) ∅ i ω))
          ∂(μΩ (n := n) p0)|
      ≤ ∑ k : Fin n, LindebergTelescope.stepSup (n := n)
            (fun s k =>
              (M / 6) *
                ∫ ω,
                    (|Lindeberg.polySplitB poly k (fun i =>
                        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ 3) *
                      ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ 3) +
                        (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ 3))
                    ∂(μΩ (n := n) p0))
            k := by
  classical
  -- Apply the abstract telescope with the one-step bound coming from the single-swap lemma.
  have htelescope :
      |∫ ω, ψ (poly.eval (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) Finset.univ i ω))
            ∂(μ (n := n) p0)
          - ∫ ω, ψ (poly.eval (fun i =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) ∅ i ω))
            ∂(μ (n := n) p0)|
        ≤ ∑ k : Fin n, LindebergTelescope.stepSup (n := n)
              (fun s k =>
                (M / 6) *
                  ∫ ω,
                      (|Lindeberg.polySplitB poly k (fun i =>
                          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ 3) *
                        ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ 3) +
                          (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ 3))
                      ∂(μ (n := n) p0))
              k :=
    (abs_integral_eval_replaceOn_univ_sub_empty_le_sum_stepSup (n := n) (p := poly) (p0 := p0)
      (hp0 := hp0.le) (hp1 := hp1.le) (ψ := ψ)
      (step := fun s k =>
        (M / 6) *
          ∫ ω,
              (|Lindeberg.polySplitB poly k (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ 3) *
                ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ 3) +
                  (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ 3))
              ∂(μ (n := n) p0))
      (by
        intro s k hk
        -- `singleSwap_bound_poly_replaceOn_moments` gives the required one-step bound.
        have hswap :=
          (CubeGaussian.singleSwap_bound_poly_replaceOn_moments (n := n) (p0 := p0) (hp0 := hp0) (hp1 := hp1)
            (poly := poly) (k := k) (s := s) (hk := hk) (hψ := hψ) (M := M) (hM := hM)
            (A0 := A0) (A1 := A1) (A2 := A2)
            (hψ_bdd := hψ_bdd) (hderiv_bdd := hderiv_bdd) (hderiv2_bdd := hderiv2_bdd))
        have hpoly :
            (fun ω : Ω n =>
                poly.eval (fun i =>
                  if i = k then
                      if i = k then Y n i ω
                      else LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω
                  else LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) =
              fun ω : Ω n =>
                poly.eval (fun i =>
                  if i = k then Y n i ω
                  else LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) := by
          funext ω
          congr
          funext i
          by_cases hik : i = k <;> simp [hik]
        have hψpoly :
            (fun ω : Ω n =>
                ψ
                  (poly.eval (fun i =>
                    if i = k then
                        if i = k then Y n i ω
                        else LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω
                    else LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))) =
              fun ω : Ω n =>
                ψ
                  (poly.eval (fun i =>
                    if i = k then Y n i ω
                    else LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) := by
          funext ω
          simpa using congrArg ψ (congrArg (fun f : Ω n → ℝ => f ω) hpoly)
        simpa [μΩ, hψpoly, LindebergTelescope.replaceOn_insert, Real.norm_eq_abs, abs_sub_comm] using hswap))
  simpa [μΩ] using htelescope

end CubeGaussian

end

end Invariance.FKMW
