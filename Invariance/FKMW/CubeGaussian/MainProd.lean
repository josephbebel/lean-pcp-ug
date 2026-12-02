import Invariance.FKMW.CubeGaussian.Swap.SmoothProdMoments
import Invariance.FKMW.CubeGaussian.Lindeberg.TelescopeSup
open Finset

/-!
# Cube → Gaussian invariance: the telescope for smooth product test functions

This is the product analogue of `Invariance.FKMW.CubeGaussian.Main`. Telescoping the single-swap
bound `CubeGaussian.singleSwap_bound_poly_prod_replaceOn_moments` bounds the difference between
`replaceOn ∅` (all coordinates standardized Bernoulli) and `replaceOn univ` (all coordinates
Gaussian) for integrands `ω ↦ ψ (p1.eval ·) * χ (p2.eval ·)`, where `ψ` and `χ` are `C³` with
bounded derivatives up to order three.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian
open Boolean

variable {n : ℕ}

/-! ### Telescoping the product single-swap bound -/

/-- Cube → Gaussian telescope for products, for `0 < p0 < 1`: if `ψ, χ` are `C³` with
`|ψ^{(j)}| ≤ Aψj` (`j ≤ 2`), `|ψ'''| ≤ Mψ` and likewise for `χ`, then
`|E[ψ(poly1(G)) χ(poly2(G))] - E[ψ(poly1(X)) χ(poly2(X))]|` (Gaussian `G`, standardized
Bernoulli `X`) is at most the sum over `k` of the maximum over `s ∌ k` of `1/6` times the
expectation of
`(Mψ Aχ0 |B₁|³ + 3 Aψ2 Aχ1 |B₁|² |B₂| + 3 Aψ1 Aχ2 |B₁| |B₂|² + Aψ0 Mχ |B₂|³) ·
(|Z_s(k)|³ + |Z_{insert k s}(k)|³)`, with `Bᵢ = polySplitB polyᵢ k (Z_s)`. -/
theorem abs_integral_eval_replaceOn_univ_sub_empty_le_sum_stepSup_singleSwap_prod
    (poly1 poly2 : MultilinearPoly n) (p0 : ℝ) (hp0 : 0 < p0) (hp1 : p0 < 1)
    {ψ χ : ℝ → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (hχ : ContDiff ℝ 3 χ)
    (Aψ0 Aψ1 Aψ2 Mψ : ℝ)
    (hψ0 : ∀ t, |ψ t| ≤ Aψ0)
    (hψ1 : ∀ t, |deriv ψ t| ≤ Aψ1)
    (hψ2 : ∀ t, |iteratedDeriv 2 ψ t| ≤ Aψ2)
    (hψ3 : ∀ t, |iteratedDeriv 3 ψ t| ≤ Mψ)
    (Aχ0 Aχ1 Aχ2 Mχ : ℝ)
    (hχ0 : ∀ t, |χ t| ≤ Aχ0)
    (hχ1 : ∀ t, |deriv χ t| ≤ Aχ1)
    (hχ2 : ∀ t, |iteratedDeriv 2 χ t| ≤ Aχ2)
    (hχ3 : ∀ t, |iteratedDeriv 3 χ t| ≤ Mχ) :
    |∫ ω,
          (ψ (poly1.eval (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) Finset.univ i ω)) *
            χ (poly2.eval (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) Finset.univ i ω))) ∂(μΩ (n := n) p0)
        - ∫ ω,
          (ψ (poly1.eval (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) ∅ i ω)) *
            χ (poly2.eval (fun i =>
                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) ∅ i ω))) ∂(μΩ (n := n) p0)|
      ≤ ∑ k : Fin n, LindebergTelescope.stepSup (n := n)
            (fun s k =>
              (1 / 6 : ℝ) *
                ∫ ω,
                  ((Mψ * Aχ0) *
                      (|Lindeberg.polySplitB poly1 k (fun i =>
                            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) +
                    (3 * Aψ2 * Aχ1) *
                        (|Lindeberg.polySplitB poly1 k (fun i =>
                              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) *
                          |Lindeberg.polySplitB poly2 k (fun i =>
                              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| +
                    (3 * Aψ1 * Aχ2) *
                        |Lindeberg.polySplitB poly1 k (fun i =>
                            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| *
                          (|Lindeberg.polySplitB poly2 k (fun i =>
                                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) +
                    (Aψ0 * Mχ) *
                      (|Lindeberg.polySplitB poly2 k (fun i =>
                            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ))) *
                    ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
                      (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ)))
                  ∂(μΩ (n := n) p0))
            k := by
  classical
  have : IsProbabilityMeasure (μΩ (n := n) p0) :=
    CubeGaussian.μ_isProbabilityMeasure (n := n) (p := p0) hp0.le hp1.le
  -- Apply the abstract telescope with `F z ω = ψ (poly1.eval z) * χ (poly2.eval z)`.
  have htelescope :
      |∫ ω,
            (ψ (poly1.eval (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) Finset.univ i ω)) *
              χ (poly2.eval (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) Finset.univ i ω))) ∂(μΩ (n := n) p0)
          - ∫ ω,
            (ψ (poly1.eval (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) ∅ i ω)) *
              χ (poly2.eval (fun i =>
                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) ∅ i ω))) ∂(μΩ (n := n) p0)|
        ≤ ∑ k : Fin n, LindebergTelescope.stepSup (n := n)
              (fun s k =>
                (1 / 6 : ℝ) *
                  ∫ ω,
                    ((Mψ * Aχ0) *
                        (|Lindeberg.polySplitB poly1 k (fun i =>
                              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) +
                      (3 * Aψ2 * Aχ1) *
                          (|Lindeberg.polySplitB poly1 k (fun i =>
                                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) *
                            |Lindeberg.polySplitB poly2 k (fun i =>
                                LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| +
                      (3 * Aψ1 * Aχ2) *
                          |Lindeberg.polySplitB poly1 k (fun i =>
                              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| *
                            (|Lindeberg.polySplitB poly2 k (fun i =>
                                  LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) +
                      (Aψ0 * Mχ) *
                        (|Lindeberg.polySplitB poly2 k (fun i =>
                              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ))) *
                      ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
                        (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ)))
                    ∂(μΩ (n := n) p0))
              k :=
    (LindebergTelescope.abs_integral_replaceOn_univ_sub_replaceOn_empty_le_sum_stepSup
      (μ := μΩ (n := n) p0) (n := n)
      (x := X n p0) (y := Y n)
      (F := fun z _ω => ψ (poly1.eval z) * χ (poly2.eval z))
      (step := fun s k =>
        (1 / 6 : ℝ) *
          ∫ ω,
            ((Mψ * Aχ0) *
                (|Lindeberg.polySplitB poly1 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ)) +
              (3 * Aψ2 * Aχ1) *
                  (|Lindeberg.polySplitB poly1 k (fun i =>
                        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) *
                    |Lindeberg.polySplitB poly2 k (fun i =>
                        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| +
              (3 * Aψ1 * Aχ2) *
                  |Lindeberg.polySplitB poly1 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| *
                    (|Lindeberg.polySplitB poly2 k (fun i =>
                          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (2 : ℕ)) +
              (Aψ0 * Mχ) *
                (|Lindeberg.polySplitB poly2 k (fun i =>
                      LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)| ^ (3 : ℕ))) *
              ((|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω| ^ (3 : ℕ)) +
                (|LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) k ω| ^ (3 : ℕ)))
            ∂(μΩ (n := n) p0))
      (by
        intro s k hk
        have hswap :=
          (CubeGaussian.singleSwap_bound_poly_prod_replaceOn_moments (n := n) (p0 := p0) (hp0 := hp0) (hp1 := hp1)
            (poly1 := poly1) (poly2 := poly2) (k := k) (s := s) (hk := hk)
            (hψ := hψ) (hχ := hχ)
            (Aψ0 := Aψ0) (Aψ1 := Aψ1) (Aψ2 := Aψ2) (Mψ := Mψ)
            (hψ0 := hψ0) (hψ1 := hψ1) (hψ2 := hψ2) (hψ3 := hψ3)
            (Aχ0 := Aχ0) (Aχ1 := Aχ1) (Aχ2 := Aχ2) (Mχ := Mχ)
            (hχ0 := hχ0) (hχ1 := hχ1) (hχ2 := hχ2) (hχ3 := hχ3))
        -- Write the hybrid for `insert k s` as `if i = k then Y else replaceOn s`, the form used
        -- by the telescope lemma.
        have hfun (ω : Ω n) :
            (fun i =>
                  (fun j =>
                      if j = k then
                        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) j ω
                      else
                        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω) i) =
                fun i =>
                  if i = k then Y n i ω
                  else LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω := by
          funext i
          by_cases hik : i = k
          · subst hik
            simp [LindebergTelescope.replaceOn_insert]
          · simp [hik]
        have hprod :
            (fun ω : Ω n =>
                  ψ (poly1.eval (fun i =>
                        (fun j =>
                            if j = k then
                              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) j ω
                            else
                              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω) i)) *
                    χ (poly2.eval (fun i =>
                        (fun j =>
                            if j = k then
                              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) j ω
                            else
                              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω) i))) =
              fun ω : Ω n =>
                ψ (poly1.eval (fun i =>
                      if i = k then Y n i ω
                      else LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) *
                  χ (poly2.eval (fun i =>
                      if i = k then Y n i ω
                      else LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) := by
          funext ω
          -- Rewriting with `hfun` avoids the nested `if`s that `simp [replaceOn_insert]` creates.
          rw [hfun (ω := ω)]
        -- Rewrite the first integral with `hprod` by `rw`, for the same reason.
        have hI :
            (∫ ω : Ω n,
                  ψ
                      (poly1.eval fun i =>
                        (fun j =>
                            if j = k then
                              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) j ω
                            else LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω)
                          i) *
                    χ
                      (poly2.eval fun i =>
                        (fun j =>
                            if j = k then
                              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) (insert k s) j ω
                            else LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω)
                          i) ∂(μΩ (n := n) p0)) =
              ∫ ω : Ω n,
                  ψ
                      (poly1.eval fun i =>
                        if i = k then Y n i ω
                        else LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) *
                    χ
                      (poly2.eval fun i =>
                        if i = k then Y n i ω
        else LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) ∂(μΩ (n := n) p0) := by
          refine integral_congr_ae ?_
          refine (Filter.Eventually.of_forall ?_)
          intro ω
          exact congrArg (fun g => g ω) hprod
        have hswap' := hswap
        rw [hI] at hswap'
        simpa [LindebergTelescope.replaceOn_insert, μΩ, Real.norm_eq_abs, abs_sub_comm, mul_assoc, mul_left_comm, mul_comm] using
          hswap'))
  simpa using htelescope

end CubeGaussian

end

end Invariance.FKMW
