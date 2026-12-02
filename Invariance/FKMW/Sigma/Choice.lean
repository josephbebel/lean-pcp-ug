import Invariance.FKMW.PolySplit.Fourth.BoundGeneralP
open Finset

/-!
# The paper's choice of the cutoff width `σ`

At the end of the proof of the invariance theorem (Theorem 5.8 of Filmus–Kindler–Mossel–Wimmer,
*Invariance principle on the slice*), the authors choose

`σ = ρ_p^{d/5} (τ^{1/12} + n^{-1/24})^{2/5} / d^{1/5}`.

`sigmaPaper` is this choice, written with `Real.rpow`, where `ρ_p := CubeGaussian.replaceOnK p`
is the hypercontractivity constant of the hybrid space (`1 ≤ ρ_p`). The file also proves
`0 < sigmaPaper` for `n, d > 0` and `τ ≥ 0` (`sigmaPaper_pos`).
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

open CubeGaussian

/-- The paper's cutoff width `σ = ρ_p^{d/5} (τ^{1/12} + n^{-1/24})^{2/5} / d^{1/5}`, with
`ρ_p = CubeGaussian.replaceOnK p`.

It is meaningful for `d > 0` and `n > 0`; at `d = 0` the `Real.rpow` conventions make it `0`, and
theorems that use it treat that case separately. -/
noncomputable def sigmaPaper (p : ℝ) (d : ℕ) (τ : ℝ) (n : ℕ) : ℝ :=
  (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) *
      (τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5) /
    (d : ℝ) ^ ((1 : ℝ) / 5)

lemma sigmaPaper_pos
    {p τ : ℝ} {n d : ℕ}
    (hn_pos : 0 < n) (hd_pos : 0 < d)
    (hτ_nonneg : 0 ≤ τ) :
    0 < sigmaPaper p d τ n := by
  -- Everything is a product/quotient of positive terms.
  have hρ_pos : 0 < CubeGaussian.replaceOnK p := by
    have hρ_ge_one : (1 : ℝ) ≤ CubeGaussian.replaceOnK p := one_le_replaceOnK (p0 := p)
    linarith
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hn_term_pos : 0 < (n : ℝ) ^ (-(1 : ℝ) / 24) := by
    simpa using Real.rpow_pos_of_pos hn_posR (-(1 : ℝ) / 24)
  have hτ_term_nonneg : 0 ≤ τ ^ ((1 : ℝ) / 12) := by
    simpa using Real.rpow_nonneg hτ_nonneg ((1 : ℝ) / 12)
  have hsum_pos : 0 < τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24) :=
    lt_of_lt_of_le (by simpa [zero_add] using hn_term_pos) (le_add_of_nonneg_left hτ_term_nonneg)
  have hsum_rpow_pos : 0 < (τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5) := by
    simpa using Real.rpow_pos_of_pos hsum_pos ((2 : ℝ) / 5)
  have hρ_rpow_pos : 0 < (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) := by
    simpa using Real.rpow_pos_of_pos hρ_pos ((d : ℝ) / 5)
  have hd_rpow_pos : 0 < (d : ℝ) ^ ((1 : ℝ) / 5) := by
    simpa using Real.rpow_pos_of_pos hd_posR ((1 : ℝ) / 5)
  dsimp [sigmaPaper]
  have hnum_pos :
      0 <
        (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) *
            (τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5) := by
    exact mul_pos hρ_rpow_pos hsum_rpow_pos
  exact div_pos hnum_pos hd_rpow_pos

end

end

end

end Invariance.FKMW
