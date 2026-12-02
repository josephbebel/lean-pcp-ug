import Invariance.Mossel.Smoothing.Parameter
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Choosing parameters in Mossel's smoothing lemma

`Invariance.Mossel.Smoothing.Parameter` proves the coefficient form of Lemma 6.1 of Mossel,
"Gaussian bounds for noise correlation of functions", once a cutoff degree `D` and a smoothing
parameter `θ` satisfy `ρ^D ≤ ε` and `1 - θ^D ≤ ε`. This file shows that for `0 ≤ ρ < 1` and
`0 < ε ≤ 1` such `D > 0` and `θ ∈ [0,1)` exist, and deduces the existential forms of the lemma,
ending with `exists_gamma_abs_correlated_sub_correlated_noise_noise_le_of_variance_le_one`: for
coefficient models of variance at most `1` there is `γ ∈ (0,1]` such that replacing both
functions by `T_{1-γ}` changes their `ρ`-correlated inner product by at most `ε`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Filter

noncomputable section

namespace MultilinearCoefficientModel

variable {n m : ℕ}

/-- Powers of a number in `[0,1)` eventually fall below any positive tolerance. -/
lemma exists_nat_pow_le_of_lt_one
    {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hε : 0 < ε) :
    ∃ D : ℕ, 0 < D ∧ ρ ^ D ≤ ε := by
  have htend : Tendsto (fun D : ℕ => ρ ^ D) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  have hevent : ∀ᶠ D : ℕ in atTop, ρ ^ D < ε :=
    htend.eventually_lt_const hε
  rcases eventually_atTop.mp hevent with ⟨N, hN⟩
  refine ⟨N + 1, Nat.succ_pos N, le_of_lt ?_⟩
  exact hN (N + 1) (Nat.le_succ N)

/--
For a positive cutoff degree, `θ = 1 - ε/D` is a strict smoothing parameter
and satisfies `1 - θ^D ≤ ε` whenever `0 < ε ≤ 1`.
-/
lemma one_sub_smoothingTheta_pow_le
    {ε : ℝ} {D : ℕ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hD : 0 < D) :
    let θ : ℝ := 1 - ε / (D : ℝ)
    0 ≤ θ ∧ θ < 1 ∧ θ ≤ 1 ∧ 1 - θ ^ D ≤ ε := by
  classical
  let θ : ℝ := 1 - ε / (D : ℝ)
  have hDpos : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have hDge_one : (1 : ℝ) ≤ D := by
    exact_mod_cast (Nat.succ_le_of_lt hD)
  have hdiv_nonneg : 0 ≤ ε / (D : ℝ) := div_nonneg hε0.le hDpos.le
  have hdiv_pos : 0 < ε / (D : ℝ) := div_pos hε0 hDpos
  have hdiv_le_one : ε / (D : ℝ) ≤ 1 := by
    exact (div_le_one hDpos).mpr (le_trans hε1 hDge_one)
  have hθ0 : 0 ≤ θ := by
    dsimp [θ]
    linarith
  have hθlt : θ < 1 := by
    dsimp [θ]
    linarith
  have hθle : θ ≤ 1 := hθlt.le
  have hbern :
      1 + (D : ℝ) * (θ - 1) ≤ θ ^ D := by
    exact one_add_mul_sub_le_pow (a := θ) (by linarith) D
  have hleft :
      1 + (D : ℝ) * (θ - 1) = 1 - ε := by
    dsimp [θ]
    field_simp [hDpos.ne']
    ring
  have hpow_lower : 1 - ε ≤ θ ^ D := by
    simpa [hleft] using hbern
  refine ⟨hθ0, hθlt, hθle, ?_⟩
  linarith

/--
Parameter choice for Mossel's Lemma 6.1: for `0 ≤ ρ < 1` and `0 < ε ≤ 1` there are `D > 0` and
`θ ∈ [0,1)` with `ρ^D ≤ ε` and `1 - θ^D ≤ ε`.
-/
theorem exists_smoothing_cutoff_parameters
    {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ D : ℕ, ∃ θ : ℝ,
      0 < D ∧ 0 ≤ θ ∧ θ < 1 ∧ θ ≤ 1 ∧
        ρ ^ D ≤ ε ∧ 1 - θ ^ D ≤ ε := by
  rcases exists_nat_pow_le_of_lt_one hρ0 hρ1 hε0 with ⟨D, hDpos, hρD⟩
  let θ : ℝ := 1 - ε / (D : ℝ)
  have hθ := one_sub_smoothingTheta_pow_le (ε := ε) (D := D) hε0 hε1 hDpos
  refine ⟨D, θ, hDpos, hθ.1, hθ.2.1, hθ.2.2.1, hρD, hθ.2.2.2⟩

/--
One-sided smoothing lemma with the parameters chosen: if `P` and `Q` have variance at most `1`,
`0 ≤ ρ < 1` and `0 < ε ≤ 1`, there are `D > 0` and `θ ∈ [0,1)` with `ρ^D ≤ ε`, `1 - θ^D ≤ ε` and
`|correlatedDiagonalForm P Q ρ - smoothedCorrelatedDiagonalForm P Q ρ θ| ≤ ε`.
-/
theorem exists_abs_correlated_sub_smoothed_le_of_variance_le_one
    (P Q : MultilinearCoefficientModel n m)
    {ρ ε : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hPvar : P.variance ≤ 1) (hQvar : Q.variance ≤ 1) :
    ∃ D : ℕ, ∃ θ : ℝ,
      0 < D ∧ 0 ≤ θ ∧ θ < 1 ∧ θ ≤ 1 ∧
        ρ ^ D ≤ ε ∧ 1 - θ ^ D ≤ ε ∧
          |correlatedDiagonalForm P Q ρ - smoothedCorrelatedDiagonalForm P Q ρ θ| ≤ ε := by
  rcases exists_smoothing_cutoff_parameters hρ0 hρ1 hε0 hε1 with
    ⟨D, θ, hDpos, hθ0, hθlt, hθle, hρD, hθD⟩
  have hbound :
      |correlatedDiagonalForm P Q ρ - smoothedCorrelatedDiagonalForm P Q ρ θ| ≤ ε :=
    abs_correlated_sub_smoothed_le_of_cutoff_of_variance_le_one
      P Q hρ0 hρ1.le hθ0 hθle hρD hθD hPvar hQvar
  exact ⟨D, θ, hDpos, hθ0, hθlt, hθle, hρD, hθD, hbound⟩

/--
Two-sided smoothing lemma with the parameters chosen: under the hypotheses of
`exists_abs_correlated_sub_smoothed_le_of_variance_le_one` there are `D > 0` and `θ ∈ [0,1)` with
`ρ^D ≤ ε/2`, `1 - θ^D ≤ ε/2` and
`|correlatedDiagonalForm P Q ρ - twoSidedSmoothedCorrelatedDiagonalForm P Q ρ θ| ≤ ε`.

The cutoff conditions use `ε / 2` because the two-sided estimate costs twice the one-sided one.
-/
theorem exists_abs_correlated_sub_twoSidedSmoothed_le_of_variance_le_one
    (P Q : MultilinearCoefficientModel n m)
    {ρ ε : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hPvar : P.variance ≤ 1) (hQvar : Q.variance ≤ 1) :
    ∃ D : ℕ, ∃ θ : ℝ,
      0 < D ∧ 0 ≤ θ ∧ θ < 1 ∧ θ ≤ 1 ∧
        ρ ^ D ≤ ε / 2 ∧ 1 - θ ^ D ≤ ε / 2 ∧
          |correlatedDiagonalForm P Q ρ -
            twoSidedSmoothedCorrelatedDiagonalForm P Q ρ θ| ≤ ε := by
  have hhalf_pos : 0 < ε / 2 := by positivity
  have hhalf_le_one : ε / 2 ≤ 1 := by nlinarith
  rcases exists_smoothing_cutoff_parameters hρ0 hρ1 hhalf_pos hhalf_le_one with
    ⟨D, θ, hDpos, hθ0, hθlt, hθle, hρD, hθD⟩
  have hcut :
      |correlatedDiagonalForm P Q ρ -
          twoSidedSmoothedCorrelatedDiagonalForm P Q ρ θ| ≤ 2 * (ε / 2) :=
    abs_correlated_sub_twoSidedSmoothed_le_of_cutoff_of_variance_le_one
      P Q hρ0 hρ1.le hθ0 hθle hρD hθD hPvar hQvar
  have hbound :
      |correlatedDiagonalForm P Q ρ -
          twoSidedSmoothedCorrelatedDiagonalForm P Q ρ θ| ≤ ε := by
    calc
      |correlatedDiagonalForm P Q ρ -
          twoSidedSmoothedCorrelatedDiagonalForm P Q ρ θ| ≤ 2 * (ε / 2) := hcut
      _ = ε := by ring
  exact ⟨D, θ, hDpos, hθ0, hθlt, hθle, hρD, hθD, hbound⟩

/--
Mossel's Lemma 6.1, one-sided, in the paper's parametrization `θ = 1 - γ`: for `P`, `Q` of
variance at most `1`, `0 ≤ ρ < 1` and `0 < ε ≤ 1`, there is `γ ∈ (0,1]` with
`|correlatedDiagonalForm P Q ρ - smoothedCorrelatedDiagonalForm P Q ρ (1 - γ)| ≤ ε`.
-/
theorem exists_gamma_abs_correlated_sub_smoothed_le_of_variance_le_one
    (P Q : MultilinearCoefficientModel n m)
    {ρ ε : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hPvar : P.variance ≤ 1) (hQvar : Q.variance ≤ 1) :
    ∃ γ : ℝ,
      0 < γ ∧ γ ≤ 1 ∧
        |correlatedDiagonalForm P Q ρ -
            smoothedCorrelatedDiagonalForm P Q ρ (1 - γ)| ≤ ε := by
  rcases exists_abs_correlated_sub_smoothed_le_of_variance_le_one
      P Q hρ0 hρ1 hε0 hε1 hPvar hQvar with
    ⟨_D, θ, _hDpos, hθ0, hθlt, _hθle, _hρD, _hθD, hbound⟩
  refine ⟨1 - θ, by linarith, by linarith, ?_⟩
  simpa using hbound

/--
Mossel's Lemma 6.1, two-sided, in the parametrization `θ = 1 - γ`: there is `γ ∈ (0,1]` such
that smoothing both functions by `1 - γ` changes their `ρ`-correlated diagonal form by at most
`ε`.
-/
theorem exists_gamma_abs_correlated_sub_twoSidedSmoothed_le_of_variance_le_one
    (P Q : MultilinearCoefficientModel n m)
    {ρ ε : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hPvar : P.variance ≤ 1) (hQvar : Q.variance ≤ 1) :
    ∃ γ : ℝ,
      0 < γ ∧ γ ≤ 1 ∧
        |correlatedDiagonalForm P Q ρ -
            twoSidedSmoothedCorrelatedDiagonalForm P Q ρ (1 - γ)| ≤ ε := by
  rcases exists_abs_correlated_sub_twoSidedSmoothed_le_of_variance_le_one
      P Q hρ0 hρ1 hε0 hε1 hPvar hQvar with
    ⟨_D, θ, _hDpos, hθ0, hθlt, _hθle, _hρD, _hθD, hbound⟩
  refine ⟨1 - θ, by linarith, by linarith, ?_⟩
  simp [hbound]

/--
Coefficient form of Mossel's Lemma 6.1. For coefficient models `P`, `Q` of variance at most `1`,
`0 ≤ ρ < 1` and `0 < ε ≤ 1`, there is `γ ∈ (0,1]` such that replacing both functions by their
Bonami–Beckner smoothings `T_{1-γ}` (`P.noise (1 - γ)`, `Q.noise (1 - γ)`) changes their
`ρ`-correlated inner product by at most `ε`.
-/
theorem exists_gamma_abs_correlated_sub_correlated_noise_noise_le_of_variance_le_one
    (P Q : MultilinearCoefficientModel n m)
    {ρ ε : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hPvar : P.variance ≤ 1) (hQvar : Q.variance ≤ 1) :
    ∃ γ : ℝ,
      0 < γ ∧ γ ≤ 1 ∧
        |correlatedDiagonalForm P Q ρ -
            correlatedDiagonalForm (P.noise (1 - γ)) (Q.noise (1 - γ)) ρ| ≤ ε := by
  rcases exists_gamma_abs_correlated_sub_twoSidedSmoothed_le_of_variance_le_one
      P Q hρ0 hρ1 hε0 hε1 hPvar hQvar with
    ⟨γ, hγ0, hγ1, hbound⟩
  refine ⟨γ, hγ0, hγ1, ?_⟩
  simpa [twoSidedSmoothedCorrelatedDiagonalForm_eq_correlatedDiagonalForm_noise] using hbound

end MultilinearCoefficientModel

end

end Invariance.Mossel
