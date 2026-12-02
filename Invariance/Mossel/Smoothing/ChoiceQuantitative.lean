import Invariance.Mossel.Smoothing.Choice
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Explicit smoothing parameter for Mossel's Lemma 6.1

`Invariance.Mossel.Smoothing.Choice` proves that a smoothing parameter for Lemma 6.1 of Mossel,
"Gaussian bounds for noise correlation of functions", exists. The parameter statement of
Theorem 6.3 also needs its size, `γ = Θ(β (1 - ρ) / log(1 / β))`. This file defines the cutoff
degree `D = ⌈log(1/β) / (1 - ρ)⌉ + 1` and the smoothing parameter `γ = β / D`, proves the scalar
bounds on them (in particular `γ ≥ ε (1 - ρ) / (32 log(1/ε))` for `β = ε/4`), and states the
two-sided smoothing estimate of Lemma 6.1 with this `γ`.
-/

namespace Invariance.Mossel

noncomputable section

namespace MultilinearCoefficientModel

variable {n m : ℕ}

/-- The cutoff degree `D = ⌈log(1/β) / (1 - ρ)⌉ + 1` for the quantitative form of Lemma 6.1. -/
def quantitativeSmoothingCutoffDegree (ρ β : ℝ) : ℕ :=
  Nat.ceil (Real.log (1 / β) / (1 - ρ)) + 1

/-- The smoothing parameter `γ = β / D`, with `D = quantitativeSmoothingCutoffDegree ρ β`. -/
def quantitativeSmoothingGamma (ρ β : ℝ) : ℝ :=
  β / (quantitativeSmoothingCutoffDegree ρ β : ℝ)

/-- The explicit cutoff degree is positive. -/
lemma quantitativeSmoothingCutoffDegree_pos (ρ β : ℝ) :
    0 < quantitativeSmoothingCutoffDegree ρ β := by
  unfold quantitativeSmoothingCutoffDegree
  omega

/--
For `0 < ρ < 1` and `β > 0`, the cutoff degree satisfies `ρ^D ≤ β`.
-/
lemma pow_quantitativeSmoothingCutoffDegree_le
    {ρ β : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hβ0 : 0 < β) :
    ρ ^ quantitativeSmoothingCutoffDegree ρ β ≤ β := by
  let D : ℕ := quantitativeSmoothingCutoffDegree ρ β
  change ρ ^ D ≤ β
  have hden : 0 < 1 - ρ := by linarith
  have hDnonneg : 0 ≤ (D : ℝ) := by positivity
  have hD_ge :
      Real.log (1 / β) / (1 - ρ) ≤ (D : ℝ) := by
    calc
      Real.log (1 / β) / (1 - ρ)
          ≤ (Nat.ceil (Real.log (1 / β) / (1 - ρ)) : ℝ) := Nat.le_ceil _
      _ ≤ (D : ℝ) := by
          dsimp [D, quantitativeSmoothingCutoffDegree]
          exact_mod_cast Nat.le_succ _
  have hmul_ge : Real.log (1 / β) ≤ (D : ℝ) * (1 - ρ) := by
    have h := mul_le_mul_of_nonneg_right hD_ge hden.le
    have hcancel :
        Real.log (1 / β) / (1 - ρ) * (1 - ρ) =
          Real.log (1 / β) := by
      field_simp [hden.ne']
    linarith
  have hlogρ : Real.log ρ ≤ -(1 - ρ) := by
    have h := Real.log_le_sub_one_of_pos hρ0
    linarith
  have hDlog :
      (D : ℝ) * Real.log ρ ≤ -((D : ℝ) * (1 - ρ)) := by
    have h := mul_le_mul_of_nonneg_left hlogρ hDnonneg
    nlinarith
  have hlogβ_eq : -Real.log (1 / β) = Real.log β := by
    simp [one_div, Real.log_inv]
  have hmain_exp : (D : ℝ) * Real.log ρ ≤ Real.log β := by
    calc
      (D : ℝ) * Real.log ρ ≤ -((D : ℝ) * (1 - ρ)) := hDlog
      _ ≤ -Real.log (1 / β) := by linarith
      _ = Real.log β := hlogβ_eq
  have hpow_eq : ρ ^ D = Real.exp ((D : ℝ) * Real.log ρ) := by
    rw [← Real.rpow_natCast]
    rw [Real.rpow_def_of_pos hρ0]
    ring_nf
  rw [hpow_eq]
  calc
    Real.exp ((D : ℝ) * Real.log ρ) ≤ Real.exp (Real.log β) :=
      Real.exp_le_exp.mpr hmain_exp
    _ = β := Real.exp_log hβ0

/-- Positivity of the explicit Bonami smoothing parameter. -/
lemma quantitativeSmoothingGamma_pos
    {ρ β : ℝ} (hβ0 : 0 < β) :
    0 < quantitativeSmoothingGamma ρ β := by
  unfold quantitativeSmoothingGamma
  exact div_pos hβ0
    (Nat.cast_pos.mpr (quantitativeSmoothingCutoffDegree_pos ρ β))

/-- For `β ≥ 0`, the smoothing parameter satisfies `γ ≤ β`. -/
lemma quantitativeSmoothingGamma_le_beta
    {ρ β : ℝ} (hβ0 : 0 ≤ β) :
    quantitativeSmoothingGamma ρ β ≤ β := by
  unfold quantitativeSmoothingGamma
  have hDpos :
      0 < (quantitativeSmoothingCutoffDegree ρ β : ℝ) :=
    Nat.cast_pos.mpr (quantitativeSmoothingCutoffDegree_pos ρ β)
  have hDone :
      (1 : ℝ) ≤ quantitativeSmoothingCutoffDegree ρ β := by
    exact_mod_cast
      Nat.succ_le_of_lt (quantitativeSmoothingCutoffDegree_pos ρ β)
  rw [div_le_iff₀ hDpos]
  nlinarith [mul_le_mul_of_nonneg_left hDone hβ0]

/-- For `0 ≤ β < 1`, the smoothing parameter satisfies `γ < 1`. -/
lemma quantitativeSmoothingGamma_lt_one
    {ρ β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    quantitativeSmoothingGamma ρ β < 1 := by
  have hγ_le : quantitativeSmoothingGamma ρ β ≤ β := by
    exact quantitativeSmoothingGamma_le_beta hβ0
  linarith

/--
Lower bound on the smoothing parameter: for `ρ < 1` and `0 < β ≤ 1`,
`β (1 - ρ) / (log(1/β) + 2(1 - ρ)) ≤ γ`.

This is the scalar content of the paper's `γ = Θ(β (1 - ρ) / log(1 / β))`; the extra
`2 (1 - ρ)` in the denominator comes from the ceiling in `D`.
-/
lemma quantitativeSmoothingGamma_lower_bound
    {ρ β : ℝ} (hρ1 : ρ < 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    β * (1 - ρ) / (Real.log (1 / β) + 2 * (1 - ρ))
      ≤ quantitativeSmoothingGamma ρ β := by
  let D : ℕ := quantitativeSmoothingCutoffDegree ρ β
  unfold quantitativeSmoothingGamma
  change β * (1 - ρ) / (Real.log (1 / β) + 2 * (1 - ρ)) ≤ β / (D : ℝ)
  have hdenρ : 0 < 1 - ρ := by linarith
  have hloginv_nonneg : 0 ≤ Real.log (1 / β) := by
    have hone_le : 1 ≤ 1 / β := by
      rw [le_div_iff₀ hβ0]
      simpa using hβ1
    exact Real.log_nonneg hone_le
  have hdenbig : 0 < Real.log (1 / β) + 2 * (1 - ρ) := by
    nlinarith
  have hDpos : 0 < (D : ℝ) :=
    Nat.cast_pos.mpr (by
      dsimp [D]
      exact quantitativeSmoothingCutoffDegree_pos ρ β)
  have hratio_nonneg :
      0 ≤ Real.log (1 / β) / (1 - ρ) := by
    positivity
  have hceil_lt :
      (Nat.ceil (Real.log (1 / β) / (1 - ρ)) : ℝ)
        < Real.log (1 / β) / (1 - ρ) + 1 :=
    Nat.ceil_lt_add_one (a := Real.log (1 / β) / (1 - ρ)) hratio_nonneg
  have hD_lt :
      (D : ℝ) <
        Real.log (1 / β) / (1 - ρ) + 2 := by
    have hD_eq :
        (D : ℝ) =
          (Nat.ceil (Real.log (1 / β) / (1 - ρ)) : ℝ) + 1 := by
      dsimp [D, quantitativeSmoothingCutoffDegree]
      norm_num
    linarith
  have hD_mul_lt :
      (D : ℝ) * (1 - ρ) <
        Real.log (1 / β) + 2 * (1 - ρ) := by
    have h := mul_lt_mul_of_pos_right hD_lt hdenρ
    have hcancel :
        (Real.log (1 / β) / (1 - ρ) + 2) * (1 - ρ) =
          Real.log (1 / β) + 2 * (1 - ρ) := by
      field_simp [hdenρ.ne']
    calc
      (D : ℝ) * (1 - ρ)
          < (Real.log (1 / β) / (1 - ρ) + 2) * (1 - ρ) := h
      _ = Real.log (1 / β) + 2 * (1 - ρ) := hcancel
  have hD_mul_le :
      (D : ℝ) * (1 - ρ) ≤
        Real.log (1 / β) + 2 * (1 - ρ) :=
    le_of_lt hD_mul_lt
  rw [div_le_div_iff₀ hdenbig hDpos]
  nlinarith

/--
Lower bound on the smoothing parameter for `β = ε / 4`: for `0 < ε ≤ 1/2` and `0 ≤ ρ < 1`,
`ε (1 - ρ) / (32 log(1/ε)) ≤ γ`. The constant `32` is not optimized; it gives a concrete form
of the `Θ(...)` scale in Mossel's Lemma 6.1.
-/
lemma quantitativeSmoothingGamma_eps_quarter_lower_bound
    {ρ ε : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hε0 : 0 < ε) (hεhalf : ε ≤ 1 / 2) :
    ε * (1 - ρ) / (32 * Real.log (1 / ε)) ≤
      quantitativeSmoothingGamma ρ (ε / 4) := by
  let L : ℝ := Real.log (1 / ε)
  let den : ℝ := Real.log (1 / (ε / 4)) + 2 * (1 - ρ)
  have hβ0 : 0 < ε / 4 := by positivity
  have hβ1 : ε / 4 ≤ 1 := by linarith
  have hbase :
      (ε / 4) * (1 - ρ) / den ≤
        quantitativeSmoothingGamma ρ (ε / 4) := by
    simpa [den] using
      quantitativeSmoothingGamma_lower_bound
        (ρ := ρ) (β := ε / 4) hρ1 hβ0 hβ1
  have htwo_le_inv : (2 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε0]
    nlinarith
  have hL_ge_log2 : Real.log 2 ≤ L := by
    dsimp [L]
    exact Real.log_le_log (by norm_num) htwo_le_inv
  have hhalf_le_log2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    exact le_of_lt
      (lt_trans (by norm_num : (1 / 2 : ℝ) < 0.6931471803)
        Real.log_two_gt_d9)
  have hLhalf : (1 / 2 : ℝ) ≤ L := hhalf_le_log2.trans hL_ge_log2
  have hLpos : 0 < L := by linarith
  have hlog4div : Real.log (4 / ε) ≤ 3 * L := by
    have harg : 4 / ε ≤ (1 / ε) ^ (3 : ℕ) := by
      field_simp [hε0.ne']
      nlinarith [hε0, hεhalf]
    have hpos : 0 < 4 / ε := by positivity
    have hlog := Real.log_le_log hpos harg
    have hpow :
        Real.log ((1 / ε) ^ (3 : ℕ)) = 3 * Real.log (1 / ε) := by
      rw [Real.log_pow]
      norm_num
    simpa [hpow, L] using hlog
  have hlog_eq : Real.log (1 / (ε / 4)) = Real.log (4 / ε) := by
    congr 1
    field_simp [hε0.ne']
  have hden_bound : den ≤ 7 * L := by
    have htail : 2 * (1 - ρ) ≤ 4 * L := by
      have hρle : 1 - ρ ≤ 1 := by linarith
      nlinarith
    dsimp [den]
    rw [hlog_eq]
    linarith
  have hden_pos : 0 < den := by
    dsimp [den]
    have hlog_nonneg : 0 ≤ Real.log (1 / (ε / 4)) := by
      have hone_le : 1 ≤ 1 / (ε / 4) := by
        field_simp [hε0.ne']
        nlinarith
      exact Real.log_nonneg hone_le
    nlinarith
  have hleft_le_base :
      ε * (1 - ρ) / (32 * L) ≤ (ε / 4) * (1 - ρ) / den := by
    have hnumer_nonneg : 0 ≤ ε * (1 - ρ) := by nlinarith
    have hden32 : 0 < 32 * L := by nlinarith
    rw [div_le_div_iff₀ hden32 hden_pos]
    nlinarith
  exact le_trans hleft_le_base hbase

/--
For `0 < ρ < 1` and `0 < β ≤ 1`, the cutoff degree `D` and `θ = 1 - γ` satisfy `D > 0`,
`0 ≤ θ < 1`, `ρ^D ≤ β` and `1 - θ^D ≤ β`, the hypotheses of the coefficient-level smoothing
lemma.
-/
lemma quantitativeSmoothingTheta_spec
    {ρ β : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    let D : ℕ := quantitativeSmoothingCutoffDegree ρ β
    let θ : ℝ := 1 - quantitativeSmoothingGamma ρ β
    0 < D ∧ 0 ≤ θ ∧ θ < 1 ∧ θ ≤ 1 ∧
      ρ ^ D ≤ β ∧ 1 - θ ^ D ≤ β := by
  let D : ℕ := quantitativeSmoothingCutoffDegree ρ β
  let θ : ℝ := 1 - quantitativeSmoothingGamma ρ β
  have hDpos : 0 < D := by
    dsimp [D]
    exact quantitativeSmoothingCutoffDegree_pos ρ β
  have hθ_eq : θ = 1 - β / (D : ℝ) := by
    dsimp [θ, D, quantitativeSmoothingGamma]
  have hθbase :=
    one_sub_smoothingTheta_pow_le
      (ε := β) (D := D) hβ0 hβ1 hDpos
  have hρD : ρ ^ D ≤ β := by
    simpa [D] using
      pow_quantitativeSmoothingCutoffDegree_le hρ0 hρ1 hβ0
  refine ⟨hDpos, ?_, ?_, ?_, hρD, ?_⟩
  · simpa [θ, hθ_eq] using hθbase.1
  · simpa [θ, hθ_eq] using hθbase.2.1
  · simpa [θ, hθ_eq] using hθbase.2.2.1
  · simpa [θ, hθ_eq, D] using hθbase.2.2.2

/--
Two-sided smoothing estimate of Lemma 6.1 with the explicit parameter: for coefficient models of
variance at most `1`, `0 < ρ < 1` and `0 < β ≤ 1`, smoothing both by `1 - γ` changes the
`ρ`-correlated diagonal form by at most `2β`.
-/
theorem abs_correlated_sub_twoSidedSmoothed_le_of_quantitativeSmoothingGamma
    (P Q : MultilinearCoefficientModel n m)
    {ρ β : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hPvar : P.variance ≤ 1) (hQvar : Q.variance ≤ 1) :
    |correlatedDiagonalForm P Q ρ -
        twoSidedSmoothedCorrelatedDiagonalForm P Q ρ
          (1 - quantitativeSmoothingGamma ρ β)| ≤ 2 * β := by
  let D : ℕ := quantitativeSmoothingCutoffDegree ρ β
  let θ : ℝ := 1 - quantitativeSmoothingGamma ρ β
  have hspec := quantitativeSmoothingTheta_spec hρ0 hρ1 hβ0 hβ1
  have hθ0 : 0 ≤ θ := by
    simpa [D, θ] using hspec.2.1
  have hθ1 : θ ≤ 1 := by
    simpa [D, θ] using hspec.2.2.2.1
  have hρD : ρ ^ D ≤ β := by
    simpa [D, θ] using hspec.2.2.2.2.1
  have hθD : 1 - θ ^ D ≤ β := by
    simpa [D, θ] using hspec.2.2.2.2.2
  simpa [D, θ] using
    abs_correlated_sub_twoSidedSmoothed_le_of_cutoff_of_variance_le_one
      P Q hρ0.le hρ1.le hθ0 hθ1 hρD hθD hPvar hQvar

/--
The estimate of `abs_correlated_sub_twoSidedSmoothed_le_of_quantitativeSmoothingGamma` with
`β = ε / 4`: for `0 < ε ≤ 1`, the error is at most `ε / 2`.
-/
theorem abs_correlated_sub_twoSidedSmoothed_le_eps_half_of_quantitativeSmoothingGamma
    (P Q : MultilinearCoefficientModel n m)
    {ρ ε : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hPvar : P.variance ≤ 1) (hQvar : Q.variance ≤ 1) :
    |correlatedDiagonalForm P Q ρ -
        twoSidedSmoothedCorrelatedDiagonalForm P Q ρ
          (1 - quantitativeSmoothingGamma ρ (ε / 4))| ≤ ε / 2 := by
  have hβ0 : 0 < ε / 4 := by positivity
  have hβ1 : ε / 4 ≤ 1 := by linarith
  have h :=
    abs_correlated_sub_twoSidedSmoothed_le_of_quantitativeSmoothingGamma
      P Q hρ0 hρ1 hβ0 hβ1 hPvar hQvar
  linarith

end MultilinearCoefficientModel

end

end Invariance.Mossel
