import Invariance.FKMW.Sigma.Choice
import Mathlib.Analysis.MeanInequalitiesPow
open Finset

/-!
# Algebra of the cutoff width `σ`

`Real.rpow` identities and inequalities for the cutoff width `sigmaPaper p d τ n` of the proof of
the invariance theorem of Filmus–Kindler–Mossel–Wimmer. The main result,
`sigmaPaper_mul_d_rpow_one_half_le_paperRate`, bounds `σ · d^{1/2}` by the rate
`ρ_p^{d/5} (τ^{1/30} + n^{-1/60}) d^{3/10}`, with `ρ_p = CubeGaussian.replaceOnK p`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

open CubeGaussian

lemma sum_tau_rpow_add_n_rpow_nonneg {τ : ℝ} {n : ℕ} (hτ_nonneg : 0 ≤ τ) :
    0 ≤ τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24) := by
  have hτ : 0 ≤ τ ^ ((1 : ℝ) / 12) := by
    simpa using Real.rpow_nonneg hτ_nonneg ((1 : ℝ) / 12)
  have hn : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 24) :=
    Real.rpow_nonneg (by exact_mod_cast (Nat.zero_le n)) (-(1 : ℝ) / 24)
  exact add_nonneg hτ hn

lemma sigmaPaper_mul_d_rpow_one_half
    {p τ : ℝ} {n d : ℕ}
    (hd_pos : 0 < d) :
    sigmaPaper p d τ n * (d : ℝ) ^ ((1 : ℝ) / 2) =
      (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) *
          (τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5) *
        (d : ℝ) ^ ((3 : ℝ) / 10) := by
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  -- `d^(1/2) / d^(1/5) = d^(3/10)`.
  have hd_ratio :
      (d : ℝ) ^ ((1 : ℝ) / 2) / (d : ℝ) ^ ((1 : ℝ) / 5) = (d : ℝ) ^ ((3 : ℝ) / 10) := by
    have h := (Real.rpow_sub hd_posR ((1 : ℝ) / 2) ((1 : ℝ) / 5)).symm
    have hexp : ((2 : ℝ)⁻¹ - (5 : ℝ)⁻¹) = (3 : ℝ) / 10 := by norm_num
    -- Normalize `1/2` and `1/5` to `2⁻¹` and `5⁻¹` to match simp's normal form.
    simpa [one_div, hexp] using h
  -- Expand `sigmaPaper`.
  dsimp [sigmaPaper]
  -- Rewrite `(X / D) * Y` as `X * (Y / D)` without triggering `simp`-cancellation.
  set X : ℝ :=
    (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) *
      (τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5)
  set D : ℝ := (d : ℝ) ^ ((1 : ℝ) / 5)
  set Y : ℝ := (d : ℝ) ^ ((1 : ℝ) / 2)
  have hrewrite : X / D * Y = X * (Y / D) := by
    calc
      X / D * Y = X * Y / D := by simpa [div_eq_mul_inv, mul_assoc] using (div_mul_eq_mul_div X D Y)
      _ = X * (Y / D) := by simpa [mul_assoc] using (mul_div_assoc X Y D)
  calc
    X / D * Y = X * (Y / D) := hrewrite
    _ = X * (d : ℝ) ^ ((3 : ℝ) / 10) := by
          -- `Y/D = d^(3/10)`
          simpa [X, D, Y] using congrArg (fun t : ℝ => X * t) hd_ratio
    _ = (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) *
          (τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5) *
        (d : ℝ) ^ ((3 : ℝ) / 10) := by
          simp [X, mul_comm]

lemma tau_plus_n_rpow_rpow_two_fifths_le
    {τ : ℝ} {n : ℕ}
    (hτ_nonneg : 0 ≤ τ) :
    (τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5)
      ≤ τ ^ ((1 : ℝ) / 30) + (n : ℝ) ^ (-(1 : ℝ) / 60) := by
  have hτ12 : 0 ≤ τ ^ ((1 : ℝ) / 12) := by
    simpa using Real.rpow_nonneg hτ_nonneg ((1 : ℝ) / 12)
  have hn24 : 0 ≤ (n : ℝ) ^ (-(1 : ℝ) / 24) :=
    Real.rpow_nonneg (by exact_mod_cast (Nat.zero_le n)) (-(1 : ℝ) / 24)
  -- Use concavity: for `0 ≤ a,b` and `0 ≤ p ≤ 1`, `(a+b)^p ≤ a^p + b^p`.
  have h :=
    (rpow_add_le_add_rpow (ha := hτ12) (hb := hn24) (hp := (by norm_num : (0 : ℝ) ≤ (2 / 5)))
      (hp1 := (by norm_num : (2 / 5 : ℝ) ≤ 1))
      (a := τ ^ ((1 : ℝ) / 12)) (b := (n : ℝ) ^ (-(1 : ℝ) / 24)))
  -- Simplify the powers.
  have hτ_simp :
      (τ ^ ((12 : ℝ)⁻¹)) ^ ((2 : ℝ) / 5) = τ ^ ((30 : ℝ)⁻¹) := by
    have :=
      (Real.rpow_mul (hx := hτ_nonneg) (x := τ) (y := ((12 : ℝ)⁻¹)) (z := ((2 : ℝ) / 5))).symm
    have hexp : ((12 : ℝ)⁻¹) * ((2 : ℝ) / 5) = (30 : ℝ)⁻¹ := by norm_num
    simpa [hexp] using this
  have hn_simp :
      ((n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5) = (n : ℝ) ^ (-(1 : ℝ) / 60) := by
    have hn_nonneg : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
    have :=
      (Real.rpow_mul (hx := hn_nonneg) (x := (n : ℝ)) (y := (-(1 : ℝ) / 24))
          (z := ((2 : ℝ) / 5))).symm
    have hexp : (-(1 : ℝ) / 24) * ((2 : ℝ) / 5) = (-(1 : ℝ) / 60) := by norm_num
    simpa [hexp] using this
  -- Normalize exponents like `1/30` to `30⁻¹`.
  simpa [one_div, hτ_simp, hn_simp] using h

/-- For `d > 0` and `τ ≥ 0`,
`sigmaPaper p d τ n · d^{1/2} ≤ ρ_p^{d/5} (τ^{1/30} + n^{-1/60}) d^{3/10}`,
where `ρ_p = CubeGaussian.replaceOnK p`. -/
lemma sigmaPaper_mul_d_rpow_one_half_le_paperRate
    {p τ : ℝ} {n d : ℕ}
    (hd_pos : 0 < d) (hτ_nonneg : 0 ≤ τ) :
    sigmaPaper p d τ n * (d : ℝ) ^ ((1 : ℝ) / 2) ≤
      (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) *
          (τ ^ ((1 : ℝ) / 30) + (n : ℝ) ^ (-(1 : ℝ) / 60)) *
        (d : ℝ) ^ ((3 : ℝ) / 10) := by
  have hρ_nonneg : 0 ≤ (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) := by
    have hρ_nonneg0 : 0 ≤ CubeGaussian.replaceOnK p :=
      le_trans (by norm_num : (0 : ℝ) ≤ (1 : ℝ)) (one_le_replaceOnK (p0 := p))
    exact Real.rpow_nonneg hρ_nonneg0 _
  have hd_nonneg : 0 ≤ (d : ℝ) ^ ((3 : ℝ) / 10) := by
    exact Real.rpow_nonneg (by exact_mod_cast (Nat.zero_le d)) _
  -- Rewrite the LHS using the exact `σ`-algebra identity, then bound the middle factor.
  have hEq :
      sigmaPaper p d τ n * (d : ℝ) ^ ((1 : ℝ) / 2) =
        (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) *
            (τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5) *
          (d : ℝ) ^ ((3 : ℝ) / 10) :=
    sigmaPaper_mul_d_rpow_one_half (p := p) (τ := τ) (n := n) (d := d) hd_pos
  -- Concavity: `(a+b)^(2/5) ≤ a^(2/5)+b^(2/5)`, specialized to get `τ^(1/30)+n^(-1/60)`.
  have hmid :
      (τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5)
        ≤ τ ^ ((1 : ℝ) / 30) + (n : ℝ) ^ (-(1 : ℝ) / 60) :=
    tau_plus_n_rpow_rpow_two_fifths_le (τ := τ) (n := n) hτ_nonneg
  -- Multiply the middle inequality by nonnegative outer factors.
  have hmul :
      (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) *
            (τ ^ ((1 : ℝ) / 12) + (n : ℝ) ^ (-(1 : ℝ) / 24)) ^ ((2 : ℝ) / 5) *
          (d : ℝ) ^ ((3 : ℝ) / 10)
        ≤
      (CubeGaussian.replaceOnK p) ^ ((d : ℝ) / 5) *
            (τ ^ ((1 : ℝ) / 30) + (n : ℝ) ^ (-(1 : ℝ) / 60)) *
          (d : ℝ) ^ ((3 : ℝ) / 10) := by
    have := mul_le_mul_of_nonneg_left hmid hρ_nonneg
    -- Multiply on the right by `d^(3/10) ≥ 0`.
    have := mul_le_mul_of_nonneg_right this hd_nonneg
    simpa [mul_assoc] using this
  rw [hEq]
  exact hmul

end

end

end

end Invariance.FKMW
