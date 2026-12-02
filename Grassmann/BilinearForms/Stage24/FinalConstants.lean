import Grassmann.BilinearForms.Stage24.TwoRowRealization

/-!
# Row width two: the final constants

This file fixes the parameters of the explicit-constant stability theorem in row width two
(`exists_cross_hammingDistance_le_stage24`) as functions of `r = ε^{1/4}`, where `ε` bounds the
high-rank Fourier tail, and checks the arithmetic of the case with one active ruling component:
for `0 ≤ r ≤ 10⁻³` the hypotheses `ρ ≤ 1/4` and `E ≤ 1` of the cross-rounding lemma hold and its
bound `8E + ρ` is at most `1000 r`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The bound `delta = 8 r² = 8 √ε` on the `L²` distance from `g` to its additive model. -/
def stage24Delta (r : ℝ) : ℝ := 8 * r ^ 2

/-- The phase-type parameter `eta = 16 r² = 16 √ε`. -/
def stage24Eta (r : ℝ) : ℝ := 16 * r ^ 2

/-- The error `40 r = 10 √eta = 40 ε^{1/4}` of the affine Walsh model of an inactive ruling
component. -/
def stage24InactiveError (r : ℝ) : ℝ := 40 * r

/-- The error `rho = √110 · eta + 2 · 40 r` in the gap-pinning bounds `|2|β| - 1| ≤ rho` of the
case of one active component. -/
def stage24Rho (r : ℝ) : ℝ :=
  Real.sqrt 110 * stage24Eta r + 2 * stage24InactiveError r

/-- The `L²` error `E = delta + 2 · 40 r` of the real model in the case of one active component. -/
def stage24OneActiveError (r : ℝ) : ℝ :=
  stage24Delta r + 2 * stage24InactiveError r

/-- Final constants: for `0 ≤ r ≤ 10⁻³`, `0 ≤ rho ≤ 1/4`, `0 ≤ E ≤ 1` and `8E + rho ≤ 1000 r`. -/
theorem stage24_finalConstants (r : ℝ) (hrNonneg : 0 ≤ r) (hr : r ≤ 1 / 1000) :
    0 ≤ stage24Rho r ∧ stage24Rho r ≤ 1 / 4 ∧
      0 ≤ stage24OneActiveError r ∧ stage24OneActiveError r ≤ 1 ∧
      8 * stage24OneActiveError r + stage24Rho r ≤ 1000 * r := by
  have hsqrtNonneg : 0 ≤ Real.sqrt 110 := Real.sqrt_nonneg _
  have hsqrtSq : Real.sqrt 110 ^ 2 = 110 := Real.sq_sqrt (by norm_num)
  have hsqrtLe : Real.sqrt 110 ≤ 11 := by
    nlinarith [sq_nonneg (Real.sqrt 110 - 11)]
  have hrSq : r ^ 2 ≤ r / 1000 := by
    have hproduct : 0 ≤ r * (1 / 1000 - r) :=
      mul_nonneg hrNonneg (sub_nonneg.mpr hr)
    nlinarith
  constructor
  · unfold stage24Rho stage24Eta stage24InactiveError
    positivity
  constructor
  · unfold stage24Rho stage24Eta stage24InactiveError
    have hetaNonneg : 0 ≤ 16 * r ^ 2 :=
      mul_nonneg (show (0 : ℝ) ≤ 16 by norm_num) (sq_nonneg r)
    nlinarith [mul_le_mul_of_nonneg_right hsqrtLe hetaNonneg]
  constructor
  · unfold stage24OneActiveError stage24Delta stage24InactiveError
    positivity
  constructor
  · unfold stage24OneActiveError stage24Delta stage24InactiveError
    nlinarith
  · unfold stage24OneActiveError stage24Delta stage24InactiveError
    unfold stage24Rho stage24Eta stage24InactiveError
    have hetaNonneg : 0 ≤ 16 * r ^ 2 := mul_nonneg (by norm_num) (sq_nonneg r)
    have hsqrtEta : Real.sqrt 110 * (16 * r ^ 2) ≤ 11 * (16 * r ^ 2) :=
      mul_le_mul_of_nonneg_right hsqrtLe hetaNonneg
    nlinarith

/-- `stage24_finalConstants` at `r = ε^{1/4}` (written `√(√ε)`), for `0 ≤ ε ≤ 10⁻¹²`. -/
theorem stage24_finalConstants_sqrt_sqrt (epsilon : ℝ) (hepsilon : 0 ≤ epsilon)
    (hsmall : epsilon ≤ 1 / 1000000000000) :
    0 ≤ stage24Rho (Real.sqrt (Real.sqrt epsilon)) ∧
      stage24Rho (Real.sqrt (Real.sqrt epsilon)) ≤ 1 / 4 ∧
      0 ≤ stage24OneActiveError (Real.sqrt (Real.sqrt epsilon)) ∧
      stage24OneActiveError (Real.sqrt (Real.sqrt epsilon)) ≤ 1 ∧
      8 * stage24OneActiveError (Real.sqrt (Real.sqrt epsilon)) +
        stage24Rho (Real.sqrt (Real.sqrt epsilon)) ≤
          1000 * Real.sqrt (Real.sqrt epsilon) := by
  let s := Real.sqrt epsilon
  let r := Real.sqrt s
  have hsNonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hrNonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hsSq : s ^ 2 = epsilon := Real.sq_sqrt hepsilon
  have hrSq : r ^ 2 = s := Real.sq_sqrt hsNonneg
  have hrSmall : r ≤ 1 / 1000 := by
    by_contra hnot
    have hrLarge : 1 / 1000 < r := lt_of_not_ge hnot
    have hrSqLarge : (1 : ℝ) / 1000000 < r ^ 2 := by
      nlinarith [sq_nonneg (r - 1 / 1000)]
    have hsLarge : (1 : ℝ) / 1000000 < s := by linarith
    have hsSqLarge : (1 : ℝ) / 1000000000000 < s ^ 2 := by
      nlinarith [sq_nonneg (s - 1 / 1000000)]
    linarith
  exact stage24_finalConstants r hrNonneg hrSmall

end
end Grassmann.BilinearForms
