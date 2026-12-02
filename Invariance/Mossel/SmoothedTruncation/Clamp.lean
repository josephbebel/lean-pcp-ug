import Invariance.Mossel.SmoothedTruncation.FromCJ
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A smooth clamp for the product truncation `χ`

This file constructs a smooth scalar approximation of `clamp01`, used for the `χ = truncProd`
half of Theorem 4.2 of Mossel, *Gaussian bounds for noise correlation of functions*.

The construction uses `Real.smoothTransition` at both ends of `[0,1]`, with transition width
`min (λ/2) (1/2)`, so the two transitions never overlap. The result `transitionSmoothClamp λ`
is smooth, takes values in `[0,1]`, and is within `λ` of `clamp01` everywhere. Inserting it into
the general smooth-approximation bounds for `χ` gives a low-degree estimate and a
coefficient-level power-law bound, both assuming the invariance estimate (Theorem 4.1, called CJ
in Lean names) for the smoothed product.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

/-- The transition width `min (λ/2) (1/2)` of the smooth clamp at scale `λ`. -/
def smoothClampWidth (lam : ℝ) : ℝ :=
  min (lam / 2) (1 / 2)

theorem smoothClampWidth_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < smoothClampWidth lam := by
  unfold smoothClampWidth
  exact lt_min (by positivity) (by norm_num)

theorem smoothClampWidth_le_half (lam : ℝ) :
    smoothClampWidth lam ≤ 1 / 2 := by
  unfold smoothClampWidth
  exact min_le_right (lam / 2) (1 / 2)

theorem smoothClampWidth_le_self {lam : ℝ} (hlam : 0 ≤ lam) :
    smoothClampWidth lam ≤ lam := by
  unfold smoothClampWidth
  calc
    min (lam / 2) (1 / 2) ≤ lam / 2 := min_le_left _ _
    _ ≤ lam := by linarith

/--
The smooth clamp with endpoint transition width `δ`:
`x s(x/δ) s((1-x)/δ) + (1 - s((1-x)/δ))`, where `s = Real.smoothTransition`.

For `0 < δ ≤ 1/2`, this equals `0` on `(-∞,0]`, equals `1` on `[1,∞)`, agrees with the identity
on `[δ, 1-δ]`, and stays in `[0,1]`.
-/
def transitionSmoothClampCore (delta x : ℝ) : ℝ :=
  x * Real.smoothTransition (x / delta) *
      Real.smoothTransition ((1 - x) / delta) +
    (1 - Real.smoothTransition ((1 - x) / delta))

/-- The smooth clamp at scale `λ`: `transitionSmoothClampCore` with width `smoothClampWidth λ`. -/
def transitionSmoothClamp (lam x : ℝ) : ℝ :=
  transitionSmoothClampCore (smoothClampWidth lam) x

theorem contDiff_transitionSmoothClampCore
    (delta : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (fun x : ℝ => transitionSmoothClampCore delta x) := by
  unfold transitionSmoothClampCore
  fun_prop

theorem contDiff_transitionSmoothClamp
    (lam : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (fun x : ℝ => transitionSmoothClamp lam x) := by
  unfold transitionSmoothClamp
  exact contDiff_transitionSmoothClampCore (smoothClampWidth lam)

theorem transitionSmoothClampCore_of_nonpos
    {delta x : ℝ} (hdelta0 : 0 < delta) (hdelta_half : delta ≤ 1 / 2)
    (hx : x ≤ 0) :
    transitionSmoothClampCore delta x = 0 := by
  have hleft_arg : x / delta ≤ 0 := by
    field_simp [hdelta0.ne']
    simpa using hx
  have hright_arg : 1 ≤ (1 - x) / delta := by
    field_simp [hdelta0.ne']
    nlinarith
  have hleft : Real.smoothTransition (x / delta) = 0 :=
    Real.smoothTransition.zero_of_nonpos hleft_arg
  have hright : Real.smoothTransition ((1 - x) / delta) = 1 :=
    Real.smoothTransition.one_of_one_le hright_arg
  simp [transitionSmoothClampCore, hleft, hright]

theorem transitionSmoothClampCore_of_one_le
    {delta x : ℝ} (hdelta0 : 0 < delta) (hx : 1 ≤ x) :
    transitionSmoothClampCore delta x = 1 := by
  have hright_arg : (1 - x) / delta ≤ 0 := by
    field_simp [hdelta0.ne']
    simpa using sub_nonpos.mpr hx
  have hright : Real.smoothTransition ((1 - x) / delta) = 0 :=
    Real.smoothTransition.zero_of_nonpos hright_arg
  simp [transitionSmoothClampCore, hright]

theorem transitionSmoothClampCore_range
    {delta : ℝ} (hdelta0 : 0 < delta) (hdelta_half : delta ≤ 1 / 2)
    (x : ℝ) :
    0 ≤ transitionSmoothClampCore delta x ∧
      transitionSmoothClampCore delta x ≤ 1 := by
  by_cases hx0 : x ≤ 0
  · rw [transitionSmoothClampCore_of_nonpos hdelta0 hdelta_half hx0]
    exact ⟨by norm_num, by norm_num⟩
  by_cases hx1 : 1 ≤ x
  · rw [transitionSmoothClampCore_of_one_le hdelta0 hx1]
    exact ⟨by norm_num, by norm_num⟩
  have hx0' : 0 ≤ x := le_of_lt (lt_of_not_ge hx0)
  have hx1' : x ≤ 1 := le_of_lt (lt_of_not_ge hx1)
  let l : ℝ := Real.smoothTransition (x / delta)
  let r : ℝ := Real.smoothTransition ((1 - x) / delta)
  have hl0 : 0 ≤ l := Real.smoothTransition.nonneg _
  have hl1 : l ≤ 1 := Real.smoothTransition.le_one _
  have hr0 : 0 ≤ r := Real.smoothTransition.nonneg _
  have hr1 : r ≤ 1 := Real.smoothTransition.le_one _
  have hxl0 : 0 ≤ x * l := mul_nonneg hx0' hl0
  have hxl1 : x * l ≤ 1 := by
    calc
      x * l ≤ 1 * 1 := mul_le_mul hx1' hl1 hl0 (by norm_num)
      _ = 1 := by ring
  have hnonneg :
      0 ≤ x * l * r + (1 - r) := by
    have hprod : 0 ≤ x * l * r := mul_nonneg hxl0 hr0
    have htail : 0 ≤ 1 - r := sub_nonneg.mpr hr1
    linarith
  have hle :
      x * l * r + (1 - r) ≤ 1 := by
    have hgap : 0 ≤ r * (1 - x * l) :=
      mul_nonneg hr0 (sub_nonneg.mpr hxl1)
    nlinarith
  constructor
  · dsimp [transitionSmoothClampCore, l, r] at hnonneg ⊢
    nlinarith
  · dsimp [transitionSmoothClampCore, l, r] at hle ⊢
    nlinarith

theorem transitionSmoothClamp_range {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    0 ≤ transitionSmoothClamp lam x ∧ transitionSmoothClamp lam x ≤ 1 := by
  unfold transitionSmoothClamp
  exact transitionSmoothClampCore_range
    (smoothClampWidth_pos hlam) (smoothClampWidth_le_half lam) x

theorem abs_clamp01_sub_transitionSmoothClampCore_le
    {delta : ℝ} (hdelta0 : 0 < delta) (hdelta_half : delta ≤ 1 / 2)
    (x : ℝ) :
    |clamp01 x - transitionSmoothClampCore delta x| ≤ delta := by
  by_cases hx0 : x ≤ 0
  · have hclamp : clamp01 x = 0 := by
      unfold clamp01
      rw [max_eq_right hx0, min_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
    rw [hclamp, transitionSmoothClampCore_of_nonpos hdelta0 hdelta_half hx0]
    simpa using hdelta0.le
  by_cases hx1 : 1 ≤ x
  · have hclamp : clamp01 x = 1 := by
      unfold clamp01
      have hx0' : 0 ≤ x := le_trans zero_le_one hx1
      rw [max_eq_left hx0', min_eq_right hx1]
    rw [hclamp, transitionSmoothClampCore_of_one_le hdelta0 hx1]
    simpa using hdelta0.le
  have hx0' : 0 ≤ x := le_of_lt (lt_of_not_ge hx0)
  have hx1' : x ≤ 1 := le_of_lt (lt_of_not_ge hx1)
  have hclamp : clamp01 x = x := clamp01_of_mem_Icc hx0' hx1'
  let l : ℝ := Real.smoothTransition (x / delta)
  let r : ℝ := Real.smoothTransition ((1 - x) / delta)
  have hl0 : 0 ≤ l := Real.smoothTransition.nonneg _
  have hl1 : l ≤ 1 := Real.smoothTransition.le_one _
  have hr0 : 0 ≤ r := Real.smoothTransition.nonneg _
  have hr1 : r ≤ 1 := Real.smoothTransition.le_one _
  by_cases hx_delta : x ≤ delta
  · have hright_arg : 1 ≤ (1 - x) / delta := by
      field_simp [hdelta0.ne']
      nlinarith
    have hright : r = 1 :=
      Real.smoothTransition.one_of_one_le hright_arg
    have hdiff_nonneg : 0 ≤ x - x * l := by
      nlinarith
    have hdiff_le : x - x * l ≤ x := by
      nlinarith
    calc
      |clamp01 x - transitionSmoothClampCore delta x|
          = |x - x * l| := by
          simp [hclamp, transitionSmoothClampCore, l, r, hright]
      _ = x - x * l := abs_of_nonneg hdiff_nonneg
      _ ≤ x := hdiff_le
      _ ≤ delta := hx_delta
  · have hdelta_x : delta ≤ x := le_of_lt (lt_of_not_ge hx_delta)
    have hleft_arg : 1 ≤ x / delta := by
      field_simp [hdelta0.ne']
      exact hdelta_x
    have hleft : l = 1 :=
      Real.smoothTransition.one_of_one_le hleft_arg
    by_cases hupper : 1 - delta ≤ x
    · have hgap_nonneg : 0 ≤ x * r + (1 - r) - x := by
        have hterm_nonneg : 0 ≤ (1 - r) * (1 - x) :=
          mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hx1')
        nlinarith
      have hgap_le : x * r + (1 - r) - x ≤ 1 - x := by
        nlinarith
      have hone_sub_le_delta : 1 - x ≤ delta := by
        linarith
      calc
        |clamp01 x - transitionSmoothClampCore delta x|
            = |x - (x * r + (1 - r))| := by
              simp [hclamp, transitionSmoothClampCore, l, r, hleft]
        _ = x * r + (1 - r) - x := by
              rw [abs_of_nonpos (by nlinarith [hgap_nonneg])]
              ring
        _ ≤ 1 - x := hgap_le
        _ ≤ delta := hone_sub_le_delta
    · have hx_upper : x ≤ 1 - delta := le_of_lt (lt_of_not_ge hupper)
      have hright_arg : 1 ≤ (1 - x) / delta := by
        field_simp [hdelta0.ne']
        linarith
      have hright : r = 1 :=
        Real.smoothTransition.one_of_one_le hright_arg
      rw [hclamp]
      simp [transitionSmoothClampCore, l, r, hleft, hright]
      exact hdelta0.le

theorem abs_clamp01_sub_transitionSmoothClamp_le
    {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    |clamp01 x - transitionSmoothClamp lam x| ≤ lam := by
  unfold transitionSmoothClamp
  exact (abs_clamp01_sub_transitionSmoothClampCore_le
    (smoothClampWidth_pos hlam) (smoothClampWidth_le_half lam) x).trans
      (smoothClampWidth_le_self hlam.le)

namespace FiniteProbabilityMass

variable {ΩR ΩS : Type*} [Fintype ΩR] [Fintype ΩS]

/--
Low-degree estimate for `χ = truncProd` with the smooth clamp `transitionSmoothClamp`. If
`A ≥ 1`, `τ > 0`, and for every `λ > 0` the averages of the smoothed product under the two laws
differ by at most `C₁ A^d λ^{-2} √τ`, then the averages of `χ` differ by at most
`(2k + C₁) A^d τ^{1/6}`.
-/
theorem abs_avg_truncProd_twoMass_le_of_transitionSmoothClamp_cj
    {k d : ℕ}
    (PR : FiniteProbabilityMass ΩR) (PS : FiniteProbabilityMass ΩS)
    (R : ΩR → Fin k → ℝ) (S : ΩS → Fin k → ℝ)
    {C₁ A τ : ℝ}
    (hA : 1 ≤ A) (hτ : 0 < τ)
    (hcj : ∀ lam : ℝ, 0 < lam →
      |PR.avg (fun x : ΩR => truncProdSmoothApprox transitionSmoothClamp lam (R x)) -
          PS.avg (fun x : ΩS => truncProdSmoothApprox transitionSmoothClamp lam (S x))|
        ≤ C₁ * A ^ d * ((1 / lam ^ (2 : ℕ)) * Real.sqrt τ)) :
    |PR.avg (fun x : ΩR => truncProd (R x)) -
        PS.avg (fun x : ΩS => truncProd (S x))|
      ≤ (2 * (k : ℝ) + C₁) * A ^ d * τ ^ (1 / 6 : ℝ) := by
  have h :=
    abs_avg_truncProd_twoMass_le_of_scalarSmoothApproximation_cj
      PR PS R S transitionSmoothClamp
      (C₀ := 1) (C₁ := C₁) (A := A) (τ := τ)
      (by norm_num) hA hτ
      (fun lam hlam t => transitionSmoothClamp_range hlam t)
      (fun lam hlam t => by
        simpa using abs_clamp01_sub_transitionSmoothClamp_le hlam t)
      hcj
  simpa [mul_assoc] using h

end FiniteProbabilityMass

namespace VectorMultilinearCoefficientModel

variable {ΩR ΩS : Type*} [Fintype ΩR] [Fintype ΩS]
variable {m n k : ℕ}

/--
Coefficient-level power-law bound for `χ = truncProd` with the smooth clamp
`transitionSmoothClamp`. For `A > 1`, `K ≥ log A + 1` and `C₁ ≥ 0` there are `c, C > 0` such
that, for `0 < γ < 1`, `0 < τ < 1/2` and `d = smoothedTruncationPowerDegree c K τ`: if for every
`λ > 0` the averages of the smoothed product of the degree-`≤ d` part under the two laws differ
by at most `C₁ A^d λ^{-2} √τ`, and the high-degree variance is at most `e^{-2γd}`, then the
averages of `χ(Q)` differ by at most `C τ^{cγ/K}`.
-/
theorem abs_avg_truncProd_tensorPrefixEval_twoMass_le_powerLaw_of_transitionSmoothClamp_cj
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (PR : ℕ → FiniteProbabilityMass ΩR)
    (PS : ℕ → FiniteProbabilityMass ΩS)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {A K C₁ : ℝ} (hA : 1 < A) (hK : Real.log A + 1 ≤ K)
    (hC₁ : 0 ≤ C₁) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ γ τ : ℝ,
        0 < γ →
        γ < 1 →
        0 < τ →
        τ < 1 / 2 →
        let d := smoothedTruncationPowerDegree c K τ
        (∀ lam : ℝ, 0 < lam →
          |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
              (fun x : NonemptyTensorPowerType ΩR n =>
                truncProdSmoothApprox transitionSmoothClamp lam
                  (Q.lowDegreeTensorPrefixEval PR ER d x)) -
            (FiniteProbabilityMass.tensorPrefixMass PS n).avg
              (fun x : NonemptyTensorPowerType ΩS n =>
                truncProdSmoothApprox transitionSmoothClamp lam
                  (Q.lowDegreeTensorPrefixEval PS ES d x))|
            ≤ C₁ * A ^ d * ((1 / lam ^ (2 : ℕ)) * Real.sqrt τ)) →
        Q.highDegreeVariance d ≤ (Real.exp (-γ * d)) ^ (2 : ℕ) →
        |(FiniteProbabilityMass.tensorPrefixMass PR n).avg
            (fun x : NonemptyTensorPowerType ΩR n =>
              truncProd (Q.tensorPrefixEval PR ER x)) -
          (FiniteProbabilityMass.tensorPrefixMass PS n).avg
            (fun x : NonemptyTensorPowerType ΩS n =>
              truncProd (Q.tensorPrefixEval PS ES x))|
          ≤ C * τ ^ (c * γ / K) := by
  exact Q.abs_avg_truncProd_tensorPrefixEval_twoMass_le_powerLaw_of_scalarSmooth_cj
    PR PS ER ES transitionSmoothClamp
    (C₀ := 1) (C₁ := C₁) hA hK (by norm_num) hC₁
    (fun lam hlam t => transitionSmoothClamp_range hlam t)
    (fun lam hlam t => by
      simpa using abs_clamp01_sub_transitionSmoothClamp_le hlam t)

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
