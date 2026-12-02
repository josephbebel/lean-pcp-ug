import Invariance.FKMW.Helpers.Arithmetic
import Invariance.FKMW.SmoothError.EnBoundCutoffPow4
open Finset

/-!
# Reducing the term `En/(σ/32)`

With `En = EnBound_prod_triBump_chooseM_cutoffPow4 …` the optimized truncation error at
mollifier indices `kFromSigma σ` and `kFromSigmaPow4 σ`, this file shows
`En / (σ/32) ≤ enReducedCutoffPow4At σ C a b`, that is `Cσ/2 + 192·C·√a/σ` (or `Cσ/2 + 32a/σ`
when `b = 0`), where `a = enSmoothCutoffPow4At …` is the smooth invariance error
`EnSmooth_prod_triBump_mollify` (with `M = 1`) and `b` is `SmoothErrorBudget.value`. The proof
uses the bound of `Invariance.FKMW.SmoothError.EnBoundCutoffPow4` and
`rOut(kFromSigma σ) ≤ σ²/128`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

open CubeGaussian

/-- Under `Var f ≤ 1`, `0 < p ≤ 1/2` with `p = r/n`, `n ≥ d²/(p(1-p))`, `σ > 0` and `C > 0`:
`En / (σ/32) ≤ enReducedCutoffPow4At σ C a b`, where `En` is the optimized truncation error for
`f - E f`, `a = enSmoothCutoffPow4At n p d (τcubeCCC2016 n p d τslice) σ` and
`b = SmoothErrorBudget.value`. -/
lemma EnBound_over_sigma_div_thirtytwo_le_sigma_half_mul_C_add_sqrt_EnSmooth_cutoffPow4
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (τslice σ : ℝ) (hσ_pos : 0 < σ)
    (C : ℝ) (hC_pos : 0 < C) :
    let budget : SmoothErrorBudget n r := smoothErrorBudget n r p C f
    let a : ℝ := enSmoothCutoffPow4At n p d (τcubeCCC2016 n p d τslice) σ
    let En : ℝ :=
      EnBound_prod_triBump_chooseM_cutoffPow4 n r p budget.centered d τslice σ
        ⟨C, le_of_lt hC_pos⟩
    En / (σ / 32) ≤ enReducedCutoffPow4At σ C a budget.value := by
  intro budget a En
  let kPsi : ℕ := kFromSigma σ
  have hσ32_pos : 0 < (σ / 32 : ℝ) := sigma_div_32_pos hσ_pos
  have hσ32_ne : (σ / 32 : ℝ) ≠ 0 := ne_of_gt hσ32_pos

  have hEn_le :
      En ≤ enChooseMSecondMomentBoundAt C kPsi a budget.value := by
    simpa [En, budget, kPsi, a] using
      (EnBound_prod_triBump_chooseM_cutoffPow4_le_of_secondMoment_bounds
        (n := n) (r := r)
        (hrn := hrn) (hn_pos := hn_pos)
        (f := f) (d := d) (hd := hd) (hdeg := hdeg)
        (p := p) (hp := hp) (hp_pos := hp_pos) (hp_lt_one := hp_lt_one) (hp_le_half := hp_le_half)
        (hn_large := hn_large)
        (hVar := hVar)
        (τslice := τslice) (σ := σ) (hσ_pos := hσ_pos)
        (C := C) (hC_pos := hC_pos))

  have hdiv_le : En / (σ / 32) ≤
      enChooseMSecondMomentBoundAt C kPsi a budget.value / (σ / 32) := by
    exact div_le_div_of_nonneg_right hEn_le (le_of_lt hσ32_pos)

  -- The `rOut` term, using `rOut ≤ σ²/128`.
  have hrOut_le :
      (LipschitzSmoothApprox1D.mollifierBump kPsi).rOut ≤ (σ ^ (2 : ℕ)) / 128 := by
    simpa [kPsi] using (rOut_kFromSigma_le_sigma_sq_div_128 (σ := σ) hσ_pos)
  have hrOut_term_le :
      (2 * (C * (LipschitzSmoothApprox1D.mollifierBump kPsi).rOut)) / (σ / 32) ≤ (C * σ) / 2 := by
    -- `2·C·rOut/(σ/32) = 64·C·rOut/σ ≤ 64·C·(σ²/128)/σ = Cσ/2`.
    have hmul_le :
        (64 : ℝ) * C * (LipschitzSmoothApprox1D.mollifierBump kPsi).rOut ≤
          (64 : ℝ) * C * ((σ ^ (2 : ℕ)) / 128) := by
      gcongr
    have hmain :
        (64 : ℝ) * C * (LipschitzSmoothApprox1D.mollifierBump kPsi).rOut / σ ≤
          (64 : ℝ) * C * ((σ ^ (2 : ℕ)) / 128) / σ := by
      exact div_le_div_of_nonneg_right hmul_le (le_of_lt hσ_pos)
    have hsimp :
        (64 : ℝ) * C * ((σ ^ (2 : ℕ)) / 128) / σ = (C * σ) / 2 := by
      have hpow : (σ ^ (2 : ℕ) : ℝ) / σ = σ := by
        simp [pow_two]
      have hfrac : ((64 : ℝ) / 128) = (1 / 2 : ℝ) := by norm_num
      calc
        (64 : ℝ) * C * ((σ ^ (2 : ℕ)) / 128) / σ
            = ((64 : ℝ) / 128) * (C * ((σ ^ (2 : ℕ)) / σ)) := by ring
        _ = (1 / 2 : ℝ) * (C * σ) := by simp [hfrac, hpow]
        _ = (C * σ) / 2 := by ring
    have hLHS :
        (2 * (C * (LipschitzSmoothApprox1D.mollifierBump kPsi).rOut)) / (σ / 32) =
          (64 : ℝ) * C * (LipschitzSmoothApprox1D.mollifierBump kPsi).rOut / σ := by
      field_simp [hσ32_ne]
      ring
    rw [hLHS]
    exact le_trans hmain (by simp [hsimp])

  have hadd :
      enChooseMSecondMomentBoundAt C kPsi a budget.value / (σ / 32)
        =
      (2 * (C * (LipschitzSmoothApprox1D.mollifierBump kPsi).rOut)) / (σ / 32) +
        (if budget.value = 0 then a else 6 * C * Real.sqrt a) / (σ / 32) := by
    simp [enChooseMSecondMomentBoundAt, add_div]

  have hif :
      (if budget.value = 0 then a else 6 * C * Real.sqrt a) / (σ / 32) =
        (if budget.value = 0 then (32 * a / σ) else (192 * C * Real.sqrt a / σ)) := by
    by_cases hb0 : budget.value = 0
    · simp [hb0]
      field_simp [hσ32_ne]
    · simp [hb0]
      field_simp [hσ32_ne]
      ring_nf

  calc
    En / (σ / 32)
        ≤ enChooseMSecondMomentBoundAt C kPsi a budget.value / (σ / 32) := hdiv_le
    _ = (2 * (C * (LipschitzSmoothApprox1D.mollifierBump kPsi).rOut)) / (σ / 32) +
          (if budget.value = 0 then a else 6 * C * Real.sqrt a) / (σ / 32) := by
            simp [hadd]
    _ ≤ (C * σ) / 2 +
          (if budget.value = 0 then a else 6 * C * Real.sqrt a) / (σ / 32) := by
            linarith [hrOut_term_le]
    _ = enReducedCutoffPow4At σ C a budget.value := by
            simp [hif, enReducedCutoffPow4At]

end

end

end

end Invariance.FKMW
