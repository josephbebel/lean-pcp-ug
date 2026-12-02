import PCP.RazSafra.LowDimensions

/-!
# Reduction of the Raz–Safra plane-pair bound to the higher-dimensional case

The existing low-dimensional theorems settle dimensions at most three.
For higher dimensions the bound is automatic when `alphaPlus ≥ 1`.
-/

namespace PCP.RazSafra

open Probability

universe u

/-- The nontrivial higher-dimensional case of the impermissible accepting-pair
bound in the Raz–Safra plane test. -/
def HighDimPlanePairEstimate : Prop :=
  ∀ (K : Type u) [Field K] [Fintype K] [DecidableEq K]
    (d r : ℕ) (T : RS97PlaneSet K d → MvPolynomial (Fin 2) K) {δ : ℝ},
    4 ≤ d → alphaPlus (F := K) r < 1 → RS97PlaneSetTableDegreeLE T r → 0 ≤ δ →
      rs97PlaneSetImpermissibleAcceptProb (r := r) T δ ≤
        64 * (rs97ErrorScalePlus (F := K) d r 4 + δ)

/-- The plane-pair estimate in all dimensions, given the nontrivial
higher-dimensional bound. -/
theorem rs97_theorem9_of_highDimPlanePairEstimate
    (hHigh : HighDimPlanePairEstimate.{u})
    {K : Type u} [Field K] [Fintype K] [DecidableEq K]
    {d r : ℕ} (T : RS97PlaneSet K d → MvPolynomial (Fin 2) K) {δ : ℝ}
    (hT : RS97PlaneSetTableDegreeLE T r) (hδ : 0 ≤ δ) :
    rs97PlaneSetImpermissibleAcceptProb (r := r) T δ ≤
      64 * (rs97ErrorScalePlus (F := K) d r 4 + δ) := by
  by_cases hd : d < 2
  · exact rs97_theorem9_dimLt2_errorScalePlus_explicit hd 4 r T hT hδ
  by_cases hα : alphaPlus (F := K) r < 1
  · by_cases h3 : d ≤ 3
    · have hd23 : d = 2 ∨ d = 3 := by omega
      have hbase := rs97_theorem9_dim2_or_dim3_errorScalePlus_explicit hd23 r T hT hδ
      have hscale := rs97ErrorScalePlus_exp_two_le_exp_four_of_alphaPlus_le_one
        (F := K) d r hα.le
      have hnonneg := rs97ErrorScalePlus_nonneg (F := K) d r 4
      linarith
    · exact hHigh K d r T (by omega) hα hT hδ
  · have hone : rs97PlaneSetImpermissibleAcceptProb (r := r) T δ ≤ 1 := by
      unfold rs97PlaneSetImpermissibleAcceptProb
      exact conditionalEventProb_le_one _ _
    have hscale := cast_dim_le_rs97ErrorScalePlus_four_of_one_le_alphaPlus
      (F := K) d r (le_of_not_gt hα)
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    linarith

end PCP.RazSafra
