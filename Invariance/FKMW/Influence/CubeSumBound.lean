import Invariance.FKMW.SimilarSlices.Coupling
import Invariance.FKMW.SimilarSlices.CharacterNorm
import Invariance.FKMW.SimilarSlices.L2PLike
import Boolean.Cube.Parseval
import Invariance.FKMW.SimilarSlices.DerivativeBound
import Invariance.FKMW.SliceToCube.BinomialMixture
import Invariance.FKMW.SliceToCube.Telescope
import Invariance.FKMW.SliceToCube.InfluenceTransfer
import Invariance.FKMW.Centering.Basic
import Invariance.FKMW.Influence.CubeCentering
import Invariance.FKMW.Regime.PLikeBounds
import Invariance.FKMW.SimilarSlices.PLikeSizeBounds
open Finset

/-!
# Sum of cube influences of the harmonic extension

Let `f` be a function on the slice of degree at most `d` with variance at most `1`, let
`p = r/n ∈ (0, 1)`, and suppose `n ≥ d²/(p(1-p))`. Then the total `μ_p`-influence of its Boolean
harmonic extension satisfies `∑ᵢ Inf_i ≤ 10d/(p(1-p))`
(`sum_cubeInfluenceBool_harmonicExtensionBool_le`).

The proof centers `f` (which changes no cube influence), bounds the total influence by
`d/(p(1-p))` times the cube variance (`sum_cubeInfluence_le_degree_mul_var`), and bounds the cube
variance by `10` using the slice/cube variance comparison `cubeVarBool_harmonicExtensionBool_le`.
The bound is used in the sum-of-influences form of the two-variable smooth invariance bound
(`Invariance.FKMW.TwoVariable.HarmonicClosed`), where bounding the sum by `n` times the largest
influence would lose a factor of `n`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability Boolean

set_option maxHeartbeats 10000 in
/-- For `f` of degree at most `d` on the slice with variance at most `1`, `p = r/n ∈ (0, 1)` and
`n ≥ d²/(p(1-p))`, the total `μ_p`-influence of `harmonicExtensionBool f` is at most
`10d/(p(1-p))`. -/
lemma sum_cubeInfluenceBool_harmonicExtensionBool_le
    {n r : ℕ}
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 ≤ 1) :
    (∑ i : Fin n, MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i) ≤
      (d : ℝ) / (p * (1 - p)) * (10 : ℝ) := by
  classical
  -- Use `instDecidableEqFin n`, the instance the lemmas below are stated with.
  let : DecidableEq (Fin n) := instDecidableEqFin n

  have hn_pos : 0 < n := by
    by_contra hn0
    simp only [not_lt, Nat.le_zero] at hn0
    subst hn0
    simp [hp] at hp_pos
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hr_lt_n : r < n := by
    have : (r : ℝ) / (n : ℝ) < 1 := by simpa [hp] using hp_lt_one
    have : (r : ℝ) < (n : ℝ) := (div_lt_one hn_posR).1 this
    exact_mod_cast this
  have hrn : r ≤ n := Nat.le_of_lt hr_lt_n
  have : Nonempty (Slice n r) :=
    Fintype.card_pos_iff.mp (card_slice_pos (n := n) (m := r) hrn)

  -- Center `f`: variance becomes `avg(f0^2)` and `avg f0 = 0`.
  let μ : ℝ := avg f
  let f0 : Slice n r → ℝ := CenteredSlice.centered f
  have havg0 : avg f0 = 0 := by
    simpa [f0] using (CenteredSlice.avg_centered_eq_zero (f := f))
  have hMean0 : (avg f0) ^ 2 ≤ 1 := by
    simp [havg0]
  have hVar0 : avg (fun S : Slice n r => f0 S ^ 2) - (avg f0) ^ 2 ≤ 1 := by
    simpa [f0] using (CenteredSlice.var_centered_le_one_of_var_le_one (f := f) hVar)

  -- `degreeProj` vanishing survives centering (constants live in degree 0).
  have hr_pos : 0 < r := by
    by_contra hr0
    simp only [not_lt, Nat.le_zero] at hr0
    subst hr0
    simp [hp] at hp_pos
  have hdeg0 : ∀ s : ℕ, d < s → degreeProj s f0 = 0 := by
    simpa [f0] using
      (CenteredSlice.degreeProj_vanish_of_centered (f := f) (d := d)
        (hr := hr_pos) (hrn := hr_lt_n) hdeg)

  -- Relate `harmonicExtensionBool f0` and `harmonicExtensionBool f`.
  have hhe0 :
      harmonicExtension (n := n) (r := r) f0 =
        fun x => harmonicExtension (n := n) (r := r) f x - μ := by
    simpa [f0, μ] using (CenteredSlice.harmonicExtension_centered_eq_sub_avg (hrn := hrn) (f := f))
  have hhe0_bool :
      harmonicExtensionBool (n := n) (r := r) f0 =
        fun x : Fin n → Bool => harmonicExtensionBool (n := n) (r := r) f x - μ := by
    simpa [f0, μ] using
      (CenteredSlice.harmonicExtensionBool_centered_eq_sub_avg (hrn := hrn) (f := f))

  -- Degree condition on cube Fourier coefficients for the centered Boolean harmonic extension.
  have hdeg_bool0 :
      ∀ S : Finset (Fin n), d < S.card →
        MultilinearPoly.cubeFourierCoeff n p (harmonicExtensionBool f0) S = 0 :=
    harmonicExtensionBool_cubeFourierCoeff_zero_of_gt_deg f0 d hd hdeg0 p
      hp_pos hp_lt_one

  -- Influence is invariant under subtracting a constant on the cube side.
  have hsumInfl_eq :
      (∑ i : Fin n, MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i) =
        ∑ i : Fin n, MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f0) i := by
    refine Finset.sum_congr rfl ?_
    intro i _
    simpa [hhe0_bool] using
      (MultilinearPoly.cubeInfluenceBool_sub_const (n := n) (p := p) hp_pos hp_lt_one
        (harmonicExtensionBool (n := n) (r := r) f) i μ).symm

  -- Total influence is at most `d/(p(1-p))` times the variance for degree-`d` functions.
  have hPoincare :
      (∑ i : Fin n, MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f0) i) ≤
        (d : ℝ) / (p * (1 - p)) * MultilinearPoly.cubeVarBool n p (harmonicExtensionBool f0) :=
    sum_cubeInfluence_le_degree_mul_var (n := n) (d := d) p hp_pos hp_lt_one
      (harmonicExtensionBool f0) hdeg_bool0

  -- L² invariance / variance comparison for the centered `f0`.
  have hcubeVar :
      MultilinearPoly.cubeVarBool n p (harmonicExtensionBool f0) ≤
        (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2 :=
    cubeVarBool_harmonicExtensionBool_le (n := n) (r := r) (f := f0) (d := d)
      hd hdeg0 p hp hp_pos hp_lt_one hn_large hVar0 hMean0

  -- Under `hn_large`, the bracket is ≤ 5, so the whole RHS is ≤ 10.
  have hcubeVar10 :
      MultilinearPoly.cubeVarBool n p (harmonicExtensionBool f0) ≤ (10 : ℝ) := by
    have h10 : (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n)) * 2 ≤ (10 : ℝ) := by
      simpa [plikeVarianceFactor, plikeVarianceBracket] using
        (plikeVarianceFactor_le_ten (n := n) (d := d) (p := p) hn_pos
          (BernoulliPData.of_pos_lt_one hp_pos hp_lt_one) hn_large)
    exact le_trans hcubeVar h10

  calc
    (∑ i : Fin n, MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i)
        = ∑ i : Fin n, MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f0) i := by
            simp [hsumInfl_eq]
    _ ≤ (d : ℝ) / (p * (1 - p)) * MultilinearPoly.cubeVarBool n p (harmonicExtensionBool f0) :=
      hPoincare
    _ ≤ (d : ℝ) / (p * (1 - p)) * (10 : ℝ) := by
      have hconst_nonneg : 0 ≤ (d : ℝ) / (p * (1 - p)) := by
        have hd_nonneg : 0 ≤ (d : ℝ) := by exact_mod_cast (Nat.zero_le d)
        have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.mpr hp_lt_one
        have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
        exact div_nonneg hd_nonneg (le_of_lt hp1p_pos)
      exact mul_le_mul_of_nonneg_left hcubeVar10 hconst_nonneg

end

end

end

end Invariance.FKMW
