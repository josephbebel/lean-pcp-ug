import Invariance.FKMW.Applications.Defs
import Invariance.FKMW.Noise.Damping
import Invariance.FKMW.Noise.TailNorms
import Slice.Harmonic.NormComparison

/-!
# Norms of the low-degree part on the slice (Bourgain on the slice)

For `k ≤ maxDeg n r`, the low-degree part `lowPart k f = f^{≤k}` is the spectral damping
`dampOp (lowCoeff k) f` with coefficients `1_{s ≤ k}`. Hence `f^{≤k}` has degree at most `k`,
and its variance and `L²` norm are at most those of `f`. If moreover `k² ≤ r` and `k² ≤ n - r`,
the harmonic extension `HE` of `f^{≤k}` satisfies the Gaussian comparison
`‖HE f^{≤k}‖²_{𝒢_p} ≤ (1 + k²/r)(1 + k²/(n-r)) ‖f^{≤k}‖²` with `p = r/n`
(`gaussian_sq_lowPart_le`).
-/

open Invariance.FKMW Invariance.FKMW Finset Probability.Finset

namespace Invariance.FKMW

section

namespace Applications
open Slice

open scoped BigOperators

noncomputable section

section

variable {n r : ℕ}

/-- The damping coefficients `s ↦ 1_{s ≤ k}` of `f ↦ f^{≤k}`. -/
def lowCoeff (k : ℕ) : ℕ → ℝ := fun s => if s ≤ k then 1 else 0

lemma abs_lowCoeff_le (k s : ℕ) : |lowCoeff k s| ≤ 1 := by
  unfold lowCoeff; split_ifs <;> simp

lemma lowCoeff_zero (k : ℕ) : lowCoeff k 0 = 1 := by simp [lowCoeff]

lemma lowPart_eq_dampOp_of_le {k : ℕ} (hk : k ≤ maxDeg n r) (f : Slice n r → ℝ) :
    lowPart k f = dampOp (lowCoeff k) f := by
  funext S
  unfold lowPart dampOp lowCoeff
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext s
  simp only [Finset.mem_range, Finset.mem_filter]
  omega

lemma lowPart_hasDegreeAtMost (hr : 0 < r) (hrn : r < n) {k : ℕ} (hk : k ≤ maxDeg n r)
    (f : Slice n r → ℝ) : HasDegreeAtMost k (lowPart k f) := by
  rw [lowPart_eq_dampOp_of_le hk]
  exact degreeProj_dampOp_eq_zero hr hrn (lowCoeff k) k
    (fun s hs => by simp [lowCoeff, not_le.mpr hs]) f

lemma lowPart_sliceVar_le (hr : 0 < r) (hrn : r < n) {k : ℕ} (hk : k ≤ maxDeg n r)
    (f : Slice n r → ℝ) : sliceVar (lowPart k f) ≤ sliceVar f := by
  rw [lowPart_eq_dampOp_of_le hk]
  exact variance_dampOp_le hr hrn (lowCoeff k) (abs_lowCoeff_le k) (lowCoeff_zero k) f

lemma sliceNormSq_eq_l2NormSq (f : Slice n r → ℝ) :
    sliceNormSq f = l2NormSq (n := n) (m := r) f := (l2NormSq_eq_avg_sq f).symm

lemma lowPart_sliceNormSq_le (hr : 0 < r) (hrn : r < n) {k : ℕ} (hk : k ≤ maxDeg n r)
    (f : Slice n r → ℝ) : sliceNormSq (lowPart k f) ≤ sliceNormSq f := by
  rw [sliceNormSq_eq_l2NormSq, sliceNormSq_eq_l2NormSq, lowPart_eq_dampOp_of_le hk]
  exact l2NormSq_dampOp_le hr hrn _ (abs_lowCoeff_le k) f

/-- If `k ≤ maxDeg n r`, `k² ≤ r`, `k² ≤ n - r` and `p = r/n ∈ (0,1)`, the Gaussian `L²` norm
of the harmonic extension of `f^{≤k}` is at most `(1 + k²/r)(1 + k²/(n-r))` times its slice
`L²` norm. -/
lemma gaussian_sq_lowPart_le (hr : 0 < r) (hrn : r < n) {k : ℕ} (hk : k ≤ maxDeg n r)
    (hk_r : k ^ 2 ≤ r) (hk_nr : k ^ 2 ≤ n - r) (p : ℝ) (hp : p = (r : ℝ) / n)
    (hp_pos : 0 < p) (hp_lt_one : p < 1) (f : Slice n r → ℝ) :
    gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) (lowPart k f) x) ^ 2) ≤
      (1 + (k : ℝ) ^ 2 / r) * (1 + (k : ℝ) ^ 2 / ((n : ℝ) - r)) *
        sliceNormSq (lowPart k f) := by
  classical
  have hne := nonempty_slice hr hrn
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le hr hrn.le)
  have hnr_pos : 0 < n - r := Nat.sub_pos_of_lt hrn
  rw [gaussianMeanP_harmonicExtension_sq_eq_sum_degreeProj_l2NormSq_mul_degreeDiagConst
      (n := n) (r := r) hr hrn p hp_pos hp_lt_one, sliceNormSq_eq_l2NormSq, lowPart_eq_dampOp_of_le hk,
    l2NormSq_dampOp_eq hr hrn, Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs => ?_
  have hsm : s ≤ maxDeg n r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [degreeProj_dampOp_of_le hr hrn _ _ s hsm]
  have hnn : 0 ≤ l2NormSq (n := n) (m := r) (degreeProj s f) := SpectralUtils.l2NormSq_nonneg _
  rw [SpectralUtils.l2NormSq_smul]
  by_cases hsk : s ≤ k
  · have hs_le_r : s ≤ r := le_trans hsm (min_le_left _ _)
    have hs_le_nr : s ≤ n - r := le_trans hsm (min_le_right _ _)
    have hs_sq_r : s ^ 2 ≤ r := le_trans (Nat.pow_le_pow_left hsk 2) hk_r
    have hs_sq_nr : s ^ 2 ≤ n - r := le_trans (Nat.pow_le_pow_left hsk 2) hk_nr
    have hd := degreeDiagConst_le_mul_one_add_sq_div_mul_one_add_sq_div hn_pos hrn.le hr hnr_pos
      hs_le_r hs_le_nr hs_sq_r hs_sq_nr p hp
    have hsk' : (s : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
      have : (s : ℝ) ≤ k := by exact_mod_cast hsk
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) this 2
    have hr_posR : (0 : ℝ) < r := by exact_mod_cast hr
    have hnr_posR : (0 : ℝ) < (n : ℝ) - r := by
      have : (r : ℝ) < n := by exact_mod_cast hrn
      linarith
    have h1 : (1 + (s : ℝ) ^ 2 / r) ≤ 1 + (k : ℝ) ^ 2 / r := by gcongr
    have h2 : (1 + (s : ℝ) ^ 2 / ((n : ℝ) - r)) ≤ 1 + (k : ℝ) ^ 2 / ((n : ℝ) - r) := by gcongr
    have hB : degreeDiagConst n r p s ≤
        (1 + (k : ℝ) ^ 2 / r) * (1 + (k : ℝ) ^ 2 / ((n : ℝ) - r)) := by
      refine hd.trans ?_
      have h0 : (0 : ℝ) ≤ 1 + (s : ℝ) ^ 2 / ((n : ℝ) - r) := by positivity
      exact mul_le_mul h1 h2 h0 (by positivity)
    have : lowCoeff k s = 1 := by simp [lowCoeff, hsk]
    rw [this]
    simp only [one_pow, one_mul]
    exact mul_le_mul_of_nonneg_right hB hnn
  · have : lowCoeff k s = 0 := by simp [lowCoeff, hsk]
    rw [this]
    simp

end

end

end Applications

end

end Invariance.FKMW
