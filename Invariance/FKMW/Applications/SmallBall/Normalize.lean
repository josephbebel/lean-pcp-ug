import Invariance.FKMW.Applications.SmallBall.VarDichotomy
import Invariance.FKMW.Centering.Basic

/-!
# Normalising a low-degree slice function to mean `0`, variance `1`

The normalisation `normFn h m σ = σ⁻¹ (h - m)` keeps the degree bound (`hasDegree_normFn`),
scales influences by `σ⁻²` (`sliceInfluence_normFn`), and has variance `1` when `m` is the mean
and `σ²` the variance of `h` (`normFn_var`).
-/

open Invariance.FKMW Invariance.FKMW

namespace Invariance.FKMW

section

namespace Applications
open Slice Probability

open scoped BigOperators

noncomputable section

section Normalize

variable {n r : ℕ}

lemma pairwiseSliceInfluence_smul (f : Slice n r → ℝ) (c : ℝ) (i j : Fin n) :
    pairwiseSliceInfluence (fun S : Slice n r => c * f S) i j = c ^ 2 * pairwiseSliceInfluence f i j := by
  classical
  unfold pairwiseSliceInfluence
  rw [← avg_mul_left]
  congr 1
  funext S
  by_cases h : i ∈ S.val ∧ j ∉ S.val
  · simp only [h, not_false_eq_true, and_self, ↓reduceDIte]; ring
  · by_cases h' : j ∈ S.val ∧ i ∉ S.val
    · simp only [h', not_true_eq_false, and_self, ↓reduceDIte, not_false_eq_true]; ring
    · simp [h, h']

lemma sliceInfluence_smul (f : Slice n r → ℝ) (c : ℝ) (i : Fin n) :
    sliceInfluence (n := n) (r := r) (fun S : Slice n r => c * f S) i =
      c ^ 2 * sliceInfluence (n := n) (r := r) f i := by
  classical
  unfold sliceInfluence
  simp only [pairwiseSliceInfluence_smul]
  rw [← Finset.mul_sum]; ring

/-- The normalisation `S ↦ σ⁻¹ (h S - m)`. -/
def normFn (h : Slice n r → ℝ) (m σ : ℝ) : Slice n r → ℝ := fun S => σ⁻¹ * (h S - m)

lemma sliceInfluence_normFn (h : Slice n r → ℝ) (m σ : ℝ) (i : Fin n) :
    sliceInfluence (n := n) (r := r) (normFn h m σ) i = σ⁻¹ ^ 2 * sliceInfluence h i := by
  unfold normFn
  rw [sliceInfluence_smul, sliceInfluence_sub_const]

lemma hasDegree_normFn (hr : 0 < r) (hrn : r < n) {k : ℕ} {h : Slice n r → ℝ}
    (hh : HasDegreeAtMost k h) (m σ : ℝ) : HasDegreeAtMost k (normFn h m σ) := by
  intro s hs
  have e1 := degreeProj_sub_fun (n := n) (r := r) s h (fun _ => m)
  have e3 := degreeProj_const_eq_zero_of_pos (n := n) (r := r) hr hrn (by omega : 0 < s) m
  have e4 := SpectralUtils.degreeProj_smul (n := n) (r := r) σ⁻¹ s (fun S => h S - m)
  unfold normFn
  rw [e4, e1, hh s hs, e3]
  funext S; simp

lemma normFn_var (hr : 0 < r) (hrn : r < n) (h : Slice n r → ℝ) {m : ℝ} (hm : avg h = m)
    {σ : ℝ} (hσ : 0 < σ) (hV : avg (fun S => (h S - m) ^ 2) = σ ^ 2) :
    avg (fun S : Slice n r => (normFn h m σ S) ^ 2) - (avg (normFn h m σ)) ^ 2 = 1 := by
  have hne := nonempty_slice hr hrn
  have h1 : avg (normFn h m σ) = 0 := by
    unfold normFn
    rw [avg_mul_left, avg_sub, avg_const, hm]; ring
  have h2 : avg (fun S : Slice n r => (normFn h m σ S) ^ 2) = 1 := by
    have : (fun S : Slice n r => (normFn h m σ S) ^ 2) =
        fun S => σ⁻¹ ^ 2 * (h S - m) ^ 2 := by
      funext S; unfold normFn; ring
    rw [this, avg_mul_left, hV]
    field_simp
  rw [h1, h2]; ring

end Normalize

end

end Applications

end

end Invariance.FKMW
