import Invariance.FKMW.Applications.Bourgain.Gaussian
import Invariance.FKMW.CDF.Gaussian.Polynomial
import Gaussian.Linear.MultilinearParseval

/-!
# Gaussian side of Bourgain's theorem on the slice

For a multilinear polynomial `Q` of degree at most `k` and a measurable `{±1}`-valued `g`, the
`L²(γⁿ)` distance `‖Q - g‖²` is at least the Hermite tail of `g` above degree `k`
(`gaussian_tail_lower`). The file also defines the sign function `sg` used to round a
polynomial to a Boolean function.
-/

namespace Invariance.FKMW

section

namespace Applications
open Gaussian Boolean

open scoped BigOperators
open MeasureTheory

noncomputable section

/-- The sign function with `sg 0 = 1`. -/
def sg (y : ℝ) : ℝ := if 0 ≤ y then 1 else -1

lemma sg_eq_one_or (y : ℝ) : sg y = 1 ∨ sg y = -1 := by
  unfold sg; split_ifs <;> simp

lemma sg_sq (y : ℝ) : sg y ^ 2 = 1 := by
  rcases sg_eq_one_or y with h | h <;> simp [h]

lemma sg_mul_self_eq_abs (y : ℝ) : sg y * y = |y| := by
  unfold sg
  split_ifs with h
  · simp [abs_of_nonneg h]
  · simp only [not_le] at h; simp [abs_of_neg h]

lemma sub_sg_sq (y : ℝ) : (y - sg y) ^ 2 = y ^ 2 + 1 - 2 * |y| := by
  have h1 := sg_sq y
  have h2 := sg_mul_self_eq_abs y
  nlinarith [h1, h2]

lemma measurable_sg : Measurable sg := by
  unfold sg
  exact Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- For `f = ±1`, `(f - F)² ≥ (F - sg F)²`. -/
lemma sub_sg_sq_le_of_pm_one {f F : ℝ} (hf : f = 1 ∨ f = -1) :
    (F - sg F) ^ 2 ≤ (f - F) ^ 2 := by
  rw [sub_sg_sq]
  rcases hf with rfl | rfl
  · nlinarith [abs_nonneg F, le_abs_self F, neg_abs_le F]
  · nlinarith [abs_nonneg F, le_abs_self F, neg_abs_le F]

lemma hermiteCoeff_setIndex (g : (Fin n → ℝ) → ℝ) (S : Finset (Fin n)) :
    hermiteCoeff g (setIndex (n := n) S) = ∫ z, g z * ∏ i ∈ S, z i ∂(Gaussian.gaussianPi n) := by
  classical
  unfold hermiteCoeff
  have hden : (∏ i : Fin n, Real.sqrt (((setIndex (n := n) S) i).factorial : ℝ)) = 1 := by
    refine Finset.prod_eq_one ?_
    intro i _
    by_cases hi : i ∈ S <;> simp [setIndex, hi]
  rw [hden, div_one]
  simp [hermiteMulti_setIndex]

lemma hermiteCoeff_zero (g : (Fin n → ℝ) → ℝ) :
    hermiteCoeff g 0 = ∫ z, g z ∂(Gaussian.gaussianPi n) := by
  have := hermiteCoeff_setIndex (n := n) g ∅
  have h0 : setIndex (n := n) ∅ = 0 := by funext i; simp [setIndex]
  rw [h0] at this
  simpa using this

lemma integrable_g_mul_monomial {n : ℕ} (g : (Fin n → ℝ) → ℝ) (hgm : Measurable g)
    (hg1 : ∀ x, g x = 1 ∨ g x = -1) (S : Finset (Fin n)) :
    Integrable (fun z => g z * ∏ i ∈ S, z i) (Gaussian.gaussianPi n) := by
  refine (Gaussian.Multilinear.integrable_monomial (n := n) S).bdd_mul (c := 1)
    hgm.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall (fun x => by rcases hg1 x with h | h <;> simp [h])

lemma integral_eval_mul_g {n : ℕ} (Q : MultilinearPoly n) (g : (Fin n → ℝ) → ℝ)
    (hgm : Measurable g) (hg1 : ∀ x, g x = 1 ∨ g x = -1) :
    ∫ z, Q.eval z * g z ∂(Gaussian.gaussianPi n) =
      ∑ S : Finset (Fin n), Q.coeff S * ∫ z, g z * ∏ i ∈ S, z i ∂(Gaussian.gaussianPi n) := by
  classical
  have hfun : (fun z => Q.eval z * g z) =
      fun z => ∑ S : Finset (Fin n), Q.coeff S * (g z * ∏ i ∈ S, z i) := by
    funext z
    unfold MultilinearPoly.eval
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro S _
    ring
  rw [hfun, integral_finsetSum]
  · refine Finset.sum_congr rfl ?_
    intro S _
    rw [integral_const_mul]
  · intro S _
    exact (integrable_g_mul_monomial g hgm hg1 S).const_mul _

lemma integrable_eval_mul_g {n : ℕ} (Q : MultilinearPoly n) (g : (Fin n → ℝ) → ℝ)
    (hgm : Measurable g) (hg1 : ∀ x, g x = 1 ∨ g x = -1) :
    Integrable (fun z => Q.eval z * g z) (Gaussian.gaussianPi n) := by
  classical
  have hfun : (fun z => Q.eval z * g z) =
      fun z => ∑ S : Finset (Fin n), Q.coeff S * (g z * ∏ i ∈ S, z i) := by
    funext z
    unfold MultilinearPoly.eval
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro S _
    ring
  rw [hfun]
  exact integrable_finsetSum _ fun S _ => (integrable_g_mul_monomial g hgm hg1 S).const_mul _

/-- For multilinear `Q` of degree at most `k` and measurable `g : ℝⁿ → {±1}`,
`1 - ∑_{|α| ≤ k} ĝ(α)² ≤ E_γ[(Q - g)²]`. -/
theorem gaussian_tail_lower {n k : ℕ} (Q : MultilinearPoly n) (hQ : Q.hasDegreeAtMost k)
    (g : (Fin n → ℝ) → ℝ) (hgm : Measurable g) (hg1 : ∀ x, g x = 1 ∨ g x = -1) :
    1 - ∑ α ∈ Hermite.lowDegreeMultiIndexFinset n k, hermiteCoeff g α ^ 2 ≤
      Gaussian.gaussianMean n (fun z => (Q.eval z - g z) ^ 2) := by
  classical
  set b : Finset (Fin n) → ℝ := fun S => ∫ z, g z * ∏ i ∈ S, z i ∂(Gaussian.gaussianPi n) with hb
  have hg2 : ∀ z, g z ^ 2 = 1 := fun z => by rcases hg1 z with h | h <;> simp [h]
  have hQQ : Integrable (fun z => Q.eval z * Q.eval z) (Gaussian.gaussianPi n) :=
    Gaussian.Multilinear.integrable_eval_mul_eval Q Q
  have hQg := integrable_eval_mul_g Q g hgm hg1
  have hmain : Gaussian.gaussianMean n (fun z => (Q.eval z - g z) ^ 2) =
      (∑ S : Finset (Fin n), Q.coeff S * Q.coeff S) -
        2 * ∑ S : Finset (Fin n), Q.coeff S * b S + 1 := by
    have hpt : (fun z => (Q.eval z - g z) ^ 2) =
        fun z => (Q.eval z * Q.eval z - 2 * (Q.eval z * g z)) + 1 := by
      funext z; have := hg2 z; nlinarith
    have h12 : Integrable (fun z => Q.eval z * Q.eval z - 2 * (Q.eval z * g z))
        (Gaussian.gaussianPi n) := hQQ.sub (hQg.const_mul 2)
    have hsq := Gaussian.Multilinear.gaussianMean_eval_sq (n := n) Q
    unfold Gaussian.gaussianMean _root_.gaussianMean at hsq ⊢
    rw [hpt, integral_add h12 (integrable_const _), integral_sub hQQ (hQg.const_mul 2),
      integral_const_mul, integral_eval_mul_g Q g hgm hg1, hsq]
    simp [hb]
  rw [hmain]
  have hterm : ∀ S : Finset (Fin n),
      -(if S.card ≤ k then b S ^ 2 else 0) ≤ Q.coeff S * Q.coeff S - 2 * (Q.coeff S * b S) := by
    intro S
    by_cases hS : S.card ≤ k
    · simp only [hS, ite_true]; nlinarith [sq_nonneg (Q.coeff S - b S)]
    · have : Q.coeff S = 0 := hQ S (not_le.mp hS)
      simp [hS, this]
  have hsum : -(∑ S : Finset (Fin n), (if S.card ≤ k then b S ^ 2 else 0)) ≤
      (∑ S : Finset (Fin n), Q.coeff S * Q.coeff S) -
        2 * ∑ S : Finset (Fin n), Q.coeff S * b S := by
    rw [← neg_neg ((∑ S : Finset (Fin n), Q.coeff S * Q.coeff S) -
        2 * ∑ S : Finset (Fin n), Q.coeff S * b S)]
    rw [neg_le_neg_iff]
    have := Finset.sum_le_sum (fun S (_ : S ∈ (Finset.univ : Finset (Finset (Fin n)))) => hterm S)
    rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at this
    linarith
  have hlow : ∑ S : Finset (Fin n), (if S.card ≤ k then b S ^ 2 else 0) ≤
      ∑ α ∈ Hermite.lowDegreeMultiIndexFinset n k, hermiteCoeff g α ^ 2 := by
    rw [← Finset.sum_filter]
    have himg : ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ k), b S ^ 2 =
        ∑ α ∈ ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card ≤ k)).image
            (setIndex (n := n)), hermiteCoeff g α ^ 2 := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl ?_
        intro S _
        rw [hermiteCoeff_setIndex]
      · intro S _ T _ h
        exact Gaussian.Multilinear.setIndex_inj.1 h
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro α hα
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hα
    apply Hermite.mem_lowDegreeMultiIndexFinset_of_multiDegree_le
    have : multiDegree (n := n) (setIndex (n := n) S) = S.card := by
      simp [multiDegree, setIndex]
    rw [this]
    exact (Finset.mem_filter.1 hS).2
  linarith

end

end Applications

end

end Invariance.FKMW
