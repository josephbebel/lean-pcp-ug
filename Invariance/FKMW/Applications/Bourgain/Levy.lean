import Invariance.FKMW.Applications.Bourgain.GaussianBridge
import Invariance.FKMW.Applications.Bourgain.SliceNorms

/-!
# Sign masses and variance bounds for Bourgain's theorem on the slice

Elementary estimates used in the proof of Bourgain's theorem on the slice, which compare a
`±1` function with a real approximation `F` (typically `f^{≤k}`) through the CDF indicators
`cdfIndicator σ`.

* Slice side: a `±1` function `f` with `a = Pr[f = 1]` has `Var f = 4a(1-a)`
  (`pm_indicator_stats`). For `σ ≤ 2/3`, either `Pr[F > σ] ≥ Var f / 8` or
  `‖f - F‖² ≥ Var f / 72` (`pos_mass_or_tail`); for `σ ≥ -2/3`, the same holds with
  `Pr[F ≤ σ]` (`neg_mass_or_tail`).
* Gaussian side: `E sg(Q)` is bounded above and below through the Gaussian CDF indicators of a
  multilinear polynomial `Q` at `∓1/3` (`gaussian_sg_upper`, `gaussian_sg_lower`), and
  `E (Q - sg Q)² = E Q² + 1 - 2 E |Q|`.
* `var_lower_of_sign_bounds`: if `|u| ≤ 1 - V/8` with `0 ≤ V ≤ 1`, then `1 - u² ≥ V/5`.
-/

open Invariance.FKMW Invariance.FKMW Finset Probability.Finset MeasureTheory

namespace Invariance.FKMW

section

namespace Applications
open Probability Boolean

open scoped BigOperators

noncomputable section

section SliceSide

variable {n r : ℕ} [Nonempty (Slice n r)]

/-- For `±1`-valued `f` on the slice, `a = Pr[f = 1]` satisfies `0 ≤ a ≤ 1`,
`Var f = 4a(1-a)` and `Pr[f = -1] = 1 - a`. -/
lemma pm_indicator_stats (f : Slice n r → ℝ) (hf : IsPlusMinusOne f) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ a = avg (fun S => if f S = 1 then (1 : ℝ) else 0) ∧
      sliceVar f = 4 * a * (1 - a) ∧
      (1 - a) = avg (fun S => if f S = -1 then (1 : ℝ) else 0) := by
  classical
  set e : Slice n r → ℝ := fun S => if f S = 1 then (1 : ℝ) else 0 with he
  have hfe : ∀ S, f S = 2 * e S + (-1) := by
    intro S; rcases hf S with h | h <;> simp [he, h] <;> norm_num
  have hf2 : ∀ S, f S ^ 2 = 1 := by intro S; rcases hf S with h | h <;> simp [h]
  have havgf : avg f = 2 * avg e - 1 := by
    have : f = fun S => 2 * e S + (-1) := funext hfe
    rw [this, avg_add, avg_mul_left, avg_const]; ring
  have havg2 : avg (fun S => f S ^ 2) = 1 := by
    simp only [hf2]; exact avg_const 1
  have h0 : 0 ≤ avg e := avg_nonneg (fun S => by simp only [he]; split_ifs <;> norm_num)
  have h1 : avg e ≤ 1 := by
    have := avg_le_avg (f := e) (g := fun _ => (1 : ℝ)) (fun S => by
      simp only [he]; split_ifs <;> norm_num)
    rwa [avg_const] at this
  refine ⟨avg e, h0, h1, rfl, ?_, ?_⟩
  · unfold sliceVar; rw [havg2, havgf]; ring
  · have : (fun S => if f S = -1 then (1 : ℝ) else 0) = fun S => 1 - e S := by
      funext S; rcases hf S with h | h <;> simp [he, h] <;> norm_num
    rw [this, avg_sub, avg_const]

lemma pos_mass_or_tail (f F : Slice n r → ℝ) (hf : IsPlusMinusOne f) (σ : ℝ) (hσ : σ ≤ 2 / 3) :
    sliceVar f / 8 ≤ avg (fun S => 1 - cdfIndicator σ (F S)) ∨
      sliceVar f / 72 ≤ sliceNormSq (fun S => f S - F S) := by
  classical
  obtain ⟨a, ha0, ha1, hae, hV, -⟩ := pm_indicator_stats f hf
  have hpt : ∀ S, (if f S = 1 then (1 : ℝ) else 0) ≤
      (1 - cdfIndicator σ (F S)) + 9 * (f S - F S) ^ 2 := by
    intro S
    unfold cdfIndicator
    by_cases h1 : f S = 1
    · by_cases hF : F S ≤ σ
      · rw [if_pos h1, if_pos hF, h1]
        have : 1 / 3 ≤ 1 - F S := by linarith
        nlinarith
      · rw [if_pos h1, if_neg hF, h1]
        nlinarith [sq_nonneg (1 - F S)]
    · by_cases hF : F S ≤ σ
      · rw [if_neg h1, if_pos hF]
        nlinarith [sq_nonneg (f S - F S)]
      · rw [if_neg h1, if_neg hF]
        nlinarith [sq_nonneg (f S - F S)]
  have hle : a ≤ avg (fun S => 1 - cdfIndicator σ (F S)) + 9 * sliceNormSq (fun S => f S - F S) := by
    rw [hae]
    have := avg_le_avg (f := fun S => if f S = 1 then (1 : ℝ) else 0)
      (g := fun S => (1 - cdfIndicator σ (F S)) + 9 * (f S - F S) ^ 2) hpt
    rw [avg_add, avg_mul_left] at this
    simpa [sliceNormSq] using this
  by_cases h : sliceVar f / 8 ≤ avg (fun S => 1 - cdfIndicator σ (F S))
  · exact Or.inl h
  · right
    push Not at h
    have hVa : sliceVar f ≤ 4 * a := by rw [hV]; nlinarith
    linarith

lemma neg_mass_or_tail (f F : Slice n r → ℝ) (hf : IsPlusMinusOne f) (σ : ℝ) (hσ : -(2 / 3) ≤ σ) :
    sliceVar f / 8 ≤ avg (fun S => cdfIndicator σ (F S)) ∨
      sliceVar f / 72 ≤ sliceNormSq (fun S => f S - F S) := by
  classical
  obtain ⟨a, ha0, ha1, hae, hV, hneg⟩ := pm_indicator_stats f hf
  have hpt : ∀ S, (if f S = -1 then (1 : ℝ) else 0) ≤
      cdfIndicator σ (F S) + 9 * (f S - F S) ^ 2 := by
    intro S
    unfold cdfIndicator
    by_cases h1 : f S = -1
    · by_cases hF : F S ≤ σ
      · rw [if_pos h1, if_pos hF, h1]
        nlinarith [sq_nonneg (-1 - F S)]
      · rw [if_pos h1, if_neg hF, h1]
        have : 1 / 3 ≤ 1 + F S := by linarith [not_le.mp hF]
        nlinarith
    · by_cases hF : F S ≤ σ
      · rw [if_neg h1, if_pos hF]
        nlinarith [sq_nonneg (f S - F S)]
      · rw [if_neg h1, if_neg hF]
        nlinarith [sq_nonneg (f S - F S)]
  have hle : 1 - a ≤ avg (fun S => cdfIndicator σ (F S)) + 9 * sliceNormSq (fun S => f S - F S) := by
    rw [hneg]
    have := avg_le_avg (f := fun S => if f S = -1 then (1 : ℝ) else 0)
      (g := fun S => cdfIndicator σ (F S) + 9 * (f S - F S) ^ 2) hpt
    rw [avg_add, avg_mul_left] at this
    simpa [sliceNormSq] using this
  by_cases h : sliceVar f / 8 ≤ avg (fun S => cdfIndicator σ (F S))
  · exact Or.inl h
  · right
    push Not at h
    have hVa : sliceVar f ≤ 4 * (1 - a) := by rw [hV]; nlinarith
    linarith

end SliceSide

section GaussianSide

variable {n : ℕ}

lemma integrable_comp_eval (Q : MultilinearPoly n) (ψ : ℝ → ℝ) (hψ : Measurable ψ) (C : ℝ)
    (hb : ∀ y, |ψ y| ≤ C) : Integrable (fun z => ψ (Q.eval z)) (Gaussian.gaussianPi n) := by
  refine Integrable.of_bound ?_ C (Filter.Eventually.of_forall fun z => ?_)
  · exact (hψ.comp (MultilinearPoly.measurable_eval Q)).aestronglyMeasurable
  · simpa [Real.norm_eq_abs] using hb (Q.eval z)

lemma gaussianMean_one_sub_two_mul (Q : MultilinearPoly n) (ψ : ℝ → ℝ) (hψ : Measurable ψ) (C : ℝ)
    (hb : ∀ y, |ψ y| ≤ C) :
    Gaussian.gaussianMean n (fun z => 1 - 2 * ψ (Q.eval z)) = 1 - 2 * Gaussian.gaussianMean n (fun z => ψ (Q.eval z)) := by
  unfold Gaussian.gaussianMean _root_.gaussianMean
  rw [integral_sub (integrable_const _) ((integrable_comp_eval Q ψ hψ C hb).const_mul 2),
    integral_const_mul]
  simp

lemma gaussianMean_mono_eval (Q : MultilinearPoly n) (ψ₁ ψ₂ : ℝ → ℝ) (h₁ : Measurable ψ₁)
    (h₂ : Measurable ψ₂) (C : ℝ) (hb₁ : ∀ y, |ψ₁ y| ≤ C) (hb₂ : ∀ y, |ψ₂ y| ≤ C)
    (h : ∀ y, ψ₁ y ≤ ψ₂ y) :
    Gaussian.gaussianMean n (fun z => ψ₁ (Q.eval z)) ≤ Gaussian.gaussianMean n (fun z => ψ₂ (Q.eval z)) := by
  unfold Gaussian.gaussianMean _root_.gaussianMean
  exact integral_mono (integrable_comp_eval Q ψ₁ h₁ C hb₁) (integrable_comp_eval Q ψ₂ h₂ C hb₂)
    (fun z => h _)

lemma abs_sg_le (y : ℝ) : |sg y| ≤ 1 := by rcases sg_eq_one_or y with h | h <;> simp [h]

lemma abs_cdf_le (σ y : ℝ) : |cdfIndicator σ y| ≤ 1 := by
  rw [abs_of_nonneg (cdfIndicator_nonneg σ y)]; exact cdfIndicator_le_one σ y

lemma gaussian_sg_upper (Q : MultilinearPoly n) :
    Gaussian.gaussianMean n (fun z => sg (Q.eval z)) ≤
      1 - 2 * Gaussian.gaussianMean n (fun z => cdfIndicator (-(1 / 3)) (Q.eval z)) := by
  rw [← gaussianMean_one_sub_two_mul Q (cdfIndicator (-(1 / 3))) (measurable_cdfIndicator _) 1
    (abs_cdf_le _)]
  refine gaussianMean_mono_eval Q sg (fun y => 1 - 2 * cdfIndicator (-(1 / 3)) y) measurable_sg
    ?_ 3 (fun y => by have := abs_sg_le y; linarith) ?_ ?_
  · exact measurable_const.sub (measurable_const.mul (measurable_cdfIndicator _))
  · intro y
    have h0 := cdfIndicator_nonneg (-(1 / 3)) y
    have h1 := cdfIndicator_le_one (-(1 / 3)) y
    rw [abs_le]; constructor <;> linarith
  · intro y
    by_cases h : y ≤ -(1 / 3)
    · have hc : cdfIndicator (-(1 / 3)) y = 1 := by unfold cdfIndicator; rw [if_pos h]
      have hs : sg y = -1 := by
        unfold sg; rw [if_neg]; intro h'; linarith
      rw [hc, hs]; norm_num
    · have hc : cdfIndicator (-(1 / 3)) y = 0 := by unfold cdfIndicator; rw [if_neg h]
      rw [hc]
      rcases sg_eq_one_or y with h' | h' <;> rw [h'] <;> norm_num

lemma gaussian_sg_lower (Q : MultilinearPoly n) :
    1 - 2 * Gaussian.gaussianMean n (fun z => cdfIndicator (1 / 3) (Q.eval z)) ≤
      Gaussian.gaussianMean n (fun z => sg (Q.eval z)) := by
  rw [← gaussianMean_one_sub_two_mul Q (cdfIndicator (1 / 3)) (measurable_cdfIndicator _) 1
    (abs_cdf_le _)]
  refine gaussianMean_mono_eval Q (fun y => 1 - 2 * cdfIndicator (1 / 3) y) sg ?_ measurable_sg
    3 ?_ (fun y => by have := abs_sg_le y; linarith) ?_
  · exact measurable_const.sub (measurable_const.mul (measurable_cdfIndicator _))
  · intro y
    have h0 := cdfIndicator_nonneg (1 / 3) y
    have h1 := cdfIndicator_le_one (1 / 3) y
    rw [abs_le]; constructor <;> linarith
  · intro y
    by_cases h : y ≤ 1 / 3
    · have hc : cdfIndicator (1 / 3) y = 1 := by unfold cdfIndicator; rw [if_pos h]
      rw [hc]
      rcases sg_eq_one_or y with h' | h' <;> rw [h'] <;> norm_num
    · have hc : cdfIndicator (1 / 3) y = 0 := by unfold cdfIndicator; rw [if_neg h]
      have hs : sg y = 1 := by
        unfold sg; rw [if_pos]; linarith [not_le.mp h]
      rw [hc, hs]; norm_num

/-- `E (Q - sg Q)² = E Q² + 1 - 2 E |Q|`. -/
lemma gaussianMean_sub_sg_sq (Q : MultilinearPoly n) :
    Gaussian.gaussianMean n (fun z => (Q.eval z - sg (Q.eval z)) ^ 2) =
      Gaussian.gaussianMean n (fun z => Q.eval z ^ 2) + 1 - 2 * Gaussian.gaussianMean n (fun z => |Q.eval z|) := by
  have hQQ : Integrable (fun z => Q.eval z ^ 2) (Gaussian.gaussianPi n) := by
    simpa [sq] using Gaussian.Multilinear.integrable_eval_mul_eval Q Q
  have habs : Integrable (fun z => |Q.eval z|) (Gaussian.gaussianPi n) :=
    (Gaussian.Multilinear.integrable_eval Q).abs
  have hpt : (fun z => (Q.eval z - sg (Q.eval z)) ^ 2) =
      fun z => (Q.eval z ^ 2 - 2 * |Q.eval z|) + 1 := by
    funext z; rw [sub_sg_sq]; ring
  have h12 : Integrable (fun z => Q.eval z ^ 2 - 2 * |Q.eval z|) (Gaussian.gaussianPi n) :=
    hQQ.sub (habs.const_mul 2)
  unfold Gaussian.gaussianMean _root_.gaussianMean
  rw [hpt, integral_add h12 (integrable_const _),
    integral_sub hQQ (habs.const_mul 2), integral_const_mul]
  simp <;> ring

end GaussianSide

lemma var_lower_of_sign_bounds {u V : ℝ} (hV0 : 0 ≤ V) (hV1 : V ≤ 1) (hu1 : u ≤ 1 - V / 8)
    (hu2 : -1 + V / 8 ≤ u) : V / 5 ≤ 1 - u ^ 2 := by
  nlinarith [sq_nonneg (V / 8), mul_nonneg hV0 (sub_nonneg.2 hV1)]

end

end Applications

end

end Invariance.FKMW
