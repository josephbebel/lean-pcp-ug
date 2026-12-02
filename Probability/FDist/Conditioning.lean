import Mathlib.Algebra.BigOperators.Field
import Probability.FDist.TotalVariation.Basic

/-!
# Conditioning finite distributions

This file defines `FDist.cond`, conditioning on an event of positive probability, and proves
`Pr[F | E] = Pr[E ∧ F] / Pr[E]`, the complement rule `Pr[¬E] = 1 - Pr[E]`, and total variation
bounds for conditioning: restricting the conditioning event from `W` to `W ∧ H` moves the
distribution by at most `Pr[¬H | W]` (`tv_cond_subcondition_le`), and conditioning two
distributions on an event of the same probability `p > 0` multiplies their total variation
distance by at most `p⁻¹` (`tv_cond_eq_prob_le`).
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FDist

variable {α : Type*} [Fintype α]

/-- Conditional distribution on an event of positive probability. -/
def cond (μ : FDist α) (E : α → Prop) [DecidablePred E]
    (hE : μ.probNNReal E ≠ 0) : FDist α := by
  classical
  refine
    { p := fun a => if E a then μ.p a / μ.probNNReal E else 0
      mass_one := ?_ }
  calc
    (∑ a, if E a then μ.p a / μ.probNNReal E else 0)
        =
      (∑ a, if E a then μ.p a else 0) / μ.probNNReal E := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl ?_
        intro a _ha
        by_cases h : E a <;> simp [h]
    _ = 1 := by
        change μ.probNNReal E / μ.probNNReal E = 1
        exact div_self hE

@[simp]
theorem cond_apply_of_mem (μ : FDist α) (E : α → Prop) [DecidablePred E]
    (hE : μ.probNNReal E ≠ 0) {a : α} (ha : E a) :
    (μ.cond E hE).p a = μ.p a / μ.probNNReal E := by
  simp [cond, ha]

@[simp]
theorem cond_apply_of_not_mem (μ : FDist α) (E : α → Prop) [DecidablePred E]
    (hE : μ.probNNReal E ≠ 0) {a : α} (ha : ¬ E a) :
    (μ.cond E hE).p a = 0 := by
  simp [cond, ha]

/-- Probability under a conditioned distribution. -/
theorem cond_probNNReal_eq (μ : FDist α)
    (E F : α → Prop) [DecidablePred E] [DecidablePred F]
    (hE : μ.probNNReal E ≠ 0) :
    (μ.cond E hE).probNNReal F =
      μ.probNNReal (fun a => E a ∧ F a) / μ.probNNReal E := by
  classical
  unfold probNNReal cond
  calc
    (∑ a,
        if F a then
          (if E a then μ.p a / (∑ a, if E a then μ.p a else 0) else 0)
        else 0)
        =
      (∑ a, if E a ∧ F a then μ.p a else 0) / (∑ a, if E a then μ.p a else 0) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl ?_
        intro a _ha
        by_cases hF : F a
        · by_cases hE' : E a <;> simp [hF, hE']
        · simp [hF]
    _ = μ.probNNReal (fun a => E a ∧ F a) / μ.probNNReal E := by
        simp [probNNReal]

theorem cond_prob_eq (μ : FDist α)
    (E F : α → Prop) [DecidablePred E] [DecidablePred F]
    (hE : μ.probNNReal E ≠ 0) :
    (μ.cond E hE).prob F =
      μ.prob (fun a => E a ∧ F a) / μ.prob E := by
  rw [prob, prob, prob, cond_probNNReal_eq]
  norm_num

theorem cond_congr (μ : FDist α)
    {E F : α → Prop} [DecidablePred E] [DecidablePred F]
    (h : ∀ a, E a ↔ F a)
    (hE : μ.probNNReal E ≠ 0) (hF : μ.probNNReal F ≠ 0) :
    μ.cond E hE = μ.cond F hF := by
  ext a
  have hprob : μ.probNNReal E = μ.probNNReal F :=
    μ.probNNReal_congr h
  by_cases hEa : E a
  · have hFa : F a := (h a).mp hEa
    simp [hEa, hFa, hprob]
  · have hFa : ¬ F a := fun hFa => hEa ((h a).mpr hFa)
    simp [hEa, hFa]

@[simp]
theorem cond_true (μ : FDist α)
    (h : μ.probNNReal (fun _ => True) ≠ 0) :
    μ.cond (fun _ => True) h = μ := by
  ext a
  simp [cond]

@[simp]
theorem cond_probNNReal_self (μ : FDist α)
    (E : α → Prop) [DecidablePred E]
    (hE : μ.probNNReal E ≠ 0) :
    (μ.cond E hE).probNNReal E = 1 := by
  rw [cond_probNNReal_eq]
  have hcongr :
      μ.probNNReal (fun a => E a ∧ E a) = μ.probNNReal E := by
    exact μ.probNNReal_congr (fun a => ⟨fun h => h.1, fun h => ⟨h, h⟩⟩)
  rw [hcongr]
  exact div_self hE

@[simp]
theorem cond_prob_self (μ : FDist α)
    (E : α → Prop) [DecidablePred E]
    (hE : μ.probNNReal E ≠ 0) :
    (μ.cond E hE).prob E = 1 := by
  rw [prob, cond_probNNReal_self]
  norm_num

theorem cond_probNNReal_of_imp_eq_one (μ : FDist α)
    (E F : α → Prop) [DecidablePred E] [DecidablePred F]
    (hE : μ.probNNReal E ≠ 0) (hEF : ∀ a, E a → F a) :
    (μ.cond E hE).probNNReal F = 1 := by
  rw [cond_probNNReal_eq]
  have hcongr :
      μ.probNNReal (fun a => E a ∧ F a) = μ.probNNReal E := by
    exact μ.probNNReal_congr (fun a => ⟨fun h => h.1, fun h => ⟨h, hEF a h⟩⟩)
  rw [hcongr]
  exact div_self hE

theorem cond_prob_of_imp_eq_one (μ : FDist α)
    (E F : α → Prop) [DecidablePred E] [DecidablePred F]
    (hE : μ.probNNReal E ≠ 0) (hEF : ∀ a, E a → F a) :
    (μ.cond E hE).prob F = 1 := by
  rw [prob, cond_probNNReal_of_imp_eq_one μ E F hE hEF]
  norm_num

/-- Probability of the complement of an event under a finite distribution. -/
theorem prob_not_eq_one_sub_prob (μ : FDist α)
    (E : α → Prop) [DecidablePred E] :
    μ.prob (fun a => ¬ E a) = 1 - μ.prob E := by
  unfold prob probNNReal
  simp only [NNReal.coe_sum]
  have hmass : (∑ a, (μ.p a : ℝ)) = 1 := by
    exact_mod_cast μ.mass_one
  have hsplit :
      (∑ a, (μ.p a : ℝ)) =
        (∑ a, ((if ¬ E a then μ.p a else 0 : NNReal) : ℝ)) +
          (∑ a, ((if E a then μ.p a else 0 : NNReal) : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro a _ha
    by_cases ha : E a
    · simp [ha]
    · simp [ha]
  linarith

theorem cond_event_le_cond_inter_event
    (μ : FDist α)
    (W H : α → Prop) [DecidablePred W] [DecidablePred H]
    (hW : μ.probNNReal W ≠ 0)
    (hWH : μ.probNNReal (fun a => W a ∧ H a) ≠ 0)
    {a : α} (haH : H a) :
    (μ.cond W hW).p a ≤ (μ.cond (fun a => W a ∧ H a) hWH).p a := by
  classical
  by_cases haW : W a
  · have hWH_le_W_nn :
        μ.probNNReal (fun a => W a ∧ H a) ≤ μ.probNNReal W := by
      exact μ.probNNReal_mono (by
        intro b hb
        exact hb.1)
    have hWH_le_W :
        (μ.probNNReal (fun a => W a ∧ H a) : ℝ) ≤ (μ.probNNReal W : ℝ) := by
      exact_mod_cast hWH_le_W_nn
    have hWH_pos : 0 < (μ.probNNReal (fun a => W a ∧ H a) : ℝ) := by
      exact_mod_cast (pos_iff_ne_zero.mpr hWH)
    have hdiv :
        (μ.p a : ℝ) / (μ.probNNReal W : ℝ) ≤
          (μ.p a : ℝ) / (μ.probNNReal (fun a => W a ∧ H a) : ℝ) := by
      exact div_le_div_of_nonneg_left (NNReal.coe_nonneg _) hWH_pos hWH_le_W
    simp [haW, haH]
    exact_mod_cast hdiv
  · simp [haW]

/-- Conditioning on a subevent `W ∧ H` of `W` moves the conditioned distribution by at most the
conditional mass `Pr[¬H | W]` of the discarded part, in total variation. -/
theorem tv_cond_subcondition_le
    (μ : FDist α)
    (W H : α → Prop) [DecidablePred W] [DecidablePred H]
    (hW : μ.probNNReal W ≠ 0)
    (hWH : μ.probNNReal (fun a => W a ∧ H a) ≠ 0) :
    FDist.tv
      (μ.cond W hW)
      (μ.cond (fun a => W a ∧ H a) hWH)
      ≤ (μ.cond W hW).prob (fun a => ¬ H a) := by
  classical
  let ν := μ.cond W hW
  let νH := μ.cond (fun a => W a ∧ H a) hWH
  let B : α → Prop := fun a => ν.p a ≤ νH.p a
  have hH_le_B : ν.prob H ≤ ν.prob B := by
    exact ν.prob_mono (by
      intro a haH
      change ν.p a ≤ νH.p a
      exact μ.cond_event_le_cond_inter_event W H hW hWH haH)
  have hB_le_one : νH.prob B ≤ 1 := νH.prob_le_one B
  calc
    FDist.tv ν νH
        = νH.prob B - ν.prob B := by
          exact FDist.tv_eq_prob_le_sub ν νH
    _ ≤ 1 - ν.prob H := by
          linarith
    _ = ν.prob (fun a => ¬ H a) := by
          rw [ν.prob_not_eq_one_sub_prob H]

theorem probNNReal_ne_zero_of_prob_pos (μ : FDist α)
    (E : α → Prop) [DecidablePred E] (hE : 0 < μ.prob E) :
    μ.probNNReal E ≠ 0 := by
  intro hzero
  have hprob : μ.prob E = 0 := by
    simp [prob, hzero]
  linarith

/-- If two distributions give an event the same positive probability `p`, the total variation
distance between their conditionings on that event is at most `p⁻¹` times their total variation
distance. -/
theorem tv_cond_eq_prob_le (μ ν : FDist α)
    (E : α → Prop) [DecidablePred E]
    (hμpos : μ.probNNReal E ≠ 0) (hνpos : ν.probNNReal E ≠ 0)
    {p : ℝ} (hp : 0 < p)
    (hμE : μ.prob E = p) (hνE : ν.prob E = p) :
    tv (μ.cond E hμpos) (ν.cond E hνpos) ≤ p⁻¹ * tv μ ν := by
  classical
  have hμprob : (μ.probNNReal E : ℝ) = p := by
    simpa [prob] using hμE
  have hνprob : (ν.probNNReal E : ℝ) = p := by
    simpa [prob] using hνE
  have hpoint :
      ∀ a : α,
        |((μ.cond E hμpos).p a : ℝ) - ((ν.cond E hνpos).p a : ℝ)|
          ≤ p⁻¹ * |(μ.p a : ℝ) - (ν.p a : ℝ)| := by
    intro a
    by_cases ha : E a
    · calc
        |((μ.cond E hμpos).p a : ℝ) - ((ν.cond E hνpos).p a : ℝ)|
            =
          |(μ.p a : ℝ) / p - (ν.p a : ℝ) / p| := by
            simp [ha, hμprob, hνprob]
        _ = p⁻¹ * |(μ.p a : ℝ) - (ν.p a : ℝ)| := by
            have hdiv :
                (μ.p a : ℝ) / p - (ν.p a : ℝ) / p =
                  ((μ.p a : ℝ) - (ν.p a : ℝ)) / p := by
              ring
            rw [hdiv, abs_div, abs_of_pos hp, div_eq_mul_inv]
            ring
        _ ≤ p⁻¹ * |(μ.p a : ℝ) - (ν.p a : ℝ)| := by
            rfl
    · calc
        |((μ.cond E hμpos).p a : ℝ) - ((ν.cond E hνpos).p a : ℝ)| = 0 := by
          simp [ha]
        _ ≤ p⁻¹ * |(μ.p a : ℝ) - (ν.p a : ℝ)| := by
          exact mul_nonneg (inv_nonneg.mpr (le_of_lt hp)) (abs_nonneg _)
  have hsum :
      (∑ a, |((μ.cond E hμpos).p a : ℝ) - ((ν.cond E hνpos).p a : ℝ)|)
        ≤ p⁻¹ * ∑ a, |(μ.p a : ℝ) - (ν.p a : ℝ)| := by
    calc
      (∑ a, |((μ.cond E hμpos).p a : ℝ) - ((ν.cond E hνpos).p a : ℝ)|)
          ≤ ∑ a, p⁻¹ * |(μ.p a : ℝ) - (ν.p a : ℝ)| := by
            refine Finset.sum_le_sum ?_
            intro a _ha
            exact hpoint a
      _ = p⁻¹ * ∑ a, |(μ.p a : ℝ) - (ν.p a : ℝ)| := by
            rw [Finset.mul_sum]
  unfold tv
  calc
    (1 / 2 : ℝ) *
        (∑ a,
          |((μ.cond E hμpos).p a : ℝ) - ((ν.cond E hνpos).p a : ℝ)|)
        ≤
      (1 / 2 : ℝ) * (p⁻¹ * ∑ a, |(μ.p a : ℝ) - (ν.p a : ℝ)|) := by
        exact mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = p⁻¹ * ((1 / 2 : ℝ) * ∑ a, |(μ.p a : ℝ) - (ν.p a : ℝ)|) := by
        ring

/-- If two distributions give an event probability `1 / 2`, conditioning on that event increases
total variation by at most a factor of two. -/
theorem tv_cond_half_le (μ ν : FDist α)
    (E : α → Prop) [DecidablePred E]
    (hμpos : μ.probNNReal E ≠ 0) (hνpos : ν.probNNReal E ≠ 0)
    (hμE : μ.prob E = 1 / 2) (hνE : ν.prob E = 1 / 2) :
    tv (μ.cond E hμpos) (ν.cond E hνpos) ≤ 2 * tv μ ν := by
  have h :=
    FDist.tv_cond_eq_prob_le μ ν E hμpos hνpos (p := (1 / 2 : ℝ))
      (by norm_num) hμE hνE
  simpa using h

end FDist

end

end Probability
