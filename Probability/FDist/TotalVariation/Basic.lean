import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Probability.FDist.Basic

/-!
# Total variation estimates for finite distributions

Basic total-variation facts for finite distributions: probabilities of events change by at most
the total-variation distance (`abs_prob_sub_le_tv`), the distance is attained by the event
`{ν.p ≤ μ.p}` (`tv_eq_prob_ge_sub`), and it is at most one (`tv_le_one`).
-/

namespace Probability

open scoped BigOperators

noncomputable section

namespace FDist

variable {α : Type*} [Fintype α]

theorem probNNReal_eq_sum_filter (μ : FDist α) (E : α → Prop) [DecidablePred E] :
    μ.probNNReal E = ∑ a ∈ (Finset.univ.filter E), μ.p a := by
  classical
  simpa [probNNReal] using
    (Finset.sum_filter (s := (Finset.univ : Finset α)) (p := E) (f := μ.p)).symm

theorem prob_eq_sum_filter (μ : FDist α) (E : α → Prop) [DecidablePred E] :
    μ.prob E = ∑ a ∈ (Finset.univ.filter E), (μ.p a : ℝ) := by
  classical
  rw [prob, probNNReal_eq_sum_filter]
  simp

theorem probNNReal_congr (μ : FDist α)
    {E F : α → Prop} [DecidablePred E] [DecidablePred F]
    (h : ∀ a, E a ↔ F a) :
    μ.probNNReal E = μ.probNNReal F := by
  unfold probNNReal
  refine Finset.sum_congr rfl ?_
  intro a _ha
  by_cases hE : E a
  · have hF : F a := (h a).mp hE
    simp [hE, hF]
  · have hF : ¬ F a := fun hFa => hE ((h a).mpr hFa)
    simp [hE, hF]

theorem prob_congr (μ : FDist α)
    {E F : α → Prop} [DecidablePred E] [DecidablePred F]
    (h : ∀ a, E a ↔ F a) :
    μ.prob E = μ.prob F := by
  rw [prob, prob, μ.probNNReal_congr h]

theorem probNNReal_mono (μ : FDist α)
    {E F : α → Prop} [DecidablePred E] [DecidablePred F]
    (h : ∀ a, E a → F a) :
    μ.probNNReal E ≤ μ.probNNReal F := by
  unfold probNNReal
  refine Finset.sum_le_sum ?_
  intro a _ha
  by_cases hE : E a
  · have hF : F a := h a hE
    simp [hE, hF]
  · simp [hE]

theorem prob_mono (μ : FDist α)
    {E F : α → Prop} [DecidablePred E] [DecidablePred F]
    (h : ∀ a, E a → F a) :
    μ.prob E ≤ μ.prob F := by
  exact_mod_cast μ.probNNReal_mono h

theorem sum_real_p_eq_one (μ : FDist α) :
    (∑ a, (μ.p a : ℝ)) = 1 := by
  exact_mod_cast μ.mass_one

theorem sum_real_sub_eq_zero (μ ν : FDist α) :
    (∑ a, ((μ.p a : ℝ) - (ν.p a : ℝ))) = 0 := by
  rw [Finset.sum_sub_distrib, μ.sum_real_p_eq_one, ν.sum_real_p_eq_one]
  norm_num

theorem prob_sub_eq_sum_filter (μ ν : FDist α)
    (E : α → Prop) [DecidablePred E] :
    μ.prob E - ν.prob E =
      ∑ a ∈ (Finset.univ.filter E), ((μ.p a : ℝ) - (ν.p a : ℝ)) := by
  classical
  rw [μ.prob_eq_sum_filter E, ν.prob_eq_sum_filter E, Finset.sum_sub_distrib]

/-- Event probabilities differ by at most total variation. -/
theorem abs_prob_sub_le_tv (μ ν : FDist α)
    (E : α → Prop) [DecidablePred E] :
    |μ.prob E - ν.prob E| ≤ tv μ ν := by
  classical
  let d : α → ℝ := fun a => (μ.p a : ℝ) - (ν.p a : ℝ)
  let s : Finset α := Finset.univ.filter E
  let t : Finset α := Finset.univ.filter fun a => ¬ E a
  have htotal : (∑ a, d a) = 0 := by
    simpa [d] using μ.sum_real_sub_eq_zero ν
  have hsplit : (∑ a ∈ s, d a) + (∑ a ∈ t, d a) = 0 := by
    have h :=
      Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset α))
        (p := E) (f := d)
    simpa [s, t, htotal] using h
  have ht_eq : (∑ a ∈ t, d a) = -(∑ a ∈ s, d a) := by
    linarith
  have hs_abs : |∑ a ∈ s, d a| ≤ ∑ a ∈ s, |d a| :=
    Finset.abs_sum_le_sum_abs d s
  have ht_abs : |∑ a ∈ t, d a| ≤ ∑ a ∈ t, |d a| :=
    Finset.abs_sum_le_sum_abs d t
  have htwo :
      2 * |∑ a ∈ s, d a| ≤ (∑ a ∈ s, |d a|) + (∑ a ∈ t, |d a|) := by
    have ht_abs' : |∑ a ∈ s, d a| ≤ ∑ a ∈ t, |d a| := by
      simpa [ht_eq, abs_neg] using ht_abs
    linarith
  have habs_split :
      (∑ a, |d a|) = (∑ a ∈ s, |d a|) + (∑ a ∈ t, |d a|) := by
    have h :=
      Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset α))
        (p := E) (f := fun a => |d a|)
    simpa [s, t] using h.symm
  have hhalf : |∑ a ∈ s, d a| ≤ (1 / 2 : ℝ) * ∑ a, |d a| := by
    rw [habs_split]
    linarith
  rw [prob_sub_eq_sum_filter μ ν E]
  simpa [tv, d, s, mul_comm, mul_left_comm, mul_assoc] using hhalf

theorem prob_sub_le_tv (μ ν : FDist α)
    (E : α → Prop) [DecidablePred E] :
    μ.prob E - ν.prob E ≤ tv μ ν :=
  le_trans (le_abs_self _) (μ.abs_prob_sub_le_tv ν E)

/-- Total variation is attained by the event where the first distribution has at least as much
point mass as the second. -/
theorem tv_eq_prob_ge_sub (μ ν : FDist α) :
    FDist.tv μ ν =
      μ.prob (fun a => ν.p a ≤ μ.p a) - ν.prob (fun a => ν.p a ≤ μ.p a) := by
  classical
  let E : α → Prop := fun a => ν.p a ≤ μ.p a
  let d : α → ℝ := fun a => (μ.p a : ℝ) - (ν.p a : ℝ)
  let s : Finset α := Finset.univ.filter E
  let t : Finset α := Finset.univ.filter fun a => ¬ E a
  have htotal : (∑ a, d a) = 0 := by
    simpa [d] using μ.sum_real_sub_eq_zero ν
  have hsplit : (∑ a ∈ s, d a) + (∑ a ∈ t, d a) = 0 := by
    have h :=
      Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset α))
        (p := E) (f := d)
    simpa [s, t, htotal] using h
  have hs_abs : (∑ a ∈ s, |d a|) = ∑ a ∈ s, d a := by
    refine Finset.sum_congr rfl ?_
    intro a ha
    have hE : E a := by
      simpa [s] using ha
    have hd0 : 0 ≤ d a := by
      dsimp [d, E] at hE ⊢
      exact sub_nonneg.mpr (by exact_mod_cast hE)
    rw [abs_of_nonneg hd0]
  have ht_abs : (∑ a ∈ t, |d a|) = -(∑ a ∈ t, d a) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro a ha
    have hE : ¬ E a := by
      simpa [t] using ha
    have hlt : d a < 0 := by
      dsimp [d, E] at hE ⊢
      exact sub_neg.mpr (by exact_mod_cast (not_le.mp hE))
    rw [abs_of_neg hlt]
  have habs_split :
      (∑ a, |d a|) = (∑ a ∈ s, |d a|) + (∑ a ∈ t, |d a|) := by
    have h :=
      Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset α))
        (p := E) (f := fun a => |d a|)
    simpa [s, t] using h.symm
  have hsum_abs : (∑ a, |d a|) = 2 * (∑ a ∈ s, d a) := by
    rw [habs_split, hs_abs, ht_abs]
    linarith
  have hprob : μ.prob E - ν.prob E = ∑ a ∈ s, d a := by
    simpa [E, d, s] using μ.prob_sub_eq_sum_filter ν E
  unfold tv
  rw [hsum_abs, hprob]
  ring

/-- Symmetric positive-set form of `tv_eq_prob_ge_sub`. -/
theorem tv_eq_prob_le_sub (μ ν : FDist α) :
    FDist.tv μ ν =
      ν.prob (fun a => μ.p a ≤ ν.p a) - μ.prob (fun a => μ.p a ≤ ν.p a) := by
  rw [tv_comm]
  exact tv_eq_prob_ge_sub ν μ

/-- On `Bool`, total variation is the absolute difference of the `true` masses. -/
theorem tv_bool_eq_abs_true (μ ν : FDist Bool) :
    FDist.tv μ ν = |(μ.p true : ℝ) - (ν.p true : ℝ)| := by
  have hmassμ : (μ.p false : ℝ) + (μ.p true : ℝ) = 1 := by
    have h := μ.sum_real_p_eq_one
    simpa [Fintype.univ_bool, add_comm] using h
  have hmassν : (ν.p false : ℝ) + (ν.p true : ℝ) = 1 := by
    have h := ν.sum_real_p_eq_one
    simpa [Fintype.univ_bool, add_comm] using h
  have hfalse : (μ.p false : ℝ) - (ν.p false : ℝ) =
      -((μ.p true : ℝ) - (ν.p true : ℝ)) := by
    linarith
  unfold tv
  simp [Fintype.univ_bool, hfalse]
  rw [abs_sub_comm (ν.p true : ℝ) (μ.p true : ℝ)]
  ring

/-- Total variation is at most one for probability distributions. -/
theorem tv_le_one (μ ν : FDist α) : tv μ ν ≤ 1 := by
  classical
  have hpoint :
      ∀ a : α, |(μ.p a : ℝ) - (ν.p a : ℝ)| ≤ (μ.p a : ℝ) + (ν.p a : ℝ) := by
    intro a
    rw [abs_sub_le_iff]
    constructor <;>
      linarith [NNReal.coe_nonneg (μ.p a), NNReal.coe_nonneg (ν.p a)]
  have hsum :
      (∑ a, |(μ.p a : ℝ) - (ν.p a : ℝ)|)
        ≤ ∑ a, ((μ.p a : ℝ) + (ν.p a : ℝ)) :=
    Finset.sum_le_sum (by
      intro a _ha
      exact hpoint a)
  calc
    tv μ ν
        = (1 / 2 : ℝ) * ∑ a, |(μ.p a : ℝ) - (ν.p a : ℝ)| := rfl
    _ ≤ (1 / 2 : ℝ) * ∑ a, ((μ.p a : ℝ) + (ν.p a : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = 1 := by
        rw [Finset.sum_add_distrib, μ.sum_real_p_eq_one, ν.sum_real_p_eq_one]
        norm_num

end FDist

end

end Probability
