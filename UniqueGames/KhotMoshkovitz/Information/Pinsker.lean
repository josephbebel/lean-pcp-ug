import Probability.FDist.Information.RelativeEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Pinsker's inequality for finite distributions (Lemma 8.4)

Reference: Khot–Moshkovitz, *Candidate Hard Unique Game*, Lemma 8.4.

For finite laws `μ` and `ν` with the support of `μ` contained in that of `ν`, the `L¹` distance
(not the half-`L¹` total variation) is at most `√(2 ln 2 · D(μ ‖ ν))`, where `D` is the base-two
relative entropy (`lemma_8_4`). The proof reduces to the two-point case
(`bernoulli_relEnt_pinsker`), which is proved by differentiating in the reference mass. This is
the form used in the conditioning arguments of Lemmas 8.5 and 8.6.
-/

open Set

namespace UniqueGames.KhotMoshkovitz

/-- Two-point Pinsker inequality in natural logarithms for `0 < p, q < 1`:
`2 (p - q)² ≤ p ln (p/q) + (1 - p) ln ((1 - p)/(1 - q))`. The proof differentiates in `q`. -/
theorem bernoulli_nat_pinsker_interior {p q : ℝ}
    (hp : 0 < p) (hp1 : p < 1) (hq : 0 < q) (hq1 : q < 1) :
    2 * (p - q) ^ 2 ≤ p * Real.log p + (1 - p) * Real.log (1 - p) -
      p * Real.log q - (1 - p) * Real.log (1 - q) := by
  let f : ℝ → ℝ := fun t => p * Real.log p + (1 - p) * Real.log (1 - p) -
    p * Real.log t - (1 - p) * Real.log (1 - t) - 2 * (p - t) ^ 2
  have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt f ((t - p) * (1 / (t * (1 - t)) - 4)) t := by
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have hh := (((hasDerivAt_const t (p * Real.log p + (1 - p) * Real.log (1 - p))).sub
      ((Real.hasDerivAt_log ht0).const_mul p)).sub
      ((((hasDerivAt_const t 1).sub (hasDerivAt_id t)).log ht1).const_mul (1 - p))).sub
      ((((hasDerivAt_const t p).sub (hasDerivAt_id t)).pow 2).const_mul 2)
    convert hh using 1 <;> try rfl
    simp only [Pi.sub_apply, id_eq]
    field_simp
    ring
  have hcoef (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      0 ≤ 1 / (t * (1 - t)) - 4 := by
    have hpos : 0 < t * (1 - t) := mul_pos ht.1 (by linarith [ht.2])
    have hfour : 4 ≤ 1 / (t * (1 - t)) := by
      apply (le_div_iff₀ hpos).mpr
      nlinarith [sq_nonneg (2 * t - 1)]
    linarith
  have hzero : f p = 0 := by dsimp [f]; ring
  have hnonneg : 0 ≤ f q := by
    by_cases hpq : p ≤ q
    · have hsub : Icc p q ⊆ Ioo (0 : ℝ) 1 := by
        intro t ht
        exact ⟨lt_of_lt_of_le hp ht.1, lt_of_le_of_lt ht.2 hq1⟩
      have hmono : MonotoneOn f (Icc p q) :=
        monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun t ht => (hd t (hsub ht)).continuousAt.continuousWithinAt)
          (fun t ht => (hd t (hsub (interior_subset ht))).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hd t (hsub (interior_subset ht))).deriv]
            exact mul_nonneg (sub_nonneg.mpr (interior_subset ht).1)
              (hcoef t (hsub (interior_subset ht))))
      rw [← hzero]
      exact hmono ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ hpq
    · have hqp : q ≤ p := le_of_lt (lt_of_not_ge hpq)
      have hsub : Icc q p ⊆ Ioo (0 : ℝ) 1 := by
        intro t ht
        exact ⟨lt_of_lt_of_le hq ht.1, lt_of_le_of_lt ht.2 hp1⟩
      have hanti : AntitoneOn f (Icc q p) :=
        antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun t ht => (hd t (hsub ht)).continuousAt.continuousWithinAt)
          (fun t ht => (hd t (hsub (interior_subset ht))).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hd t (hsub (interior_subset ht))).deriv]
            exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (interior_subset ht).2)
              (hcoef t (hsub (interior_subset ht))))
      rw [← hzero]
      exact hanti ⟨le_rfl, hqp⟩ ⟨hqp, le_rfl⟩ hqp
  dsimp [f] at hnonneg
  linarith

/-- The two-point Pinsker inequality of `bernoulli_nat_pinsker_interior` for all `p ∈ [0, 1]`
(still with `0 < q < 1`), by continuity of `x ln x`. -/
theorem bernoulli_nat_pinsker {p q : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : 0 < q) (hq1 : q < 1) :
    2 * (p - q) ^ 2 ≤ p * Real.log p + (1 - p) * Real.log (1 - p) -
      p * Real.log q - (1 - p) * Real.log (1 - q) := by
  have hcont : Continuous (fun p : ℝ =>
      p * Real.log p + (1 - p) * Real.log (1 - p) -
        p * Real.log q - (1 - p) * Real.log (1 - q)) :=
    ((Real.continuous_mul_log.add
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))).sub
      (continuous_id.mul continuous_const)).sub
      ((continuous_const.sub continuous_id).mul continuous_const)
  exact le_on_closure
    (s := Ioo (0 : ℝ) 1)
    (fun x hx => bernoulli_nat_pinsker_interior hx.1 hx.2 hq hq1)
    (by fun_prop) hcont.continuousOn
    (by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]; exact hp)
open Probability

/-- Two-point Pinsker inequality with base-two relative entropy: `2 TV(μ, ν)² ≤ ln 2 · D(μ ‖ ν)`
for laws on `Bool` with the support of `μ` contained in that of `ν`, including `ν` supported on a
single point. -/
theorem bernoulli_relEnt_pinsker (μ ν : FDist Bool)
    (hac : ∀ b, μ.p b ≠ 0 → ν.p b ≠ 0) :
    2 * (FDist.tv μ ν) ^ 2 ≤ Real.log 2 * FDist.relEnt μ ν := by
  have hm : (μ.p true : ℝ) + (μ.p false : ℝ) = 1 := by
    have h := μ.sum_real_p_eq_one
    simp [Fintype.univ_bool] at h
    exact h
  have hn : (ν.p true : ℝ) + (ν.p false : ℝ) = 1 := by
    have h := ν.sum_real_p_eq_one
    simp [Fintype.univ_bool] at h
    exact h
  by_cases hq : ν.p true = 0
  · have hp : μ.p true = 0 := by
      by_contra h
      exact hac true h hq
    have heq : μ = ν := by
      ext b
      cases b
      · simp only [hp, hq, NNReal.coe_zero, zero_add] at hm hn
        linarith
      · rw [hp, hq]
    subst ν
    simp [FDist.tv, FDist.relEnt_self]
  by_cases hs : ν.p false = 0
  · have hr : μ.p false = 0 := by
      by_contra h
      exact hac false h hs
    have heq : μ = ν := by
      ext b
      cases b
      · rw [hr, hs]
      · simp only [hr, hs, NNReal.coe_zero, add_zero] at hm hn
        linarith
    subst ν
    simp [FDist.tv, FDist.relEnt_self]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hterm (a b : NNReal) (hb : b ≠ 0) :
      Real.log 2 * FDist.relEntTerm a b =
        (a : ℝ) * Real.log (a : ℝ) - (a : ℝ) * Real.log (b : ℝ) := by
    by_cases ha : a = 0
    · simp [ha]
    · have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
      have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      unfold FDist.relEntTerm Probability.log2
      rw [ite_eq_right ha, Real.log_div ha' hb']
      field_simp
  have hnat := bernoulli_nat_pinsker
    (p := (μ.p true : ℝ)) (q := (ν.p true : ℝ))
    ⟨NNReal.coe_nonneg _, by linarith [NNReal.coe_nonneg (μ.p false)]⟩
    (by exact_mod_cast (pos_iff_ne_zero.mpr hq))
    (by
      have : (0 : ℝ) < (ν.p false : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hs)
      linarith)
  have hr : 1 - (μ.p true : ℝ) = (μ.p false : ℝ) := by linarith
  have hs' : 1 - (ν.p true : ℝ) = (ν.p false : ℝ) := by linarith
  rw [hr, hs'] at hnat
  rw [FDist.tv_bool_eq_abs_true, sq_abs, FDist.relEnt_bool_eq]
  have ht := hterm (μ.p true) (ν.p true) hq
  have hf := hterm (μ.p false) (ν.p false) hs
  nlinarith only [hnat, ht, hf]

/-- Lemma 8.4 of Khot–Moshkovitz (Pinsker's inequality): for finite laws with the support of `μ`
contained in that of `ν`, `∑ a, |μ a - ν a| ≤ √(2 ln 2 · D(μ ‖ ν))`. The left side is the full
`L¹` distance. -/
theorem lemma_8_4 {α : Type*} [Fintype α] (μ ν : FDist α)
    (hac : ∀ a, μ.p a ≠ 0 → ν.p a ≠ 0) :
    (∑ a, |(μ.p a : ℝ) - (ν.p a : ℝ)|) ≤
      Real.sqrt (2 * Real.log 2 * FDist.relEnt μ ν) := by
  classical
  let f : α → Bool := fun a => if ν.p a ≤ μ.p a then true else false
  have htv : FDist.tv (μ.map f) (ν.map f) = FDist.tv μ ν :=
    FDist.tv_map_positivePart_eq μ ν
  have hb := bernoulli_relEnt_pinsker (μ.map f) (ν.map f) (FDist.map_ac μ ν hac f)
  rw [htv] at hb
  have hd := FDist.relEnt_map_le μ ν hac f
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hbound := hb.trans (mul_le_mul_of_nonneg_left hd hlog)
  have hsquare : (∑ a, |(μ.p a : ℝ) - (ν.p a : ℝ)|) ^ 2 ≤
      2 * Real.log 2 * FDist.relEnt μ ν := by
    dsimp [FDist.tv] at hbound
    nlinarith only [hbound]
  exact Real.le_sqrt_of_sq_le hsquare

end UniqueGames.KhotMoshkovitz
