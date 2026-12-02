import Probability.FiniteMass.Basic

/-!
# Second moment of a score on agreeing edges

The analytic inequality behind rounding a strategy by squared scores. For a score bounded
between zero and one with mean at least `c`, and an agreement event whose complement (the
rejection event) has mass at most `ν < 1`, the second moment of the score restricted to agreeing
edges is at least `max (c - ν) 0 ^ 2 / (1 - ν)`.

The proof completes the square at `t = (c - ν) / (1 - ν)`. This gives the same estimate as
conditional Cauchy-Schwarz and also covers the case where the agreement event has zero mass.
-/

namespace Probability.FiniteProbabilityMass

open scoped BigOperators

/-- The agreeing-edge second-moment estimate: if `0 ≤ C ≤ 1`, `c ≤ 𝔼 C` and the rejection
event has mass at most `ν < 1`, then `𝔼[C² · 1_agree] ≥ max (c - ν) 0 ^ 2 / (1 - ν)`.
The expectation is taken under the edge law `P`. -/
theorem agree_secondMoment_ge {E : Type*} [Fintype E] (P : FiniteProbabilityMass E)
    (agree : E → Prop) [DecidablePred agree] (C : E → ℝ) (c ν : ℝ)
    (hC : ∀ e, 0 ≤ C e ∧ C e ≤ 1)
    (hscore : c ≤ P.avg C)
    (hreject : P.avg (fun e => if agree e then 0 else 1) ≤ ν)
    (hν : ν < 1) :
    max (c - ν) 0 ^ 2 / (1 - ν) ≤
      P.avg (fun e => if agree e then C e ^ 2 else 0) := by
  have hd : 0 < 1 - ν := sub_pos.mpr hν
  have hnonneg : 0 ≤ P.avg (fun e => if agree e then C e ^ 2 else 0) :=
    P.avg_nonneg fun e => by split <;> positivity
  by_cases hcν : c ≤ ν
  · rw [max_eq_right (sub_nonpos.mpr hcν)]
    simp [hnonneg]
  have hb : 0 < c - ν := sub_pos.mpr (lt_of_not_ge hcν)
  have hc : c ≤ 1 := by
    have havg := P.avg_le_of_pointwise (fun e => (hC e).2)
    rw [P.avg_const] at havg
    exact hscore.trans havg
  let t := (c - ν) / (1 - ν)
  have ht0 : 0 ≤ t := le_of_lt (div_pos hb hd)
  have ht1 : t ≤ 1 := by
    apply (div_le_one hd).mpr
    linarith
  have htcoef : 0 ≤ 2 * t - t ^ 2 := by nlinarith
  have hpoint (e : E) :
      2 * t * C e - t ^ 2 - (2 * t - t ^ 2) *
          (if agree e then 0 else 1) ≤
        (if agree e then C e ^ 2 else 0) := by
    by_cases he : agree e
    · simp [he]
      nlinarith [sq_nonneg (C e - t)]
    · simp [he]
      nlinarith [(hC e).2]
  have hmean := P.avg_le_of_pointwise hpoint
  have hexpand :
      P.avg (fun e => 2 * t * C e - t ^ 2 -
        (2 * t - t ^ 2) * (if agree e then 0 else 1)) =
      2 * t * P.avg C - t ^ 2 -
        (2 * t - t ^ 2) * P.avg (fun e => if agree e then 0 else 1) := by
    unfold avg
    have hconst : (∑ e, P.weight e * t ^ 2) = t ^ 2 := by
      rw [← Finset.sum_mul, P.total, one_mul]
    calc
      _ = 2 * t * (∑ e, P.weight e * C e) -
          (∑ e, P.weight e * t ^ 2) -
          (2 * t - t ^ 2) * (∑ e, P.weight e * (if agree e then 0 else 1)) := by
        rw [Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro e _
        ring
      _ = _ := by rw [hconst]
  rw [hexpand] at hmean
  have hbound :
      2 * t * c - t ^ 2 - (2 * t - t ^ 2) * ν ≤
        P.avg (fun e => if agree e then C e ^ 2 else 0) := by
    nlinarith [mul_le_mul_of_nonneg_left hscore (by positivity : 0 ≤ 2 * t),
      mul_le_mul_of_nonneg_left hreject htcoef]
  rw [max_eq_left (le_of_lt hb)]
  have hid : 2 * t * c - t ^ 2 - (2 * t - t ^ 2) * ν =
      (c - ν) ^ 2 / (1 - ν) := by
    dsimp [t]
    field_simp
    ring
  rw [hid] at hbound
  exact hbound

end Probability.FiniteProbabilityMass
