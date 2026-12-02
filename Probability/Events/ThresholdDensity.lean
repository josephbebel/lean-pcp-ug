import Probability.Events.Bounds

/-!
# Threshold densities from average lower bounds

For a function `f ≤ 1` on a finite uniform sample space, a lower bound on the average of `f`
gives a lower bound on the probability that `f` exceeds a threshold. This file proves the weak
form (`ε - a ≤ Pr[a ≤ f]` when `ε ≤ avg f`), its half-threshold case `a = ε/2`, and the strict
form `avg f ≤ θ + Pr[θ < f]` with its contrapositive. Each follows by averaging a pointwise
indicator bound.
-/

namespace Probability

noncomputable section

/--
If `0 ≤ a`, `f ≤ 1` pointwise and its average is at least `ε`, then the set where
`f ≥ a` has probability at least `ε - a`.
-/
theorem eventProb_threshold_ge_avg_sub_threshold
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) {ε a : ℝ}
    (ha_nonneg : 0 ≤ a)
    (havg : ε ≤ Probability.avg f)
    (hf_le_one : ∀ ω : Ω, f ω ≤ 1) :
    ε - a ≤ eventProb (fun ω : Ω => a ≤ f ω) := by
  classical
  have hpoint :
      ∀ ω : Ω, f ω ≤ propIndicator (a ≤ f ω) + a := by
    intro ω
    by_cases hgood : a ≤ f ω
    · have hle : f ω ≤ 1 := hf_le_one ω
      simp [propIndicator, hgood]
      linarith
    · have hle : f ω ≤ a := le_of_lt (not_le.mp hgood)
      simp [propIndicator, hgood]
      exact hle
  apply sub_le_iff_le_add.mpr
  calc
    ε ≤ Probability.avg f := havg
    _ ≤ Probability.avg (fun ω : Ω => propIndicator (a ≤ f ω) + a) := Probability.avg_le_avg' hpoint
    _ = eventProb (fun ω : Ω => a ≤ f ω) + a := by
      rw [avg_add_const]
      rfl

/--
Half-threshold form: if `0 ≤ ε`, `avg f ≥ ε` and `f ≤ 1`, then `{f ≥ ε/2}` has density
at least `ε/2`.
-/
theorem eventProb_half_threshold_ge_half_of_avg_ge
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) {ε : ℝ}
    (hε_nonneg : 0 ≤ ε)
    (havg : ε ≤ Probability.avg f)
    (hf_le_one : ∀ ω : Ω, f ω ≤ 1) :
    ε / 2 ≤ eventProb (fun ω : Ω => ε / 2 ≤ f ω) := by
  have h :=
    eventProb_threshold_ge_avg_sub_threshold
      (f := f) (ε := ε) (a := ε / 2)
      (by linarith) havg hf_le_one
  linarith

end

end Probability

/-! ## Strict thresholds -/

namespace Probability
section

open Probability

noncomputable section

variable {Ω : Type*}

/--
If `0 ≤ θ` and `f ≤ 1` pointwise, then the average of `f` is at most `θ` plus the probability
that `f` exceeds `θ`.  This Markov-style bound is used in the analysis of the low-degree test of
Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*, to extract dense sets
of directions.
-/
theorem avg_le_threshold_add_eventProb_gt_threshold
    [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) {θ : ℝ}
    (hθ_nonneg : 0 ≤ θ) (hf_le_one : ∀ ω : Ω, f ω ≤ 1) :
    Probability.avg f ≤ θ + eventProb (fun ω : Ω => θ < f ω) := by
  classical
  have hpoint :
      ∀ ω : Ω,
        f ω ≤ Probability.propIndicator (θ < f ω) + θ := by
    intro ω
    by_cases hω : θ < f ω
    · simp [Probability.propIndicator, hω]
      linarith [hf_le_one ω]
    · simpa [Probability.propIndicator, hω] using le_of_not_gt hω
  calc
    Probability.avg f ≤ Probability.avg (fun ω : Ω => Probability.propIndicator (θ < f ω) + θ) :=
      Probability.avg_le_avg' hpoint
    _ = eventProb (fun ω : Ω => θ < f ω) + θ := by
      rw [avg_add_const]
      rfl
    _ = θ + eventProb (fun ω : Ω => θ < f ω) := add_comm _ _

/--
Contrapositive form: if `0 ≤ θ`, `f ≤ 1` and `avg f > θ + β`, then the probability
that `f` exceeds `θ` is larger than `β`.
-/
theorem eventProb_gt_threshold_gt_of_avg_gt
    [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) {θ β : ℝ}
    (hθ_nonneg : 0 ≤ θ) (hf_le_one : ∀ ω : Ω, f ω ≤ 1)
    (havg : θ + β < Probability.avg f) :
    β < eventProb (fun ω : Ω => θ < f ω) := by
  have hupper := avg_le_threshold_add_eventProb_gt_threshold
    (Ω := Ω) f hθ_nonneg hf_le_one
  linarith

end

end
end Probability
