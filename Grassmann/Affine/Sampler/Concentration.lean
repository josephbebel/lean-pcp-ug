import Grassmann.Affine.Sampler.SecondMoment

/-!
# Finite sampler concentration from one- and two-point inclusion bounds

A second-moment (Chebyshev) bound for finite samplers. If every point is included in the sampled
set with probability `sampleCard / |Point|` and two distinct points with probability at most the
square of that, then the density of an event `E` in the sample is an unbiased estimate of
`P(E)` with variance at most `P(E) / sampleCard`. Consequently, if `P(E) ≥ a > 0`, the sampled
density falls below `a / 2` with probability at most `4 / (sampleCard · a)`
(`density_lower_tail_le_four_div_sampleCard_mul`). The inclusion probabilities are hypotheses;
for subflat sampling they come from affine-Grassmann counting.
-/

namespace Grassmann.Affine

open scoped BigOperators
open Probability Codes

noncomputable section

namespace SecondMoment

variable {Ω Point : Type*}

/-- Event count is the numerator of uniform event probability. -/
theorem eventProb_eq_eventCount_div_card
    [Fintype Point] (E : Point → Prop) :
    eventProb E =
      eventCount (Point := Point) E / (Fintype.card Point : ℝ) := by
  rfl

/-- For a fixed point `x`, the probability that `E x` holds and the sample contains `x` is
`[E x] · p₁`. -/
theorem eventProb_with_fixed_point_eq
    [Fintype Ω] (contains : Ω → Point → Prop) (E : Point → Prop)
    {p₁ : ℝ}
    (hpoint : ∀ x : Point, eventProb (fun ω : Ω => contains ω x) = p₁)
    (x : Point) :
    eventProb (fun ω : Ω => E x ∧ contains ω x) =
      Agreement.propIndicator (E x) * p₁ := by
  classical
  by_cases hx : E x
  · have heq :
        (fun ω : Ω => E x ∧ contains ω x) =
          fun ω : Ω => contains ω x := by
      funext ω
      simp [hx]
    rw [heq, hpoint x]
    simp [Agreement.propIndicator, hx]
  · have heq :
        (fun ω : Ω => E x ∧ contains ω x) =
          fun _ω : Ω => False := by
      funext ω
      simp [hx]
    rw [heq, eventProb_false]
    simp [Agreement.propIndicator, hx]

/-- First moment of the hit count: if every point is included with probability `p₁`, then
`E[hitCount] = |E| · p₁`. -/
theorem avg_hitCount_eq_eventCount_mul_point
    [Fintype Ω] [Fintype Point] [DecidableEq Point]
    (contains : Ω → Point → Prop) (E : Point → Prop)
    {p₁ : ℝ}
    (hpoint : ∀ x : Point, eventProb (fun ω : Ω => contains ω x) = p₁) :
    Probability.avg (fun ω : Ω => hitCount contains E ω) =
      eventCount (Point := Point) E * p₁ := by
  classical
  calc
    Probability.avg (fun ω : Ω => hitCount contains E ω)
        = ∑ x : Point, eventProb (fun ω : Ω => E x ∧ contains ω x) := by
          change Probability.avg
              (fun ω : Ω =>
                ∑ x : Point, Agreement.propIndicator (E x ∧ contains ω x)) =
            ∑ x : Point, eventProb (fun ω : Ω => E x ∧ contains ω x)
          rw [← Codes.HadLintest.sum_eventProb_eq_avg_sum
            (Ω := Ω) (ι := Point) (s := (Finset.univ : Finset Point))
            (P := fun x ω => E x ∧ contains ω x)]
    _ = ∑ x : Point, Agreement.propIndicator (E x) * p₁ := by
          apply Finset.sum_congr rfl
          intro x _hx
          exact eventProb_with_fixed_point_eq contains E hpoint x
    _ = eventCount (Point := Point) E * p₁ := by
          rw [eventCount, Finset.sum_mul]

/-- First moment of the sampled density: `E[density] = |E| · p₁ / sampleCard`. -/
theorem avg_density_eq_eventCount_mul_point_div_sampleCard
    [Fintype Ω] [Fintype Point] [DecidableEq Point]
    (contains : Ω → Point → Prop) (E : Point → Prop)
    (sampleCard : ℕ) {p₁ : ℝ}
    (hpoint : ∀ x : Point, eventProb (fun ω : Ω => contains ω x) = p₁) :
    Probability.avg (fun ω : Ω => density contains E sampleCard ω) =
      eventCount (Point := Point) E * p₁ / (sampleCard : ℝ) := by
  calc
    Probability.avg (fun ω : Ω => density contains E sampleCard ω)
        = Probability.avg (fun ω : Ω => hitCount contains E ω) / (sampleCard : ℝ) := by
          unfold density Probability.avg
          rw [← Finset.sum_div]
          ring
    _ = eventCount (Point := Point) E * p₁ / (sampleCard : ℝ) := by
          rw [avg_hitCount_eq_eventCount_mul_point contains E hpoint]

/--
If every point is included with probability `sampleCard / |Point|`, then the
sampled density is unbiased.
-/
theorem avg_density_eq_eventProb_of_point_marginal
    [Fintype Ω] [Fintype Point] [Nonempty Point] [DecidableEq Point]
    (contains : Ω → Point → Prop) (E : Point → Prop)
    {sampleCard : ℕ} (hsampleCard_pos : 0 < sampleCard)
    (hpoint :
      ∀ x : Point,
        eventProb (fun ω : Ω => contains ω x) =
          (sampleCard : ℝ) / (Fintype.card Point : ℝ)) :
    Probability.avg (fun ω : Ω => density contains E sampleCard ω) =
      eventProb E := by
  have hsample_ne : (sampleCard : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hsampleCard_pos
  have hcard_ne : (Fintype.card Point : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := Point))
  rw [avg_density_eq_eventCount_mul_point_div_sampleCard contains E sampleCard hpoint]
  rw [eventProb_eq_eventCount_div_card]
  field_simp [hsample_ne, hcard_ne]

/--
Second moment of the sampled density: under one-point inclusion probability
`sampleCard / |Point|` and two-point inclusion probability at most its square,
`E[density²] ≤ P(E)² + P(E) / sampleCard`.
-/
theorem avg_density_sq_le_eventProb_sq_add_eventProb_div_sampleCard
    [Fintype Ω] [Fintype Point] [Nonempty Point] [DecidableEq Point]
    (contains : Ω → Point → Prop) (E : Point → Prop)
    {sampleCard : ℕ} (hsampleCard_pos : 0 < sampleCard)
    (hpoint :
      ∀ x : Point,
        eventProb (fun ω : Ω => contains ω x) =
          (sampleCard : ℝ) / (Fintype.card Point : ℝ))
    (hpair :
      ∀ x y : Point, x ≠ y →
        eventProb (fun ω : Ω => contains ω x ∧ contains ω y) ≤
          ((sampleCard : ℝ) / (Fintype.card Point : ℝ)) ^ (2 : ℕ)) :
    Probability.avg (fun ω : Ω => density contains E sampleCard ω ^ (2 : ℕ)) ≤
      eventProb E ^ (2 : ℕ) + eventProb E / (sampleCard : ℝ) := by
  classical
  let M : ℝ := eventCount (Point := Point) E
  let N : ℝ := Fintype.card Point
  let s : ℝ := sampleCard
  have hs_pos : 0 < s := by
    dsimp [s]
    exact_mod_cast hsampleCard_pos
  have hN_pos : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance)
  have hM_nonneg : 0 ≤ M := by
    dsimp [M, eventCount]
    exact Finset.sum_nonneg fun x _hx => by
      by_cases hE : E x <;> simp [Agreement.propIndicator, hE]
  have hsecond :=
    avg_density_sq_le_eventCount_mul_point_add_offDiag_mul_pair
      contains E hsampleCard_pos
      (p₁ := s / N) (p₂ := (s / N) ^ (2 : ℕ))
      (by simpa [s, N] using hpoint)
      (by simpa [s, N] using hpair)
  have harith :
      (M * (s / N) + (M ^ (2 : ℕ) - M) * (s / N) ^ (2 : ℕ)) /
          s ^ (2 : ℕ) ≤
        (M / N) ^ (2 : ℕ) + (M / N) / s := by
    field_simp [ne_of_gt hs_pos, ne_of_gt hN_pos]
    nlinarith [hM_nonneg, sq_nonneg s, sq_nonneg N]
  have hprob : eventProb E = M / N := by
    dsimp [M, N]
    rw [eventProb_eq_eventCount_div_card]
  calc
    Probability.avg (fun ω : Ω => density contains E sampleCard ω ^ (2 : ℕ))
        ≤ (M * (s / N) + (M ^ (2 : ℕ) - M) * (s / N) ^ (2 : ℕ)) /
            s ^ (2 : ℕ) := by
          simpa [M, N, s] using hsecond
    _ ≤ (M / N) ^ (2 : ℕ) + (M / N) / s := harith
    _ = eventProb E ^ (2 : ℕ) + eventProb E / (sampleCard : ℝ) := by
          rw [hprob]

/-- Under the same inclusion hypotheses, the variance of the sampled density is at most
`P(E) / sampleCard`. -/
theorem density_variance_le_eventProb_div_sampleCard
    [Fintype Ω] [Nonempty Ω] [Fintype Point] [Nonempty Point] [DecidableEq Point]
    (contains : Ω → Point → Prop) (E : Point → Prop)
    {sampleCard : ℕ} (hsampleCard_pos : 0 < sampleCard)
    (hpoint :
      ∀ x : Point,
        eventProb (fun ω : Ω => contains ω x) =
          (sampleCard : ℝ) / (Fintype.card Point : ℝ))
    (hpair :
      ∀ x y : Point, x ≠ y →
        eventProb (fun ω : Ω => contains ω x ∧ contains ω y) ≤
          ((sampleCard : ℝ) / (Fintype.card Point : ℝ)) ^ (2 : ℕ)) :
    Probability.avg
        (fun ω : Ω =>
          (density contains E sampleCard ω - eventProb E) ^ (2 : ℕ)) ≤
      eventProb E / (sampleCard : ℝ) := by
  have hmean :=
    avg_density_eq_eventProb_of_point_marginal
      contains E hsampleCard_pos hpoint
  have hsecond :=
    avg_density_sq_le_eventProb_sq_add_eventProb_div_sampleCard
      contains E hsampleCard_pos hpoint hpair
  have hvar :=
    variance_le_of_second_moment_bound
      (Z := fun ω : Ω => density contains E sampleCard ω)
      (μ := eventProb E) (β := 1 / (sampleCard : ℝ)) hmean
      (by simpa [div_eq_mul_inv] using hsecond)
  simpa [div_eq_mul_inv] using hvar

/--
Chebyshev lower-tail bound for sampled densities: if `0 < a ≤ P(E)`, then the sampled density of
`E` is below `a / 2` with probability at most `4 / (sampleCard · a)`.
-/
theorem density_lower_tail_le_four_div_sampleCard_mul
    [Fintype Ω] [Nonempty Ω] [Fintype Point] [Nonempty Point] [DecidableEq Point]
    (contains : Ω → Point → Prop) (E : Point → Prop)
    {sampleCard : ℕ} (hsampleCard_pos : 0 < sampleCard)
    {a : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ eventProb E)
    (hpoint :
      ∀ x : Point,
        eventProb (fun ω : Ω => contains ω x) =
          (sampleCard : ℝ) / (Fintype.card Point : ℝ))
    (hpair :
      ∀ x y : Point, x ≠ y →
        eventProb (fun ω : Ω => contains ω x ∧ contains ω y) ≤
          ((sampleCard : ℝ) / (Fintype.card Point : ℝ)) ^ (2 : ℕ)) :
    eventProb (fun ω : Ω => density contains E sampleCard ω < a / 2) ≤
      4 / ((sampleCard : ℝ) * a) := by
  have hvar :=
    density_variance_le_eventProb_div_sampleCard
      contains E hsampleCard_pos hpoint hpair
  have htail :=
    lower_tail_of_variance_le
      (Z := fun ω : Ω => density contains E sampleCard ω)
      (μ := eventProb E) (a := a) (β := 1 / (sampleCard : ℝ))
      ha_pos ha_le (by simpa [div_eq_mul_inv] using hvar)
  have hsample_ne : (sampleCard : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hsampleCard_pos
  calc
    eventProb (fun ω : Ω => density contains E sampleCard ω < a / 2)
        ≤ 4 * (1 / (sampleCard : ℝ)) / a := htail
    _ = 4 / ((sampleCard : ℝ) * a) := by
        field_simp [hsample_ne]

end SecondMoment

end

end Grassmann.Affine
