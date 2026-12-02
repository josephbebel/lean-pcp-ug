import Slice.LowDegreeTest.Section7.RestrictionReindex
import Slice.LowDegreeTest.Section5.SmallDistanceSampling
import Probability.Events.ThresholdDensity

/-!
# Equation (21) of TR26-152, corrected

In Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *Low-Degree Testing Over Boolean Slices*
(ECCC TR26-152), equation (21) in the large-distance case of Section 7 claims that a uniform
matching completion has distance at least `ε₀/2` with probability at least `1/2`, citing
Lemma 5.2. Lemma 5.2 gives only an expectation bound, which does not imply this tail at that
threshold. This file proves the tail bound that Lemma 5.2 does give: distance at least `ε₀/4`
with probability at least `ε₀/4`. This is still enough for the paper's `exp(-d^{O(1)})`
rejection probability (see `Slice/LowDegreeTest/ERRATA.md`, E222).
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- Every matching-restriction distance is at most one. Together with Lemma 5.2's average
bound, this gives a lower bound on the probability of a large distance. -/
lemma matchingRestrictionDistance_le_one
    {n₁ n₀ d : ℕ} {G : Type*} [AddCommGroup G]
    (M : PerfectMatching n₀)
    (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G) :
    (matchingRestrictionDistance (d := d) M f : ℝ) ≤ 1 := by
  rcases matchingRestrictionErrorCard_spec (d := d) M f with
    ⟨p, hp, hcard⟩
  have herror :
      (matchingErrorSet M f p).card ≤
        Fintype.card (BooleanCube n₁ × BooleanCube n₀) := by
    unfold matchingErrorSet
    exact Finset.card_filter_le _ _
  have hdomain :
      Fintype.card (BooleanCube n₁ × BooleanCube n₀) =
        2 ^ (n₁ + n₀) := by
    simp [BooleanCube, pow_add]
  have hnat :
      matchingRestrictionErrorCard (d := d) M f ≤ 2 ^ (n₁ + n₀) := by
    rw [← hcard, ← hdomain]
    exact herror
  have hrat : matchingRestrictionDistance (d := d) M f ≤ (1 : ℚ) := by
    unfold matchingRestrictionDistance
    apply (div_le_one (by positivity : (0 : ℚ) < (2 : ℚ) ^ (n₁ + n₀))).2
    exact_mod_cast hnat
  exact_mod_cast hrat

/-- Corrected equation (21). There is `C ≥ 256` such that for `1 ≤ d`, `(d + 1)^C ≤ n₀`, and
`0 ≤ ε₀ ≤ Δ ≤ 2^(-(4d+8))`, where `Δ` is the mixed distance of `f`, a uniformly random perfect
matching `M` satisfies `ε₀/4 ≤ δ_d(f^{(M)})` with probability at least `ε₀/4`.

For the paper's `ε₀ = 2^(-20d)` this is an `exp(-O(d))` tail, which suffices for the final
`exp(-d^{O(1)})` rejection probability. -/
theorem equation21_corrected_smallDistanceCompletionTail :
    ∃ C : ℕ, 256 ≤ C ∧
      ∀ (n₁ n₀ d : ℕ) (G : Type*) [AddCommGroup G],
        1 ≤ d →
        ∀ (epsilon0 : ℝ)
          (f : BooleanCube n₁ → Slice (2 * n₀) n₀ → G),
          0 ≤ epsilon0 →
          epsilon0 ≤ (mixedFunctionDistance (d := d) f : ℝ) →
          (mixedFunctionDistance (d := d) f : ℝ) ≤
            1 / (2 : ℝ) ^ (4 * d + 8) →
          (d + 1) ^ C ≤ n₀ →
          epsilon0 / 4 ≤
            Probability.eventProb (fun M : PerfectMatching n₀ =>
              epsilon0 / 4 ≤
                (matchingRestrictionDistance (d := d) M f : ℝ)) := by
  obtain ⟨C, hC, hsmall⟩ := lemma52_small_distance
  refine ⟨C, hC, ?_⟩
  intro n₁ n₀ d G instG hd epsilon0 f hε0 hε0Delta hDeltaSmall hsize
  let Delta : ℝ := mixedFunctionDistance (d := d) f
  let X : PerfectMatching n₀ → ℝ := fun M =>
    matchingRestrictionDistance (d := d) M f
  let : Nonempty (PerfectMatching n₀) := perfectMatching_nonempty n₀
  have hDelta : 0 ≤ Delta := by
    exact hε0.trans hε0Delta
  have havg : Delta / 2 ≤ Probability.avg X := by
    exact hsmall n₁ n₀ d G hd f hDeltaSmall hsize
  have hDeltaTail : Delta / 4 ≤
      Probability.eventProb (fun M : PerfectMatching n₀ => Delta / 4 ≤ X M) := by
    have hthreshold := Probability.eventProb_threshold_ge_avg_sub_threshold
      X (ε := Delta / 2) (a := Delta / 4)
      (by positivity) havg
      (fun M => matchingRestrictionDistance_le_one (d := d) M f)
    calc
      Delta / 4 = Delta / 2 - Delta / 4 := by ring
      _ ≤ Probability.eventProb (fun M : PerfectMatching n₀ => Delta / 4 ≤ X M) :=
        hthreshold
  have hevent :
      Probability.eventProb (fun M : PerfectMatching n₀ => Delta / 4 ≤ X M) ≤
        Probability.eventProb (fun M : PerfectMatching n₀ => epsilon0 / 4 ≤ X M) := by
    apply Probability.eventProb_mono
    intro M hM
    exact (div_le_div_of_nonneg_right hε0Delta (by norm_num)).trans hM
  calc
    epsilon0 / 4 ≤ Delta / 4 :=
      div_le_div_of_nonneg_right hε0Delta (by norm_num)
    _ ≤ Probability.eventProb (fun M : PerfectMatching n₀ => Delta / 4 ≤ X M) :=
      hDeltaTail
    _ ≤ Probability.eventProb (fun M : PerfectMatching n₀ => epsilon0 / 4 ≤ X M) :=
      hevent

end

end Slice.LowDegreeTest
