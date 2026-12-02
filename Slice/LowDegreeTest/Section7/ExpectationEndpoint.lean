import Slice.LowDegreeTest.Section7.ProductEndpoint
import PCP.LDT.Sampling

/-!
# Section 7: from a probability bound to an expectation bound

The large distance case of Section 7 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard,
*Low-Degree Testing Over Boolean Slices* (ECCC TR26-152), in expectation form. With the
corrected threshold `ε₀ / 4` of equation (21) (`ERRATA.md` E222), a matching restriction has
distance at least `2^(-20d) / 4` with probability at least `section7TerminalTailFactor k d / 2`,
so the expected matching-restriction distance is at least the product of the two.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

universe u

/-- The step after equations (24)–(26) of Section 7, with the corrected threshold `ε₀ / 4`.
There is `C ≥ 256` such that for `d ≥ 1`, `(d + 1)^C ≤ k` and `f` on
`{0,1}^n₁ × Slice (2 (k + t)) (k + t)` at distance more than `2^(-(4d+8))` from degree `d`, the
average over perfect matchings of the matching-restriction distance is at least
`(2^(-20d) / 4) · (section7TerminalTailFactor k d / 2)`. -/
theorem section7_largeDistance_matchingDistance_avg_ge :
    ∃ C : ℕ, 256 ≤ C ∧
      ∀ (k t n₁ d : ℕ) (G : Type u) [AddCommGroup G],
        1 ≤ d →
        (d + 1) ^ C ≤ k →
        ∀ f : BooleanCube n₁ → Slice (2 * (k + t)) (k + t) → G,
          1 / (2 : ℝ) ^ (4 * d + 8) <
              (mixedFunctionDistance (d := d) f : ℝ) →
          ((1 / (2 : ℝ) ^ (20 * d)) / 4) *
              (section7TerminalTailFactor k d / 2) ≤
            Probability.avg (fun M : PerfectMatching (k + t) =>
              (matchingRestrictionDistance (d := d) M f : ℝ)) := by
  obtain ⟨C, hC, hevent⟩ :=
    section7_largeDistance_completionProbability_ge.{u}
  refine ⟨C, hC, ?_⟩
  intro k t n₁ d G instG hd hsize f hfar
  let threshold : ℝ := (1 / (2 : ℝ) ^ (20 * d)) / 4
  let E : PerfectMatching (k + t) → Prop := fun M =>
    threshold ≤ (matchingRestrictionDistance (d := d) M f : ℝ)
  let Z : PerfectMatching (k + t) → ℝ := fun M =>
    matchingRestrictionDistance (d := d) M f
  have hprob : section7TerminalTailFactor k d / 2 ≤ Probability.eventProb E := by
    simpa only [E, threshold] using
      hevent k t n₁ d G hd hsize f hfar
  have hZnonneg : ∀ M : PerfectMatching (k + t), 0 ≤ Z M := by
    intro M
    dsimp [Z]
    unfold matchingRestrictionDistance
    positivity
  have hmass : Probability.eventProb E * threshold ≤ Probability.avg Z :=
    PCP.eventProb_mul_le_avg_of_event_imp_le E Z hZnonneg
      (fun _ hM => hM)
  have hthreshold0 : 0 ≤ threshold := by
    dsimp [threshold]
    positivity
  calc
    ((1 / (2 : ℝ) ^ (20 * d)) / 4) *
          (section7TerminalTailFactor k d / 2) =
        threshold * (section7TerminalTailFactor k d / 2) := by rfl
    _ ≤ threshold * Probability.eventProb E :=
      mul_le_mul_of_nonneg_left hprob hthreshold0
    _ = Probability.eventProb E * threshold := by ring
    _ ≤ Probability.avg Z := hmass

end

end Slice.LowDegreeTest
