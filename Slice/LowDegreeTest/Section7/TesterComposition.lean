import Slice.LowDegreeTest.Section7.SliceDistance
import Slice.LowDegreeTest.GridTester

/-!
# Algorithm 1 on large balanced slices (TR26-152, Section 7)

For Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *Low-Degree Testing Over Boolean Slices*
(ECCC TR26-152). For `1 ≤ d` and `(d + 1)^Csize ≤ n`, this file combines the Section 7 lower
bound on the expected cube distance of a random matching restriction
(`section7_balancedSlice_cubeDistance_avg_ge`) with the Boolean-cube tester lifted along a random
matching (`exists_matchingLiftTester`), giving a tester for degree `d` on `Slice (2 * n) n`
(`exists_section7LargeBalancedSliceTester`).
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

universe u

lemma section7ExpectedDistanceFactor_pos (k d : ℕ) :
    0 < section7ExpectedDistanceFactor k d := by
  unfold section7ExpectedDistanceFactor section7TerminalTailFactor
  positivity

/-- Theorem 1.1 of TR26-152 for `1 ≤ d` and `(d + 1)^Csize ≤ n`: there are constants `Csize ≥ 256`,
`Cquery` and `cGrid > 0` such that the matching lift of a cube tester with at most
`2^(Cquery * (d + 1))` queries accepts every degree-`d` function on `Slice (2 * n) n` and rejects
`f` with probability at least `cGrid · section7ExpectedDistanceFactor ((d + 1)^Csize) d · δ_d(f)`.
-/
theorem exists_section7LargeBalancedSliceTester :
    ∃ Csize Cquery : ℕ, ∃ cGrid : ℝ,
      256 ≤ Csize ∧ 0 < cGrid ∧
      (∀ d : ℕ,
        0 < cGrid *
          section7ExpectedDistanceFactor ((d + 1) ^ Csize) d) ∧
      ∀ (G : Type u) [AddCommGroup G] (d n : ℕ),
        1 ≤ d →
        (d + 1) ^ Csize ≤ n →
        ∃ q : ℕ,
          ∃ T : FiniteQueryTest.{0, u, 0} (BooleanCube n) G q,
            q ≤ 2 ^ (Cquery * (d + 1)) ∧
            (matchingLift T).PerfectCompleteness
              (fun f => GroupPolynomial.IsPolynomialOfDegreeAtMost
                sliceCoordinate d f) ∧
            ∀ f : Slice (2 * n) n → G,
              (cGrid *
                  section7ExpectedDistanceFactor ((d + 1) ^ Csize) d) *
                  claim81SliceDegreeDistance (d := d) f ≤
                (matchingLift T).rejectionProbability f := by
  obtain ⟨Csize, hCsize, hexpect⟩ :=
    section7_balancedSlice_cubeDistance_avg_ge.{u}
  obtain ⟨Cquery, cGrid, hcGrid, htester⟩ :=
    exists_matchingLiftTester.{u}
  refine ⟨Csize, Cquery, cGrid, hCsize, hcGrid, ?_, ?_⟩
  · intro d
    exact mul_pos hcGrid
      (section7ExpectedDistanceFactor_pos ((d + 1) ^ Csize) d)
  · intro G instG d n hd hsize
    have hn : 1 ≤ n := by
      calc
        1 ≤ (d + 1) ^ Csize := one_le_pow₀ (by omega)
        _ ≤ n := hsize
    obtain ⟨q, T, hq, hcomplete, hsound⟩ :=
      htester G d n hn
    refine ⟨q, T, hq, hcomplete, ?_⟩
    intro f
    have hexpectAt := hexpect n d G hd hsize f
    rw [mixedFunctionDistance_eq_sliceDegreeDistance_zero f] at hexpectAt
    have hlift := hsound f
    calc
      (cGrid * section7ExpectedDistanceFactor ((d + 1) ^ Csize) d) *
          claim81SliceDegreeDistance (d := d) f =
          cGrid *
            (section7ExpectedDistanceFactor ((d + 1) ^ Csize) d *
              claim81SliceDegreeDistance (d := d) f) := by ring
      _ ≤ cGrid * Probability.avg (fun M : PerfectMatching n =>
          cubeDegreeDistance (d := d)
            (fun b => f (matchingCompletion M b))) :=
        mul_le_mul_of_nonneg_left hexpectAt (le_of_lt hcGrid)
      _ ≤ (matchingLift T).rejectionProbability f := hlift

end

end Slice.LowDegreeTest
