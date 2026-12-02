import Slice.LowDegreeTest.Section7.DegreeZero

/-!
# Theorem 1.1 of TR26-152: low-degree testing on balanced slices

For Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *Low-Degree Testing Over Boolean Slices*
(ECCC TR26-152). This file proves Theorem 1.1 (`exists_balancedSliceLowDegreeTester`) by
combining three cases: degree `0`, slices with `n ≤ (d + 1)^Csize`
(`section7_smallDimension_cubeDistance_avg_ge`), and larger slices
(`section7_balancedSlice_cubeDistance_avg_ge`).
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

universe u

/-- Theorem 1.1 of TR26-152. There are `Cquery` and a positive `c : ℕ → ℝ` such that for every
abelian group `G`, degree `d` and `n ≥ 1` there is a test on `Slice (2 * n) n` with at most
`2^(Cquery * (d + 1))` queries that accepts every degree-`d` function with probability one and
rejects every `f` with probability at least `c d · δ_d(f)`. The query bound `exp(O(d))` is
stronger than the paper's `exp(d^{O(1)})`. -/
theorem exists_balancedSliceLowDegreeTester :
    ∃ Cquery : ℕ, ∃ c : ℕ → ℝ,
      (∀ d : ℕ, 0 < c d) ∧
      ∀ (G : Type u) [AddCommGroup G] (d n : ℕ), 1 ≤ n →
        ∃ q : ℕ,
          ∃ T : FiniteQueryTest.{0, u, 0} (Slice (2 * n) n) G q,
            q ≤ 2 ^ (Cquery * (d + 1)) ∧
            T.PerfectCompleteness
              (fun f => GroupPolynomial.IsPolynomialOfDegreeAtMost
                sliceCoordinate d f) ∧
            ∀ f : Slice (2 * n) n → G,
              c d * claim81SliceDegreeDistance (d := d) f ≤
                T.rejectionProbability f := by
  obtain ⟨Csize, _hCsize, hexpectLarge⟩ :=
    section7_balancedSlice_cubeDistance_avg_ge.{u}
  obtain ⟨Cgrid, cGrid, hcGrid, htester⟩ :=
    exists_matchingLiftTester.{u}
  let Cquery := Cgrid + 1
  let c : ℕ → ℝ := fun d =>
    if d = 0 then 1 else
      cGrid * min
        (section7SmallDimensionExpectedFactor ((d + 1) ^ Csize) d)
        (section7ExpectedDistanceFactor ((d + 1) ^ Csize) d)
  refine ⟨Cquery, c, ?_, ?_⟩
  · intro d
    by_cases hd0 : d = 0
    · simp [c, hd0]
    · rw [show c d = cGrid * min
          (section7SmallDimensionExpectedFactor ((d + 1) ^ Csize) d)
          (section7ExpectedDistanceFactor ((d + 1) ^ Csize) d) by
        simp [c, hd0]]
      exact mul_pos hcGrid (lt_min
        (section7SmallDimensionExpectedFactor_pos ((d + 1) ^ Csize) d)
        (section7ExpectedDistanceFactor_pos ((d + 1) ^ Csize) d))
  · intro G instG d n hn
    by_cases hd0 : d = 0
    · subst d
      refine ⟨2, constantPairSliceTest, ?_,
        constantPairSliceTest_perfectCompleteness, ?_⟩
      · dsimp [Cquery]
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ ((Cgrid + 1) * (0 + 1)) :=
            Nat.pow_le_pow_right (by decide) (by omega)
      · intro f
        simpa [c] using
          constantPairSliceTest_rejectionProbability_ge_degreeZeroDistance f
    · have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
      obtain ⟨q, T, hq, hcomplete, hsound⟩ := htester G d n hn
      refine ⟨q, matchingLift T, ?_, hcomplete, ?_⟩
      · calc
          q ≤ 2 ^ (Cgrid * (d + 1)) := hq
          _ ≤ 2 ^ ((Cgrid + 1) * (d + 1)) :=
            Nat.pow_le_pow_right (by decide) (by
              rw [Nat.add_mul]
              omega)
          _ = 2 ^ (Cquery * (d + 1)) := by rfl
      · intro f
        let delta : ℝ := claim81SliceDegreeDistance (d := d) f
        let smallFactor : ℝ :=
          section7SmallDimensionExpectedFactor ((d + 1) ^ Csize) d
        let largeFactor : ℝ :=
          section7ExpectedDistanceFactor ((d + 1) ^ Csize) d
        have hdelta0 : 0 ≤ delta := by
          dsimp [delta, claim81SliceDegreeDistance]
          positivity
        have hexpect : min smallFactor largeFactor * delta ≤
            Probability.avg (fun M : PerfectMatching n =>
              cubeDegreeDistance (d := d)
                (fun b => f (matchingCompletion M b))) := by
          by_cases hnSmall : n ≤ (d + 1) ^ Csize
          · have hsmall := section7_smallDimension_cubeDistance_avg_ge
              hn hd hnSmall f
            calc
              min smallFactor largeFactor * delta ≤
                  smallFactor * delta :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) hdelta0
              _ ≤ Probability.avg (fun M : PerfectMatching n =>
                  cubeDegreeDistance (d := d)
                    (fun b => f (matchingCompletion M b))) := by
                simpa [smallFactor, delta] using hsmall
          · have hnLarge : (d + 1) ^ Csize ≤ n := by omega
            have hlarge := hexpectLarge n d G hd hnLarge f
            rw [mixedFunctionDistance_eq_sliceDegreeDistance_zero f] at hlarge
            calc
              min smallFactor largeFactor * delta ≤
                  largeFactor * delta :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) hdelta0
              _ ≤ Probability.avg (fun M : PerfectMatching n =>
                  cubeDegreeDistance (d := d)
                    (fun b => f (matchingCompletion M b))) := by
                simpa [largeFactor, delta] using hlarge
        have hlift := hsound f
        rw [show c d = cGrid * min smallFactor largeFactor by
          simp [c, hd0, smallFactor, largeFactor]]
        calc
          (cGrid * min smallFactor largeFactor) *
              claim81SliceDegreeDistance (d := d) f =
              cGrid * (min smallFactor largeFactor * delta) := by
            simp only [delta]
            ring
          _ ≤ cGrid * Probability.avg (fun M : PerfectMatching n =>
              cubeDegreeDistance (d := d)
                (fun b => f (matchingCompletion M b))) :=
            mul_le_mul_of_nonneg_left hexpect (le_of_lt hcGrid)
          _ ≤ (matchingLift T).rejectionProbability f := hlift

end

end Slice.LowDegreeTest
