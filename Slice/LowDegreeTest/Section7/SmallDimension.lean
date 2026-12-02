import Slice.LowDegreeTest.Section7.TesterComposition
import Slice.LowDegreeTest.Section4.Proposition41
import PCP.LDT.Sampling

/-!
# Low-degree testing on small balanced slices (TR26-152, Section 7)

For Amireddy–Behera–Srinivasan–Sudan–Willumsgaard, *Low-Degree Testing Over Boolean Slices*
(ECCC TR26-152): when the half-size `n` of the balanced slice is at most a fixed `K`, the average
over perfect matchings `M` of the cube degree-`d` distance of `f ∘ matchingCompletion M` is at
least `(1/2)^(d+3) / (2K)! · δ_d(f)` (`section7_smallDimension_cubeDistance_avg_ge`). This is the
small-dimension case of the proof of the balanced-slice theorem. The proof takes the single good
matching given by Proposition 4.2 and uses that each matching has probability at least
`1 / (2K)!`.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- The factor `(1/2)^(d+3) / (2K)!` in the small-dimension bound. -/
noncomputable def section7SmallDimensionExpectedFactor (K d : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (d + 3) / (Nat.factorial (2 * K) : ℝ)

lemma section7SmallDimensionExpectedFactor_pos (K d : ℕ) :
    0 < section7SmallDimensionExpectedFactor K d := by
  unfold section7SmallDimensionExpectedFactor
  positivity

/-- A function on the balanced slice of half-size `n` has degree at most `n`.
Consequently its distance to degree `d` is zero whenever `n ≤ d`. -/
lemma claim81SliceDegreeDistance_eq_zero_of_halfSize_le_degree
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (hnd : n ≤ d) (f : Slice (2 * n) n → G) :
    claim81SliceDegreeDistance (d := d) f = 0 := by
  classical
  let p : GroupPolynomial (Fin (2 * n)) G :=
    ars02BallotPolynomial (n := 2 * n) (k := n) (by omega) f
  have hp : p.HasDegreeAtMost d := by
    intro t ht
    have hsupport := ars02BallotPolynomial_support
      (n := 2 * n) (k := n) (by omega) f t ht
    have hcard := hsupport.1
    omega
  have heval (S : Slice (2 * n) n) :
      GroupPolynomial.eval p sliceCoordinate S = f S := by
    simpa [p] using eval_ars02BallotPolynomial
      (n := 2 * n) (k := n) (by omega) f S
  have hcount : claim81SliceMismatchCount f p = 0 := by
    simp [claim81SliceMismatchCount, heval]
  have hmem : 0 ∈ claim81SliceDistanceCounts d f := by
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_range.mpr (by omega)
    · exact ⟨p, hp, hcount⟩
  have hmin :
      (claim81SliceDistanceCounts d f).min'
          (claim81SliceDistanceCounts_nonempty f) = 0 := by
    exact Nat.eq_zero_of_le_zero
      (Finset.min'_le _ _ hmem)
  unfold claim81SliceDegreeDistance
  dsimp
  rw [hmin]
  simp

/-- Small-dimension case of Section 7 of TR26-152: if `1 ≤ n ≤ K` and `1 ≤ d`, then
`(1/2)^(d+3) / (2K)! · δ_d(f)` is at most the average over perfect matchings `M` of the cube
degree-`d` distance of `b ↦ f (matchingCompletion M b)`. The factor depends only on `K` and
`d`. -/
theorem section7_smallDimension_cubeDistance_avg_ge
    {K n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hnK : n ≤ K)
    (f : Slice (2 * n) n → G) :
    section7SmallDimensionExpectedFactor K d *
        claim81SliceDegreeDistance (d := d) f ≤
      Probability.avg (fun M : PerfectMatching n =>
        cubeDegreeDistance (d := d)
          (fun b => f (matchingCompletion M b))) := by
  by_cases hnd : n ≤ d
  · rw [claim81SliceDegreeDistance_eq_zero_of_halfSize_le_degree hnd f,
      mul_zero]
    unfold Probability.avg
    apply div_nonneg
    · apply Finset.sum_nonneg
      intro M _
      unfold cubeDegreeDistance
      positivity
    · positivity
  · have hdn : d + 1 ≤ n := by omega
    let F : BooleanCube 0 → Slice (2 * n) n → G := fun _ S => f S
    obtain ⟨M, hM⟩ := proposition42
      (n₁ := 0) (n₀ := n) (d := d) (by omega) hd hdn F
    have hMRealRaw :
        ((min (mixedFunctionDistance (d := d) F)
            ((1 / 2 : ℚ) ^ (d + 3)) : ℚ) : ℝ) ≤
          (matchingRestrictionDistance (d := d) M F : ℝ) := by
      exact_mod_cast hM
    have hMReal :
        min (mixedFunctionDistance (d := d) F : ℝ)
            ((1 / 2 : ℝ) ^ (d + 3)) ≤
          (matchingRestrictionDistance (d := d) M F : ℝ) := by
      simpa using hMRealRaw
    rw [show F = (fun (_ : BooleanCube 0) S => f S) by rfl,
      mixedFunctionDistance_eq_sliceDegreeDistance_zero f,
      matchingRestrictionDistance_eq_cubeDegreeDistance_zero M f] at hMReal
    let delta : ℝ := claim81SliceDegreeDistance (d := d) f
    let cutoff : ℝ := (1 / 2 : ℝ) ^ (d + 3)
    have hdelta0 : 0 ≤ delta := by
      dsimp [delta, claim81SliceDegreeDistance]
      positivity
    have hdelta1 : delta ≤ 1 := by
      dsimp [delta]
      rw [← mixedFunctionDistance_eq_sliceDegreeDistance_zero f]
      exact mixedFunctionDistance_le_one _
    have hcutoff0 : 0 ≤ cutoff := by
      dsimp [cutoff]
      positivity
    have hcutoff1 : cutoff ≤ 1 := by
      dsimp [cutoff]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    have hthreshold : cutoff * delta ≤
        cubeDegreeDistance (d := d)
          (fun b => f (matchingCompletion M b)) := by
      apply (le_min
        (mul_le_of_le_one_left hdelta0 hcutoff1)
        (mul_le_of_le_one_right hcutoff0 hdelta1)).trans
      simpa [delta, cutoff] using hMReal
    let Z : PerfectMatching n → ℝ := fun N =>
      cubeDegreeDistance (d := d)
        (fun b => f (matchingCompletion N b))
    let r : ℝ := cutoff * delta
    let E : PerfectMatching n → Prop := fun N => r ≤ Z N
    have hME : E M := by
      simpa [E, r, Z] using hthreshold
    have hprob :
        1 / (Fintype.card (PerfectMatching n) : ℝ) ≤ Probability.eventProb E :=
      PCP.BSVW03.one_div_card_le_eventProb_of_mem E hME
    have hZ0 : ∀ N : PerfectMatching n, 0 ≤ Z N := by
      intro N
      dsimp [Z]
      unfold cubeDegreeDistance
      positivity
    have havg : Probability.eventProb E * r ≤ Probability.avg Z :=
      PCP.eventProb_mul_le_avg_of_event_imp_le E Z hZ0
        (fun _ hE => hE)
    have hcardpos :
        (0 : ℝ) < Fintype.card (PerfectMatching n) := by
      exact_mod_cast Fintype.card_pos_iff.mpr
        (perfectMatching_nonempty n)
    have hcard :
        Fintype.card (PerfectMatching n) ≤ Nat.factorial (2 * K) := by
      calc
        Fintype.card (PerfectMatching n) ≤ Nat.factorial (2 * n) :=
          card_perfectMatching_le_factorial n
        _ ≤ Nat.factorial (2 * K) := Nat.factorial_le (by omega)
    have hinv :
        1 / (Nat.factorial (2 * K) : ℝ) ≤
          1 / (Fintype.card (PerfectMatching n) : ℝ) := by
      apply one_div_le_one_div_of_le hcardpos
      exact_mod_cast hcard
    have hr0 : 0 ≤ r := mul_nonneg hcutoff0 hdelta0
    change section7SmallDimensionExpectedFactor K d * delta ≤ Probability.avg Z
    calc
      section7SmallDimensionExpectedFactor K d * delta =
          (1 / (Nat.factorial (2 * K) : ℝ)) * r := by
        dsimp [section7SmallDimensionExpectedFactor, r, cutoff]
        ring
      _ ≤ (1 / (Fintype.card (PerfectMatching n) : ℝ)) * r :=
        mul_le_mul_of_nonneg_right hinv hr0
      _ ≤ Probability.eventProb E * r :=
        mul_le_mul_of_nonneg_right hprob hr0
      _ ≤ Probability.avg Z := havg

end

end Slice.LowDegreeTest
