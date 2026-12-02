import PCP.MRLowDegree.SpacePoint.Decoding.Boundary
import PCP.MRLowDegree.ManifoldLDT.DegenerateSpan
import PCP.Composition.Soundness

/-!
# Probability of a degenerate direction pair in the plane-point sampler

A plane-point sample of the low-degree test of Moshkovitz–Raz, *Sub-constant error low degree
test of almost-linear size*, has a degenerate direction pair (`manifoldDirectionPairBad`) when the
first direction is zero or the second lies in the `K`-line of the first.  This event depends only
on the two directions, so conditioning on the base point and applying
`eventProb_pair_first_zero_or_second_mem_span_first_le` bounds its probability by
`1/|K|^m + |K|/|K|^m`: the first term is `Pr[first direction = 0]`, the second
`Pr[second direction lies in the K-line of the first]`.  The file also derives the forms
`2/|K|^(m-1)` and, for `m ≥ 2`, the bound by `mrTheorem21DeltaLowerBound`.
-/

namespace PCP.MRLowDegree
section

open Probability PCP.MRLowDegree.ReedMuller PCP.ReedMuller Probability PCP.MRLowDegree.ReedMuller PCP.ReedMuller

noncomputable section

/--
The probability that the direction pair of a plane-point sample is degenerate (first direction
zero, or second direction in the `K`-line of the first) is at most `1/|K|^m + |K|/|K|^m`.
-/
theorem eventProb_manifoldDirectionPairBad_planeSample_le
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Fintype F] [Fintype K] [DecidableEq K] {m : ℕ} :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        manifoldDirectionPairBad (K := K) (F := F) (m := m) sample) ≤
      1 / (Fintype.card K : ℝ) ^ m +
        (Fintype.card K : ℝ) / (Fintype.card K : ℝ) ^ m := by
  apply eventProb_prod_le_of_right_fiber_bound
    (A := ManifoldAmbient F m)
    (B := ManifoldDirection K m × ManifoldDirection K m)
    (E := fun sample : PlowDimPlanePointSample K F m =>
      manifoldDirectionPairBad (K := K) (F := F) (m := m) sample)
  intro z
  simpa [manifoldDirectionPairBad] using
    eventProb_pair_first_zero_or_second_mem_span_first_le (K := K) m

/--
The probability of a degenerate direction pair is at most `2|K|/|K|^m`, since `1 + |K| ≤ 2|K|`.
-/
theorem eventProb_manifoldDirectionPairBad_planeSample_le_two_mul
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Fintype F] [Fintype K] [DecidableEq K] {m : ℕ} :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        manifoldDirectionPairBad (K := K) (F := F) (m := m) sample) ≤
      2 * (Fintype.card K : ℝ) / (Fintype.card K : ℝ) ^ m := by
  have hraw := eventProb_manifoldDirectionPairBad_planeSample_le (K := K) (F := F) (m := m)
  have hden_pos : 0 < (Fintype.card K : ℝ) ^ m := by positivity
  have hcard : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos
  have hnum : (1 : ℝ) + (Fintype.card K : ℝ) ≤ 2 * (Fintype.card K : ℝ) := by
    nlinarith [hcard]
  refine hraw.trans ?_
  calc
    1 / (Fintype.card K : ℝ) ^ m + (Fintype.card K : ℝ) / (Fintype.card K : ℝ) ^ m
        = ((1 : ℝ) + (Fintype.card K : ℝ)) / (Fintype.card K : ℝ) ^ m := by ring
    _ ≤ (2 * (Fintype.card K : ℝ)) / (Fintype.card K : ℝ) ^ m :=
          div_le_div_of_nonneg_right hnum hden_pos.le
    _ = 2 * (Fintype.card K : ℝ) / (Fintype.card K : ℝ) ^ m := by ring

/--
For `m > 0`, the probability of a degenerate direction pair is at most `2/|K|^(m-1)`.
-/
theorem eventProb_manifoldDirectionPairBad_le_two_div_pred
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Fintype F] [Fintype K] [DecidableEq K] {m : ℕ} (hm : 0 < m) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        manifoldDirectionPairBad (K := K) (F := F) (m := m) sample) ≤
      2 / (Fintype.card K : ℝ) ^ (m - 1) := by
  have h := eventProb_manifoldDirectionPairBad_planeSample_le_two_mul
    (K := K) (F := F) (m := m)
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  have hcard_ne : (Fintype.card K : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card K ≠ 0)
  refine h.trans (le_of_eq ?_)
  rw [Nat.succ_sub_one, pow_succ]
  field_simp [hcard_ne]

/--
For `m ≥ 2`, the probability of a degenerate direction pair is at most
`mrTheorem21DeltaLowerBound K F m d0`.
-/
theorem eventProb_manifoldDirectionPairBad_le_mrTheorem21DeltaLowerBound
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Fintype F] [Fintype K] {m d0 : ℕ} (hm : 2 ≤ m) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        manifoldDirectionPairBad (K := K) (F := F) (m := m) sample) ≤
      mrTheorem21DeltaLowerBound K F m d0 := by
  classical
  have hm_pos : 0 < m := lt_of_lt_of_le (by norm_num : 0 < 2) hm
  exact
    (eventProb_manifoldDirectionPairBad_le_two_div_pred
      (K := K) (F := F) (m := m) hm_pos).trans
      ((two_div_card_pow_pred_le_eight_sqrt_inv_card
        (K := K) (m := m) hm).trans
        (eight_sqrt_inv_card_base_le_mrTheorem21DeltaLowerBound
          (K := K) (F := F) (m := m) (d := d0) hm_pos))

/--
For `m ≥ 2`, the probability of a degenerate direction pair is at most the plane-point soundness
error `mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0`.
-/
theorem eventProb_manifoldDirectionPairBad_le_planePointSoundnessScale
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    [Fintype F] [Fintype K] {m d0 : ℕ} (hm : 2 ≤ m) :
    eventProb (fun sample : PlowDimPlanePointSample K F m =>
        manifoldDirectionPairBad (K := K) (F := F) (m := m) sample) ≤
      mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 := by
  have hbad :=
    eventProb_manifoldDirectionPairBad_le_mrTheorem21DeltaLowerBound
      (K := K) (F := F) (m := m) (d0 := d0) hm
  have hdelta_nonneg : 0 ≤ mrTheorem21DeltaLowerBound K F m d0 := by
    unfold mrTheorem21DeltaLowerBound
    have hm_nonneg : 0 ≤ (m : ℝ) := by positivity
    have hKroot_nonneg :
        0 ≤ mrEighthRoot (1 / (Fintype.card K : ℝ)) :=
      mrEighthRoot_nonneg
    have hFroot_nonneg :
        0 ≤ mrFourthRoot ((m : ℝ) * ((d0 : ℝ) / (Fintype.card F : ℝ))) :=
      mrFourthRoot_nonneg
    nlinarith
  have hscale :
      mrTheorem21DeltaLowerBound K F m d0 ≤
        mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBound K F m d0 := by
    norm_num [mrPlanePointSoundnessConstant]
    nlinarith
  exact hbad.trans hscale

end

end
end PCP.MRLowDegree
