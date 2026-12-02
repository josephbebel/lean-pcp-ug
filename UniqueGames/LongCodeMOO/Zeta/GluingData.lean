import UniqueGames.LongCodeMOO.Zeta.Derivatives

/-!
# Endpoint matching for the one-sided `ζ` patch

At `x = -lam` the rescaled polynomial `lam² · mooSmoothPatchPoly (x / lam)` agrees with `x²` to
third order, and at `x = lam` it agrees with `0` to third order. These equalities are used in the
proof that `mooOneSidedZetaPatch` is `C^3` (`UniqueGames.LongCodeMOO.Zeta.Gluing`).
-/

namespace UniqueGames
section

noncomputable section

lemma iteratedDeriv_one_sq (x : ℝ) : iteratedDeriv 1 (fun y : ℝ => y ^ 2) x = 2 * x := by
  norm_num [iteratedDeriv_succ]

lemma iteratedDeriv_two_sq (x : ℝ) : iteratedDeriv 2 (fun y : ℝ => y ^ 2) x = 2 := by
  norm_num [iteratedDeriv_succ]

lemma iteratedDeriv_three_sq (x : ℝ) : iteratedDeriv 3 (fun y : ℝ => y ^ 2) x = 0 := by
  norm_num [iteratedDeriv_succ]

lemma iteratedDeriv_one_zero (x : ℝ) :
    iteratedDeriv 1 (fun _ : ℝ => (0 : ℝ)) x = 0 := by
  simp

lemma iteratedDeriv_two_zero (x : ℝ) :
    iteratedDeriv 2 (fun _ : ℝ => (0 : ℝ)) x = 0 := by
  simp

lemma iteratedDeriv_three_zero (x : ℝ) :
    iteratedDeriv 3 (fun _ : ℝ => (0 : ℝ)) x = 0 := by
  simp

lemma mooScaledPatch_matches_left_value_neg_lambda
    {lam : ℝ} (hlam : 0 < lam) :
    (lam ^ 2 * mooSmoothPatchPoly ((-lam) / lam)) = ((-lam) ^ 2) := by
  rw [mooScaledPatch_value_neg_lambda hlam]
  ring

lemma mooScaledPatch_matches_left_iteratedDeriv1_neg_lambda
    {lam : ℝ} (hlam : 0 < lam) :
    iteratedDeriv 1 (fun y : ℝ => lam ^ 2 * mooSmoothPatchPoly (y / lam)) (-lam) =
      iteratedDeriv 1 (fun y : ℝ => y ^ 2) (-lam) := by
  rw [iteratedDeriv_one_mooScaledPatch hlam, iteratedDeriv_one_sq]
  have h := mooScaledPatch_deriv1_neg_lambda hlam
  ring_nf at h ⊢
  exact h

lemma mooScaledPatch_matches_left_iteratedDeriv2_neg_lambda
    {lam : ℝ} (hlam : 0 < lam) :
    iteratedDeriv 2 (fun y : ℝ => lam ^ 2 * mooSmoothPatchPoly (y / lam)) (-lam) =
      iteratedDeriv 2 (fun y : ℝ => y ^ 2) (-lam) := by
  rw [iteratedDeriv_two_mooScaledPatch hlam, iteratedDeriv_two_sq]
  exact mooScaledPatch_deriv2_neg_lambda hlam

lemma mooScaledPatch_matches_left_iteratedDeriv3_neg_lambda
    {lam : ℝ} (hlam : 0 < lam) :
    iteratedDeriv 3 (fun y : ℝ => lam ^ 2 * mooSmoothPatchPoly (y / lam)) (-lam) =
      iteratedDeriv 3 (fun y : ℝ => y ^ 2) (-lam) := by
  rw [iteratedDeriv_three_mooScaledPatch hlam, iteratedDeriv_three_sq]
  exact mooScaledPatch_deriv3_neg_lambda hlam

lemma mooScaledPatch_matches_right_value_pos_lambda
    {lam : ℝ} (hlam : 0 < lam) :
    (lam ^ 2 * mooSmoothPatchPoly (lam / lam)) = (0 : ℝ) := by
  exact mooScaledPatch_value_pos_lambda hlam

lemma mooScaledPatch_matches_right_iteratedDeriv1_pos_lambda
    {lam : ℝ} (hlam : 0 < lam) :
    iteratedDeriv 1 (fun y : ℝ => lam ^ 2 * mooSmoothPatchPoly (y / lam)) lam =
      iteratedDeriv 1 (fun _ : ℝ => (0 : ℝ)) lam := by
  rw [iteratedDeriv_one_mooScaledPatch hlam, iteratedDeriv_one_zero]
  exact mooScaledPatch_deriv1_pos_lambda hlam

lemma mooScaledPatch_matches_right_iteratedDeriv2_pos_lambda
    {lam : ℝ} (hlam : 0 < lam) :
    iteratedDeriv 2 (fun y : ℝ => lam ^ 2 * mooSmoothPatchPoly (y / lam)) lam =
      iteratedDeriv 2 (fun _ : ℝ => (0 : ℝ)) lam := by
  rw [iteratedDeriv_two_mooScaledPatch hlam, iteratedDeriv_two_zero]
  exact mooScaledPatch_deriv2_pos_lambda hlam

lemma mooScaledPatch_matches_right_iteratedDeriv3_pos_lambda
    {lam : ℝ} (hlam : 0 < lam) :
    iteratedDeriv 3 (fun y : ℝ => lam ^ 2 * mooSmoothPatchPoly (y / lam)) lam =
      iteratedDeriv 3 (fun _ : ℝ => (0 : ℝ)) lam := by
  rw [iteratedDeriv_three_mooScaledPatch hlam, iteratedDeriv_three_zero]
  exact mooScaledPatch_deriv3_pos_lambda hlam

end

end
end UniqueGames
