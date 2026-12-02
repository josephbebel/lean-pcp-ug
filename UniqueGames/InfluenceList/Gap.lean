import UniqueGames.InfluenceList.Benchmark

/-!
# YES/NO gap for the composed long-code test

This file records the finite parameter arithmetic around the local theorem: on YES instances
the noisy dictator proof loses `(1 - ρ) * (1 - 1/q)` in completeness, while on NO instances the
value is bounded by the Borell benchmark plus outer list soundness.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- Noisy q-ary dictator completeness value. -/
def longCodeDictatorCompleteness (q : ℕ) [NeZero q] (ρ : ℝ) : ℝ :=
  ρ + (1 - ρ) / q

/-- Noisy q-ary dictator completeness loss. -/
def longCodeDictatorCompletenessLoss (q : ℕ) [NeZero q] (ρ : ℝ) : ℝ :=
  (1 - ρ) * (1 - 1 / q)

/-- The dictator completeness loss is exactly `1 - c_{rho,q}`. -/
theorem longCodeDictatorCompletenessLoss_eq_one_sub
    (q : ℕ) [NeZero q] (ρ : ℝ) :
    longCodeDictatorCompletenessLoss q ρ =
      1 - longCodeDictatorCompleteness q ρ := by
  have hq : (q : ℝ) ≠ 0 := by
    exact_mod_cast (NeZero.ne q)
  unfold longCodeDictatorCompletenessLoss longCodeDictatorCompleteness
  field_simp [hq]
  ring

/-- Dictator completeness plus its loss sums to one. -/
theorem longCodeDictatorCompleteness_add_loss_eq_one
    (q : ℕ) [NeZero q] (ρ : ℝ) :
    longCodeDictatorCompleteness q ρ +
        longCodeDictatorCompletenessLoss q ρ =
      1 := by
  rw [longCodeDictatorCompletenessLoss_eq_one_sub]
  ring

/-- Dictator completeness is nonnegative for `rho ∈ [0,1]`. -/
theorem longCodeDictatorCompleteness_nonneg
    (q : ℕ) [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    0 ≤ longCodeDictatorCompleteness q ρ := by
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hq_ge_one : (1 : ℝ) ≤ q := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.pos_of_neZero q))
  have hinv_nonneg : 0 ≤ (1 : ℝ) / q := by positivity
  have hinv_le_one : (1 : ℝ) / q ≤ 1 := by
    field_simp [ne_of_gt hq_pos]
    exact hq_ge_one
  have htail_nonneg : 0 ≤ 1 - (1 : ℝ) / q := sub_nonneg.mpr hinv_le_one
  have hnorm :
      longCodeDictatorCompleteness q ρ =
        (1 : ℝ) / q + ρ * (1 - (1 : ℝ) / q) := by
    unfold longCodeDictatorCompleteness
    field_simp [hq_ne]
    ring
  rw [hnorm]
  exact add_nonneg hinv_nonneg (mul_nonneg hρ.1 htail_nonneg)

/-- Dictator completeness is at most one for `rho ∈ [0,1]`. -/
theorem longCodeDictatorCompleteness_le_one
    (q : ℕ) [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    longCodeDictatorCompleteness q ρ ≤ 1 := by
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hinv_le_one : (1 : ℝ) / q ≤ 1 := by
    have hq_ge_one : (1 : ℝ) ≤ q := by
      exact_mod_cast (Nat.succ_le_of_lt (Nat.pos_of_neZero q))
    field_simp [ne_of_gt hq_pos]
    exact hq_ge_one
  have htail_nonneg : 0 ≤ 1 - (1 : ℝ) / q := sub_nonneg.mpr hinv_le_one
  have hloss_nonneg :
      0 ≤ longCodeDictatorCompletenessLoss q ρ := by
    unfold longCodeDictatorCompletenessLoss
    exact mul_nonneg (sub_nonneg.mpr hρ.2) htail_nonneg
  have hsum := longCodeDictatorCompleteness_add_loss_eq_one q ρ
  nlinarith

namespace PermutationOuter

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/--
Completeness from an outer labeling with value at least `outerValue`.
-/
theorem dictator_foldedInnerValue_ge_mul_of_value_ge
    {q : ℕ} [NeZero q] {ρ outerValue : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (lab : G.V → Fin R)
    (houter : outerValue ≤ G.value lab) :
    longCodeDictatorCompleteness q ρ * outerValue
      ≤
    G.foldedInnerValue (q := q) ρ (G.dictatorProofFamily (q := q) lab) := by
  have hmul :
      longCodeDictatorCompleteness q ρ * outerValue
        ≤
      longCodeDictatorCompleteness q ρ * G.value lab :=
    mul_le_mul_of_nonneg_left houter
      (longCodeDictatorCompleteness_nonneg q hρ)
  have hdict := G.dictator_foldedInnerValue_ge (q := q) hρ lab
  exact le_trans hmul (by
    simpa [longCodeDictatorCompleteness] using hdict)

/--
Completeness in additive-loss form: `YES ≥ 1 - epsOut - (1 - ρ)(1 - 1/q)`.
-/
theorem dictator_foldedInnerValue_ge_one_sub_losses
    {q : ℕ} [NeZero q] {ρ epsOut : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (heps : 0 ≤ epsOut)
    (lab : G.V → Fin R)
    (houter : 1 - epsOut ≤ G.value lab) :
    1 - epsOut - longCodeDictatorCompletenessLoss q ρ
      ≤
    G.foldedInnerValue (q := q) ρ (G.dictatorProofFamily (q := q) lab) := by
  let c := longCodeDictatorCompleteness q ρ
  have hc_le_one : c ≤ 1 := by
    exact longCodeDictatorCompleteness_le_one q hρ
  have htarget :
      1 - epsOut - longCodeDictatorCompletenessLoss q ρ
        ≤ c * (1 - epsOut) := by
    have hloss :
        longCodeDictatorCompletenessLoss q ρ = 1 - c := by
      simpa [c] using longCodeDictatorCompletenessLoss_eq_one_sub q ρ
    have hprod : 0 ≤ epsOut * (1 - c) :=
      mul_nonneg heps (sub_nonneg.mpr hc_le_one)
    rw [hloss]
    nlinarith
  have hdict :=
    G.dictator_foldedInnerValue_ge_mul_of_value_ge
      (q := q) hρ lab houter
  exact le_trans htarget hdict

/--
YES/NO bounds for the composed test, assuming the two-function analytic input and outer list
soundness: the dictator family has inner value at least `1 - epsOut - (1 - ρ)(1 - 1/q)`, and every
folded proof family has inner value at most `τ + (1 - τ) ν` with `τ = q * Γ_ρ(1/q) + epsLocal`.
-/
theorem gapBounds_of_twoFunction_borellBenchmark_listSound
    {q : ℕ} [NeZero q]
    {ρ epsLocal θ ν epsOut : ℝ} {Ldeg N : ℕ}
    (hanalytic :
      TwoFunctionNoCommonInfluenceInvarianceQary q ρ
        (longCodeBorellFiberBenchmark q ρ epsLocal) Ldeg θ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hListSound : G.ListSound N ν)
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hθ : 0 < θ)
    (hN : ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ))
    (hBench_le_one : longCodeBorellPartitionBenchmark q ρ epsLocal ≤ 1) :
    (∃ F : G.FoldedProofFamily q,
        1 - epsOut - longCodeDictatorCompletenessLoss q ρ
          ≤ G.foldedInnerValue (q := q) ρ F) ∧
      (∀ F : G.FoldedProofFamily q,
        G.foldedInnerValue (q := q) ρ F ≤
          longCodeBorellPartitionBenchmark q ρ epsLocal +
            (1 - longCodeBorellPartitionBenchmark q ρ epsLocal) * ν) := by
  rcases hOuterComplete with ⟨lab, houter⟩
  constructor
  · refine ⟨G.dictatorProofFamily (q := q) lab, ?_⟩
    exact G.dictator_foldedInnerValue_ge_one_sub_losses
      (q := q) hρ hepsOut lab houter
  · intro F
    exact G.foldedInnerValue_le_of_twoFunction_borellBenchmark_listSound
      hanalytic hρ hListSound F hθ hN hBench_le_one

end PermutationOuter

end

end
end UniqueGames
