import PCP.DHK.HadLintest.RandomFiller

/-!
# Finite field-power budgets for the Had-lintest list bound

Arithmetic for the list-decoding bound of the subspace-vs-point linearity test (DHK Lemma
6.11, following Moshkovitz–Raz), with a parameter `δ` of order `|F|^{-1/8}` with a
sufficiently large constant. The random-filler bound has three separate field-loss
hypotheses; the single power budget

`1 / |F| ≤ δ^8 / 16`

implies all three when `0 < δ ≤ 1`.
-/

namespace PCP.DHK

noncomputable section

namespace HadLintest

variable {F : Type*} {m : ℕ} [Field F] [Fintype F] [DecidableEq F]
variable [Nonempty (HadAmbient F m)]
variable [Fintype (HadAmbient F m →ₗ[F] F)]
variable [DecidableEq (HadAmbient F m →ₗ[F] F)]

omit [Field F] [DecidableEq F] [Nonempty (HadAmbient F m)]
  [Fintype (HadAmbient F m →ₗ[F] F)]
  [DecidableEq (HadAmbient F m →ₗ[F] F)] in
/--
For `0 < δ ≤ 1`, the `δ^8 / 16` field budget is stronger than the Plotkin
budget `δ^6 / 4` required by the heavy-linear-list bound.
-/
theorem inv_card_le_delta_six_div_four_of_inv_card_le_delta_eight_div_sixteen
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hbudget : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16) :
    1 / (Fintype.card F : ℝ) ≤ δ ^ (6 : ℕ) / 4 := by
  have hδ_nonneg : 0 ≤ δ := hδ_pos.le
  have hpow_le : δ ^ (8 : ℕ) ≤ δ ^ (6 : ℕ) := by
    have hδ2_le_one : δ ^ (2 : ℕ) ≤ 1 := by
      nlinarith
    calc
      δ ^ (8 : ℕ) = δ ^ (6 : ℕ) * δ ^ (2 : ℕ) := by ring
      _ ≤ δ ^ (6 : ℕ) * 1 := by
          exact mul_le_mul_of_nonneg_left hδ2_le_one (by positivity)
      _ = δ ^ (6 : ℕ) := by ring
  have hdiv_le : δ ^ (8 : ℕ) / 16 ≤ δ ^ (6 : ℕ) / 4 := by
    nlinarith [hpow_le, pow_nonneg hδ_nonneg 6]
  exact hbudget.trans hdiv_le

omit [Field F] [DecidableEq F] [Nonempty (HadAmbient F m)]
  [Fintype (HadAmbient F m →ₗ[F] F)]
  [DecidableEq (HadAmbient F m →ₗ[F] F)] in
/--
For `0 < δ ≤ 1`, the `δ^8 / 16` field budget is stronger than the
raw line-test degeneracy budget `δ^3`.
-/
theorem inv_card_le_delta_cube_of_inv_card_le_delta_eight_div_sixteen
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hbudget : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16) :
    1 / (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ) := by
  have hδ_nonneg : 0 ≤ δ := hδ_pos.le
  have hδ5_le_one : δ ^ (5 : ℕ) ≤ 1 := by
    exact pow_le_one₀ (n := 5) hδ_nonneg hδ_le_one
  have hpow_le : δ ^ (8 : ℕ) ≤ δ ^ (3 : ℕ) := by
    calc
      δ ^ (8 : ℕ) = δ ^ (3 : ℕ) * δ ^ (5 : ℕ) := by ring
      _ ≤ δ ^ (3 : ℕ) * 1 := by
          exact mul_le_mul_of_nonneg_left hδ5_le_one (by positivity)
      _ = δ ^ (3 : ℕ) := by ring
  have hdiv_le : δ ^ (8 : ℕ) / 16 ≤ δ ^ (3 : ℕ) := by
    nlinarith [hpow_le, pow_nonneg hδ_nonneg 3]
  exact hbudget.trans hdiv_le

omit [Field F] [DecidableEq F] in
/--
For `0 < δ ≤ 1`, the `δ^8 / 16` field budget also absorbs a single
`1 / |F|` conditioning-loss term into `δ`.
-/
theorem inv_card_le_delta_of_inv_card_le_delta_eight_div_sixteen
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hbudget : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16) :
    1 / (Fintype.card F : ℝ) ≤ δ := by
  have hcard_delta :
      1 / (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ) :=
    inv_card_le_delta_cube_of_inv_card_le_delta_eight_div_sixteen
      (F := F) hδ_pos hδ_le_one hbudget
  have hδ_cube_le : δ ^ (3 : ℕ) ≤ δ := by
    have hδ_sq_le_one : δ ^ (2 : ℕ) ≤ 1 := by nlinarith
    calc
      δ ^ (3 : ℕ) = δ * δ ^ (2 : ℕ) := by ring
      _ ≤ δ * 1 := by
          exact mul_le_mul_of_nonneg_left hδ_sq_le_one hδ_pos.le
      _ = δ := by ring
  exact hcard_delta.trans hδ_cube_le

omit [DecidableEq F] in
/--
For `0 < δ ≤ 1`, the `δ^8 / 16` budget implies the random-filler
square-root field loss `|F|^{-1/2} ≤ δ^3`.
-/
theorem inv_sqrt_card_le_delta_cube_of_inv_card_le_delta_eight_div_sixteen
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hbudget : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16) :
    1 / Real.sqrt (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ) := by
  have hcard_pos : (0 : ℝ) < Fintype.card F := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card F : ℝ) := by
    exact Real.sqrt_pos.2 hcard_pos
  have hleft_nonneg : 0 ≤ 1 / Real.sqrt (Fintype.card F : ℝ) := by
    positivity
  have hright_nonneg : 0 ≤ δ ^ (3 : ℕ) := by
    positivity
  have hsquare_left :
      (1 / Real.sqrt (Fintype.card F : ℝ)) ^ (2 : ℕ) =
        1 / (Fintype.card F : ℝ) := by
    have hsqrt_sq :
        Real.sqrt (Fintype.card F : ℝ) ^ (2 : ℕ) =
          (Fintype.card F : ℝ) :=
      Real.sq_sqrt hcard_pos.le
    calc
      (1 / Real.sqrt (Fintype.card F : ℝ)) ^ (2 : ℕ)
          = 1 / (Real.sqrt (Fintype.card F : ℝ) ^ (2 : ℕ)) := by ring
      _ = 1 / (Fintype.card F : ℝ) := by rw [hsqrt_sq]
  have hδ8_le_δ6 : δ ^ (8 : ℕ) ≤ δ ^ (6 : ℕ) := by
    have hδ2_le_one : δ ^ (2 : ℕ) ≤ 1 := by
      nlinarith
    calc
      δ ^ (8 : ℕ) = δ ^ (6 : ℕ) * δ ^ (2 : ℕ) := by ring
      _ ≤ δ ^ (6 : ℕ) * 1 := by
          exact mul_le_mul_of_nonneg_left hδ2_le_one (by positivity)
      _ = δ ^ (6 : ℕ) := by ring
  have hsquare_le :
      (1 / Real.sqrt (Fintype.card F : ℝ)) ^ (2 : ℕ) ≤
        (δ ^ (3 : ℕ)) ^ (2 : ℕ) := by
    rw [hsquare_left]
    have hbudget_to_δ6 : δ ^ (8 : ℕ) / 16 ≤ δ ^ (6 : ℕ) := by
      nlinarith [hδ8_le_δ6, pow_nonneg hδ_pos.le 6]
    have hmain : 1 / (Fintype.card F : ℝ) ≤ δ ^ (6 : ℕ) :=
      hbudget.trans hbudget_to_δ6
    have hpow : (δ ^ (3 : ℕ)) ^ (2 : ℕ) = δ ^ (6 : ℕ) := by ring
    rwa [hpow]
  exact (sq_le_sq₀ hleft_nonneg hright_nonneg).1 hsquare_le

omit [DecidableEq F] in
/--
Under `0 < δ ≤ 1`, the budget `1 / |F| ≤ δ^8 / 16` produces all field-loss hypotheses required by
`exists_linearList_linTestOutside_prob_le_two_delta_of_BLRBounds_randomFiller_fieldLosses`.
-/
theorem fieldLosses_of_inv_card_le_delta_eight_div_sixteen
    {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hbudget : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16) :
    1 / (Fintype.card F : ℝ) ≤ δ ^ (6 : ℕ) / 4 ∧
      1 / (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ) ∧
        1 / Real.sqrt (Fintype.card F : ℝ) ≤ δ ^ (3 : ℕ) := by
  exact ⟨
    inv_card_le_delta_six_div_four_of_inv_card_le_delta_eight_div_sixteen
      (F := F) hδ_pos hδ_le_one hbudget,
    inv_card_le_delta_cube_of_inv_card_le_delta_eight_div_sixteen
      (F := F) hδ_pos hδ_le_one hbudget,
    inv_sqrt_card_le_delta_cube_of_inv_card_le_delta_eight_div_sixteen
      (F := F) hδ_pos hδ_le_one hbudget⟩

/--
The Had-lintest list bound under a single finite power budget: for `0 < δ ≤ 1` with
`1 / |F| ≤ δ^8 / 16`, there is a list of at most `⌈2 / δ³⌉` linear functions such that every
LinTest oracle passes the test outside the list with probability at most `2δ`.

The field-degeneracy, Plotkin and random-filler square-root losses all follow from the
budget. A choice of order `|F|^{-1/8}` must include a sufficiently large constant to satisfy
it; the exact choice `δ = |F|^{-1/8}` does not. The theorem also assumes the BLR bounds and
the random-filler size hypothesis `m |F| log |F| ≤ |F^m|`.
-/
theorem exists_linearList_linTestOutside_prob_le_two_delta_of_BLRBounds_randomFiller_fieldPowerBudget
    (B : BLRLinearityBounds F m)
    (f : HadAmbient F m → F)
    {δ : ℝ}
    (hm : 0 < m)
    (hδ_pos : 0 < δ)
    (hδ_le_one : δ ≤ 1)
    (hfield_power : 1 / (Fintype.card F : ℝ) ≤ δ ^ (8 : ℕ) / 16)
    (hN :
      (m : ℝ) * (Fintype.card F : ℝ) *
          Real.log (Fintype.card F : ℝ) ≤
        (Fintype.card (HadAmbient F m) : ℝ)) :
    ∃ candidates : List (HadAmbient F m →ₗ[F] F),
      candidates.length ≤ Nat.ceil (2 / δ ^ (3 : ℕ)) ∧
        ∀ A : LinTestOracle F m,
          linTestOutsideListAcceptProbFromList f A candidates ≤ 2 * δ := by
  rcases fieldLosses_of_inv_card_le_delta_eight_div_sixteen
      (F := F) hδ_pos hδ_le_one hfield_power with
    ⟨hfield_delta, hcard_delta, hsqrt_delta⟩
  exact
    exists_linearList_linTestOutside_prob_le_two_delta_of_BLRBounds_randomFiller_fieldLosses
      (F := F) (m := m) B f hm hδ_pos hfield_delta hcard_delta hsqrt_delta hN

end HadLintest

end

end PCP.DHK
