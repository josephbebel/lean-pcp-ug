import Grassmann.BilinearForms.PhaseType.Odd

/-!
# Even-phase conclusion of the phase-type lemma

This file proves Step 5 of the phase-type lemma (`phaseTypeLemma`), the case of even common phase.
After orbitwise rounding to the even lattice, the rounded values lie in `{-4, -2, 0, 2, 4}`. The
mass at the outer values `±4` and the product of the masses at the middle values `±2` are both
controlled by the probability that the rounded sum leaves the trit alphabet `{-2, 0, 2}`, using
the antisymmetric pairs `y, σ y`. This gives the trit-distance bounds `110η²` for both functions
and the bound `50η` on the smaller of their second moments
(`phaseType_even_phase_conclusions`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The indicator, as a real number, of `|r| = 4` (the outer even values `-4` and `4`). -/
noncomputable def phaseTypeOuterEvenIndicator (r : ℝ) : ℝ := by
  classical
  exact if |r| = 4 then 1 else 0

/-- The indicator, as a real number, of `|r| = 2` (the middle even values `-2` and `2`). -/
noncomputable def phaseTypeMiddleEvenIndicator (r : ℝ) : ℝ := by
  classical
  exact if |r| = 2 then 1 else 0

/-- If `a = ±4` and `b ∈ {-4, -2, 0, 2, 4}`, at least one of `a + b` and `a - b` lies outside the
trit alphabet. -/
theorem one_le_failureIndicator_add_failureIndicator_sub_of_outer_even
    {a b : ℝ} (ha : a = -4 ∨ a = 4)
    (hb : b = -4 ∨ b = -2 ∨ b = 0 ∨ b = 2 ∨ b = 4) :
    1 ≤ phaseTypeTritFailureIndicator (a + b) +
      phaseTypeTritFailureIndicator (a - b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [phaseTypeTritFailureIndicator, phaseTypeTritSet]

/-- If `a = ±2`, `b ∈ {-4, -2, 0, 2, 4}` and `|b| = 2`, at least one of `a + b` and `a - b` lies
outside the trit alphabet. -/
theorem middleEvenIndicator_le_failureIndicator_add_failureIndicator_sub
    {a b : ℝ} (ha : a = -2 ∨ a = 2)
    (hb : b = -4 ∨ b = -2 ∨ b = 0 ∨ b = 2 ∨ b = 4) :
    phaseTypeMiddleEvenIndicator b ≤
      phaseTypeTritFailureIndicator (a + b) +
        phaseTypeTritFailureIndicator (a - b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [phaseTypeMiddleEvenIndicator, phaseTypeTritFailureIndicator,
      phaseTypeTritSet]

/-- If `a = ±4` and `B` is antisymmetric under a permutation `σ`, with values in
`{-4, -2, 0, 2, 4}`, then `a + B y` lies outside the trit alphabet with probability at least
`1/2`. -/
theorem half_le_avg_failureIndicator_add_antisymmetric_even
    {beta : Type*} [Fintype beta] [Nonempty beta]
    (sigma : beta ≃ beta) (B : beta → ℝ) (a : ℝ)
    (ha : a = -4 ∨ a = 4) (hantisymmetric : ∀ y, B (sigma y) = -B y)
    (hBvalues : ∀ y, B y = -4 ∨ B y = -2 ∨ B y = 0 ∨ B y = 2 ∨ B y = 4) :
    1 / 2 ≤ Probability.avg (fun y ↦ phaseTypeTritFailureIndicator (a + B y)) := by
  let bad : beta → ℝ := fun y ↦ phaseTypeTritFailureIndicator (a + B y)
  have hpair : ∀ y, 1 ≤ bad y + bad (sigma y) := by
    intro y
    dsimp [bad]
    rw [hantisymmetric]
    change 1 ≤ phaseTypeTritFailureIndicator (a + B y) +
      phaseTypeTritFailureIndicator (a - B y)
    exact one_le_failureIndicator_add_failureIndicator_sub_of_outer_even
      ha (hBvalues y)
  have havgPair : 1 ≤ Probability.avg bad + Probability.avg bad := by
    calc
      1 = Probability.avg (fun _y : beta ↦ (1 : ℝ)) := by rw [Probability.avg_const]
      _ ≤ Probability.avg (fun y ↦ bad y + bad (sigma y)) := Probability.avg_le_avg hpair
      _ = Probability.avg bad + Probability.avg (fun y ↦ bad (sigma y)) := by rw [Probability.avg_add]
      _ = Probability.avg bad + Probability.avg bad := by rw [Probability.avg_equiv sigma bad]
  linarith

/-- If `a = ±2` and `B` is antisymmetric under a permutation `σ`, with values in
`{-4, -2, 0, 2, 4}`, then the probability that `a + B y` lies outside the trit alphabet is at
least half the probability that `|B y| = 2`. -/
theorem half_mul_avg_middleEvenIndicator_le_avg_failureIndicator
    {beta : Type*} [Fintype beta] [Nonempty beta]
    (sigma : beta ≃ beta) (B : beta → ℝ) (a : ℝ)
    (ha : a = -2 ∨ a = 2) (hantisymmetric : ∀ y, B (sigma y) = -B y)
    (hBvalues : ∀ y, B y = -4 ∨ B y = -2 ∨ B y = 0 ∨ B y = 2 ∨ B y = 4) :
    (1 / 2) * Probability.avg (fun y ↦ phaseTypeMiddleEvenIndicator (B y)) ≤
      Probability.avg (fun y ↦ phaseTypeTritFailureIndicator (a + B y)) := by
  let middle : beta → ℝ := fun y ↦ phaseTypeMiddleEvenIndicator (B y)
  let bad : beta → ℝ := fun y ↦ phaseTypeTritFailureIndicator (a + B y)
  have hpair : ∀ y, middle y ≤ bad y + bad (sigma y) := by
    intro y
    dsimp [middle, bad]
    rw [hantisymmetric]
    change phaseTypeMiddleEvenIndicator (B y) ≤
      phaseTypeTritFailureIndicator (a + B y) +
        phaseTypeTritFailureIndicator (a - B y)
    exact middleEvenIndicator_le_failureIndicator_add_failureIndicator_sub
      ha (hBvalues y)
  have havgPair : Probability.avg middle ≤ Probability.avg bad + Probability.avg bad := by
    calc
      Probability.avg middle ≤ Probability.avg (fun y ↦ bad y + bad (sigma y)) :=
        Probability.avg_le_avg hpair
      _ = Probability.avg bad + Probability.avg (fun y ↦ bad (sigma y)) := by rw [Probability.avg_add]
      _ = Probability.avg bad + Probability.avg bad := by rw [Probability.avg_equiv sigma bad]
  nlinarith

/-- The probability that the even rounding of `F` takes an outer value `±4` is at most twice the
probability that the sum of the two even roundings leaves the trit alphabet. -/
theorem avg_outerEvenIndicator_le_two_mul_avg_failureIndicator
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    [Nonempty alpha] [Nonempty beta]
    (tau : alpha ≃ alpha) (sigma : beta ≃ beta)
    (F : alpha → ℝ) (G : beta → ℝ)
    (hboundF : ∀ x, |F x| ≤ 4) (hboundG : ∀ y, |G y| ≤ 4)
    (hsigmaInvolutive : ∀ y, sigma (sigma y) = y)
    (hsigmaFree : ∀ y, sigma y ≠ y)
    (hantisymmetricG : ∀ y, G (sigma y) = -G y) :
    Probability.avg (fun x ↦ phaseTypeOuterEvenIndicator
      (orbitwiseParityRound tau F 0 x)) ≤
      2 * Probability.avg (fun pair : alpha × beta ↦ phaseTypeTritFailureIndicator
        (orbitwiseParityRound tau F 0 pair.1 +
          orbitwiseParityRound sigma G 0 pair.2)) := by
  let Abar : alpha → ℝ := orbitwiseParityRound tau F 0
  let Bbar : beta → ℝ := orbitwiseParityRound sigma G 0
  have hBanti : ∀ y, Bbar (sigma y) = -Bbar y := by
    intro y
    exact orbitwiseParityRound_antisymmetric sigma G 0
      hsigmaInvolutive hsigmaFree hantisymmetricG y
  have hBvalues : ∀ y, Bbar y = -4 ∨ Bbar y = -2 ∨ Bbar y = 0 ∨
      Bbar y = 2 ∨ Bbar y = 4 :=
    fun y ↦ orbitwiseParityRound_zero_value_cases sigma G hboundG y
  have hfiber : ∀ x, (1 / 2) * phaseTypeOuterEvenIndicator (Abar x) ≤
      Probability.avg (fun y ↦ phaseTypeTritFailureIndicator (Abar x + Bbar y)) := by
    intro x
    by_cases hx : |Abar x| = 4
    · have houter : Abar x = -4 ∨ Abar x = 4 := by
        rcases orbitwiseParityRound_zero_value_cases tau F hboundF x with
          h | h | h | h | h
        · left
          exact h
        · change Abar x = -2 at h
          rw [h] at hx
          norm_num at hx
        · change Abar x = 0 at h
          rw [h] at hx
          norm_num at hx
        · change Abar x = 2 at h
          rw [h] at hx
          norm_num at hx
        · right
          exact h
      simp [phaseTypeOuterEvenIndicator, hx]
      simpa only [one_div] using
        (half_le_avg_failureIndicator_add_antisymmetric_even
          sigma Bbar (Abar x) houter hBanti hBvalues)
    · simp [phaseTypeOuterEvenIndicator, hx]
      apply Probability.avg_nonneg
      intro y
      unfold phaseTypeTritFailureIndicator
      split_ifs <;> norm_num
  have havg := Probability.avg_le_avg hfiber
  rw [Probability.avg_mul_left] at havg
  rw [← Probability.avg_prod_eq_avg_avg] at havg
  nlinarith

/-- The product of the probabilities that the even roundings of `F` and `G` take a middle value
`±2` is at most twice the probability that their sum leaves the trit alphabet. -/
theorem avg_middleEvenIndicator_mul_avg_middleEvenIndicator_le_two_mul_failure
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    [Nonempty alpha] [Nonempty beta]
    (tau : alpha ≃ alpha) (sigma : beta ≃ beta)
    (F : alpha → ℝ) (G : beta → ℝ)
    (hboundF : ∀ x, |F x| ≤ 4) (hboundG : ∀ y, |G y| ≤ 4)
    (hsigmaInvolutive : ∀ y, sigma (sigma y) = y)
    (hsigmaFree : ∀ y, sigma y ≠ y)
    (hantisymmetricG : ∀ y, G (sigma y) = -G y) :
    Probability.avg (fun x ↦ phaseTypeMiddleEvenIndicator
        (orbitwiseParityRound tau F 0 x)) *
      Probability.avg (fun y ↦ phaseTypeMiddleEvenIndicator
        (orbitwiseParityRound sigma G 0 y)) ≤
      2 * Probability.avg (fun pair : alpha × beta ↦ phaseTypeTritFailureIndicator
        (orbitwiseParityRound tau F 0 pair.1 +
          orbitwiseParityRound sigma G 0 pair.2)) := by
  let Abar : alpha → ℝ := orbitwiseParityRound tau F 0
  let Bbar : beta → ℝ := orbitwiseParityRound sigma G 0
  let bB := Probability.avg (fun y ↦ phaseTypeMiddleEvenIndicator (Bbar y))
  have hBanti : ∀ y, Bbar (sigma y) = -Bbar y := by
    intro y
    exact orbitwiseParityRound_antisymmetric sigma G 0
      hsigmaInvolutive hsigmaFree hantisymmetricG y
  have hBvalues : ∀ y, Bbar y = -4 ∨ Bbar y = -2 ∨ Bbar y = 0 ∨
      Bbar y = 2 ∨ Bbar y = 4 :=
    fun y ↦ orbitwiseParityRound_zero_value_cases sigma G hboundG y
  have hbBNonneg : 0 ≤ bB := by
    apply Probability.avg_nonneg
    intro y
    unfold phaseTypeMiddleEvenIndicator
    split_ifs <;> norm_num
  have hfiber : ∀ x, (1 / 2) *
      (phaseTypeMiddleEvenIndicator (Abar x) * bB) ≤
      Probability.avg (fun y ↦ phaseTypeTritFailureIndicator (Abar x + Bbar y)) := by
    intro x
    by_cases hx : |Abar x| = 2
    · have hmiddle : Abar x = -2 ∨ Abar x = 2 := by
        rcases orbitwiseParityRound_zero_value_cases tau F hboundF x with
          h | h | h | h | h
        · change Abar x = -4 at h
          rw [h] at hx
          norm_num at hx
        · left
          exact h
        · change Abar x = 0 at h
          rw [h] at hx
          norm_num at hx
        · right
          exact h
        · change Abar x = 4 at h
          rw [h] at hx
          norm_num at hx
      simp [phaseTypeMiddleEvenIndicator, hx]
      simpa only [one_div, bB] using
        (half_mul_avg_middleEvenIndicator_le_avg_failureIndicator
          sigma Bbar (Abar x) hmiddle hBanti hBvalues)
    · simp [phaseTypeMiddleEvenIndicator, hx]
      apply Probability.avg_nonneg
      intro y
      unfold phaseTypeTritFailureIndicator
      split_ifs <;> norm_num
  have havg := Probability.avg_le_avg hfiber
  have hleft : Probability.avg (fun x ↦ (1 / 2) *
      (phaseTypeMiddleEvenIndicator (Abar x) * bB)) =
      (1 / 2) * (Probability.avg (fun x ↦ phaseTypeMiddleEvenIndicator (Abar x)) * bB) := by
    rw [Probability.avg_mul_left]
    congr 1
    rw [show (fun x ↦ phaseTypeMiddleEvenIndicator (Abar x) * bB) =
        fun x ↦ bB * phaseTypeMiddleEvenIndicator (Abar x) by
      funext x
      ring]
    rw [Probability.avg_mul_left]
    ring
  rw [hleft] at havg
  rw [← Probability.avg_prod_eq_avg_avg] at havg
  nlinarith

/-- The outer even mass of the first rounded summand is at most `25 / 2 * eta^2`. -/
theorem avg_outerEvenIndicator_le
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    [Nonempty alpha] [Nonempty beta]
    (tau : alpha ≃ alpha) (sigma : beta ≃ beta)
    (F : alpha → ℝ) (G : beta → ℝ) (eta : ℝ) (heta : 0 ≤ eta)
    (hboundF : ∀ x, |F x| ≤ 4) (hboundG : ∀ y, |G y| ≤ 4)
    (hsigmaInvolutive : ∀ y, sigma (sigma y) = y)
    (hsigmaFree : ∀ y, sigma y ≠ y)
    (hantisymmetricG : ∀ y, G (sigma y) = -G y)
    (hSum : Probability.avg (fun pair : alpha × beta ↦
      phaseTypeTritDistance (F pair.1 + G pair.2) ^ 2) ≤ eta ^ 2)
    (hF : Probability.avg (fun x ↦ parityLatticeDistance 0 (F x) ^ 2) ≤
      4 * eta ^ 2)
    (hG : Probability.avg (fun y ↦ parityLatticeDistance 0 (G y) ^ 2) ≤
      4 * eta ^ 2) :
    Probability.avg (fun x ↦ phaseTypeOuterEvenIndicator
      (orbitwiseParityRound tau F 0 x)) ≤ 25 / 2 * eta ^ 2 := by
  have htail := avg_outerEvenIndicator_le_two_mul_avg_failureIndicator
    tau sigma F G hboundF hboundG hsigmaInvolutive hsigmaFree hantisymmetricG
  have hbad := avg_roundedSumFailureIndicator_le
    tau sigma F G 0 eta heta hSum hF hG
  nlinarith

/-- The product of the middle even masses is at most `25 / 2 * eta^2`. -/
theorem avg_middleEvenIndicator_product_le
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    [Nonempty alpha] [Nonempty beta]
    (tau : alpha ≃ alpha) (sigma : beta ≃ beta)
    (F : alpha → ℝ) (G : beta → ℝ) (eta : ℝ) (heta : 0 ≤ eta)
    (hboundF : ∀ x, |F x| ≤ 4) (hboundG : ∀ y, |G y| ≤ 4)
    (hsigmaInvolutive : ∀ y, sigma (sigma y) = y)
    (hsigmaFree : ∀ y, sigma y ≠ y)
    (hantisymmetricG : ∀ y, G (sigma y) = -G y)
    (hSum : Probability.avg (fun pair : alpha × beta ↦
      phaseTypeTritDistance (F pair.1 + G pair.2) ^ 2) ≤ eta ^ 2)
    (hF : Probability.avg (fun x ↦ parityLatticeDistance 0 (F x) ^ 2) ≤
      4 * eta ^ 2)
    (hG : Probability.avg (fun y ↦ parityLatticeDistance 0 (G y) ^ 2) ≤
      4 * eta ^ 2) :
    Probability.avg (fun x ↦ phaseTypeMiddleEvenIndicator
        (orbitwiseParityRound tau F 0 x)) *
      Probability.avg (fun y ↦ phaseTypeMiddleEvenIndicator
        (orbitwiseParityRound sigma G 0 y)) ≤ 25 / 2 * eta ^ 2 := by
  have hproduct := avg_middleEvenIndicator_mul_avg_middleEvenIndicator_le_two_mul_failure
    tau sigma F G hboundF hboundG hsigmaInvolutive hsigmaFree hantisymmetricG
  have hbad := avg_roundedSumFailureIndicator_le
    tau sigma F G 0 eta heta hSum hF hG
  nlinarith

/-- Squaring a bounded even rounded value splits exactly into its outer and middle
indicators. -/
theorem sq_eq_outerEvenIndicator_add_middleEvenIndicator
    {r : ℝ} (hcases : r = -4 ∨ r = -2 ∨ r = 0 ∨ r = 2 ∨ r = 4) :
    r ^ 2 = 16 * phaseTypeOuterEvenIndicator r +
      4 * phaseTypeMiddleEvenIndicator r := by
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [phaseTypeOuterEvenIndicator, phaseTypeMiddleEvenIndicator]

/-- Exact second-moment decomposition of an even orbitwise rounding. -/
theorem avg_sq_orbitwiseParityRound_zero_eq
    {alpha : Type*} [Fintype alpha]
    (tau : alpha ≃ alpha) (F : alpha → ℝ) (hbound : ∀ x, |F x| ≤ 4) :
    Probability.avg (fun x ↦ orbitwiseParityRound tau F 0 x ^ 2) =
      16 * Probability.avg (fun x ↦ phaseTypeOuterEvenIndicator
        (orbitwiseParityRound tau F 0 x)) +
      4 * Probability.avg (fun x ↦ phaseTypeMiddleEvenIndicator
        (orbitwiseParityRound tau F 0 x)) := by
  calc
    Probability.avg (fun x ↦ orbitwiseParityRound tau F 0 x ^ 2) =
        Probability.avg (fun x ↦
          16 * phaseTypeOuterEvenIndicator (orbitwiseParityRound tau F 0 x) +
          4 * phaseTypeMiddleEvenIndicator (orbitwiseParityRound tau F 0 x)) := by
      apply congrArg Probability.avg
      funext x
      exact sq_eq_outerEvenIndicator_add_middleEvenIndicator
        (orbitwiseParityRound_zero_value_cases tau F hbound x)
    _ = 16 * Probability.avg (fun x ↦ phaseTypeOuterEvenIndicator
          (orbitwiseParityRound tau F 0 x)) +
        4 * Probability.avg (fun x ↦ phaseTypeMiddleEvenIndicator
          (orbitwiseParityRound tau F 0 x)) := by
      rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left]

/-- Every even indicator average is nonnegative. -/
theorem avg_phaseTypeEvenIndicator_nonneg
    {alpha : Type*} [Fintype alpha] [Nonempty alpha] (indicator : ℝ → ℝ)
    (hindicator : ∀ r, 0 ≤ indicator r) (F : alpha → ℝ) :
    0 ≤ Probability.avg (fun x ↦ indicator (F x)) := by
  exact Probability.avg_nonneg (fun x ↦ hindicator (F x))

/-- One of two nonnegative middle masses with product at most `25 / 2 * eta^2` is at
most `(18 / 5) * eta`. -/
theorem one_middleMass_le_eighteen_fifths
    {bF bG eta : ℝ} (hbF : 0 ≤ bF) (hbG : 0 ≤ bG) (heta : 0 ≤ eta)
    (hproduct : bF * bG ≤ 25 / 2 * eta ^ 2) :
    bF ≤ 18 / 5 * eta ∨ bG ≤ 18 / 5 * eta := by
  rcases le_total bF bG with hle | hle
  · left
    have hsquare : bF ^ 2 ≤ 25 / 2 * eta ^ 2 := by
      calc
        bF ^ 2 = bF * bF := by ring
        _ ≤ bF * bG := mul_le_mul_of_nonneg_left hle hbF
        _ ≤ 25 / 2 * eta ^ 2 := hproduct
    have htarget : 0 ≤ 18 / 5 * eta := by positivity
    nlinarith [sq_nonneg (18 / 5 * eta - bF)]
  · right
    have hsquare : bG ^ 2 ≤ 25 / 2 * eta ^ 2 := by
      calc
        bG ^ 2 = bG * bG := by ring
        _ ≤ bF * bG := mul_le_mul_of_nonneg_right hle hbG
        _ ≤ 25 / 2 * eta ^ 2 := hproduct
    have htarget : 0 ≤ 18 / 5 * eta := by positivity
    nlinarith [sq_nonneg (18 / 5 * eta - bG)]

/-- If one even rounded summand has the controlled outer and middle masses, its original
second moment is at most `50 * eta`. -/
theorem avg_sq_le_fifty_eta_of_even_mass_bounds
    {alpha : Type*} [Fintype alpha] [Nonempty alpha]
    (tau : alpha ≃ alpha) (F : alpha → ℝ) (eta : ℝ)
    (heta : 0 ≤ eta) (hetaSmall : eta ≤ 1 / 20)
    (hbound : ∀ x, |F x| ≤ 4)
    (hphase : Probability.avg (fun x ↦ parityLatticeDistance 0 (F x) ^ 2) ≤
      4 * eta ^ 2)
    (houter : Probability.avg (fun x ↦ phaseTypeOuterEvenIndicator
      (orbitwiseParityRound tau F 0 x)) ≤ 25 / 2 * eta ^ 2)
    (hmiddle : Probability.avg (fun x ↦ phaseTypeMiddleEvenIndicator
      (orbitwiseParityRound tau F 0 x)) ≤ 18 / 5 * eta) :
    Probability.avg (fun x ↦ F x ^ 2) ≤ 50 * eta := by
  let Fbar : alpha → ℝ := orbitwiseParityRound tau F 0
  have hrounded : Probability.avg (fun x ↦ Fbar x ^ 2) ≤
      16 * (25 / 2 * eta ^ 2) + 4 * (18 / 5 * eta) := by
    rw [avg_sq_orbitwiseParityRound_zero_eq tau F hbound]
    nlinarith
  have herror : Probability.avg (fun x ↦ (F x - Fbar x) ^ 2) ≤ 4 * eta ^ 2 := by
    rw [avg_sq_sub_orbitwiseParityRound_eq]
    exact hphase
  have hpointwise : ∀ x, F x ^ 2 ≤ 2 * Fbar x ^ 2 + 2 * (F x - Fbar x) ^ 2 := by
    intro x
    nlinarith [sq_nonneg (Fbar x - (F x - Fbar x))]
  have havg := Probability.avg_le_avg hpointwise
  rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left] at havg
  nlinarith [sq_nonneg eta]

/-- Swapping the two independent coordinates preserves the trit-sum second moment. -/
theorem avg_sq_phaseTypeTritDistance_add_comm_le
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    (F : alpha → ℝ) (G : beta → ℝ) (eta : ℝ)
    (hSum : Probability.avg (fun pair : alpha × beta ↦
      phaseTypeTritDistance (F pair.1 + G pair.2) ^ 2) ≤ eta ^ 2) :
    Probability.avg (fun pair : beta × alpha ↦
      phaseTypeTritDistance (G pair.1 + F pair.2) ^ 2) ≤ eta ^ 2 := by
  have havgEq := Probability.avg_equiv (Equiv.prodComm beta alpha)
    (fun pair : alpha × beta ↦ phaseTypeTritDistance (F pair.1 + G pair.2) ^ 2)
  change Probability.avg (fun pair : beta × alpha ↦
    phaseTypeTritDistance (F pair.2 + G pair.1) ^ 2) = _ at havgEq
  calc
    Probability.avg (fun pair : beta × alpha ↦
        phaseTypeTritDistance (G pair.1 + F pair.2) ^ 2) =
        Probability.avg (fun pair : beta × alpha ↦
          phaseTypeTritDistance (F pair.2 + G pair.1) ^ 2) := by
      apply congrArg Probability.avg
      funext pair
      rw [add_comm]
    _ = Probability.avg (fun pair : alpha × beta ↦
        phaseTypeTritDistance (F pair.1 + G pair.2) ^ 2) := havgEq
    _ ≤ eta ^ 2 := hSum

/-- Energy conclusion of the even case of the phase-type lemma. Let `0 ≤ η ≤ 1/20`, let `F` and
`G` be bounded by `4` and antisymmetric under fixed-point-free involutions `τ`, `σ`, let the mean
squared trit distance of `F(x) + G(y)` over independent `x, y` be at most `η²`, and let both `F`
and `G` be within mean squared distance `4η²` of the even lattice. Then
`min (E F², E G²) ≤ 50η`. -/
theorem min_avg_sq_le_fifty_eta_of_even_phase
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    [Nonempty alpha] [Nonempty beta]
    (tau : alpha ≃ alpha) (sigma : beta ≃ beta)
    (F : alpha → ℝ) (G : beta → ℝ) (eta : ℝ)
    (heta : 0 ≤ eta) (hetaSmall : eta ≤ 1 / 20)
    (hboundF : ∀ x, |F x| ≤ 4) (hboundG : ∀ y, |G y| ≤ 4)
    (htauInvolutive : ∀ x, tau (tau x) = x) (htauFree : ∀ x, tau x ≠ x)
    (hsigmaInvolutive : ∀ y, sigma (sigma y) = y)
    (hsigmaFree : ∀ y, sigma y ≠ y)
    (hantisymmetricF : ∀ x, F (tau x) = -F x)
    (hantisymmetricG : ∀ y, G (sigma y) = -G y)
    (hSum : Probability.avg (fun pair : alpha × beta ↦
      phaseTypeTritDistance (F pair.1 + G pair.2) ^ 2) ≤ eta ^ 2)
    (hF : Probability.avg (fun x ↦ parityLatticeDistance 0 (F x) ^ 2) ≤
      4 * eta ^ 2)
    (hG : Probability.avg (fun y ↦ parityLatticeDistance 0 (G y) ^ 2) ≤
      4 * eta ^ 2) :
    min (Probability.avg (fun x ↦ F x ^ 2)) (Probability.avg (fun y ↦ G y ^ 2)) ≤ 50 * eta := by
  let Fbar : alpha → ℝ := orbitwiseParityRound tau F 0
  let Gbar : beta → ℝ := orbitwiseParityRound sigma G 0
  let bF := Probability.avg (fun x ↦ phaseTypeMiddleEvenIndicator (Fbar x))
  let bG := Probability.avg (fun y ↦ phaseTypeMiddleEvenIndicator (Gbar y))
  have hbF : 0 ≤ bF := by
    apply Probability.avg_nonneg
    intro x
    unfold phaseTypeMiddleEvenIndicator
    split_ifs <;> norm_num
  have hbG : 0 ≤ bG := by
    apply Probability.avg_nonneg
    intro y
    unfold phaseTypeMiddleEvenIndicator
    split_ifs <;> norm_num
  have hproduct : bF * bG ≤ 25 / 2 * eta ^ 2 :=
    avg_middleEvenIndicator_product_le tau sigma F G eta heta hboundF hboundG
      hsigmaInvolutive hsigmaFree hantisymmetricG hSum hF hG
  have hmiddle := one_middleMass_le_eighteen_fifths hbF hbG heta hproduct
  have houterF := avg_outerEvenIndicator_le tau sigma F G eta heta hboundF hboundG
    hsigmaInvolutive hsigmaFree hantisymmetricG hSum hF hG
  have hSumComm := avg_sq_phaseTypeTritDistance_add_comm_le F G eta hSum
  have houterG := avg_outerEvenIndicator_le sigma tau G F eta heta hboundG hboundF
    htauInvolutive htauFree hantisymmetricF hSumComm hG hF
  rcases hmiddle with hmiddleF | hmiddleG
  · have henergyF := avg_sq_le_fifty_eta_of_even_mass_bounds
      tau F eta heta hetaSmall hboundF hF houterF hmiddleF
    exact le_trans (min_le_left _ _) henergyF
  · have henergyG := avg_sq_le_fifty_eta_of_even_mass_bounds
      sigma G eta heta hetaSmall hboundG hG houterG hmiddleG
    exact le_trans (min_le_right _ _) henergyG

/-- Pointwise trit-distance estimate from an even rounded value. -/
theorem phaseTypeTritDistance_le_abs_sub_add_two_outerEvenIndicator
    {r rbar : ℝ}
    (hcases : rbar = -4 ∨ rbar = -2 ∨ rbar = 0 ∨ rbar = 2 ∨ rbar = 4) :
    phaseTypeTritDistance r ≤
      |r - rbar| + 2 * phaseTypeOuterEvenIndicator rbar := by
  unfold phaseTypeTritDistance
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · have hmem : (-2 : ℝ) ∈ phaseTypeTritSet := by simp [phaseTypeTritSet]
    calc
      Metric.infDist r phaseTypeTritSet ≤ dist r (-2 : ℝ) :=
        Metric.infDist_le_dist_of_mem hmem
      _ ≤ dist r (-4 : ℝ) + dist (-4 : ℝ) (-2 : ℝ) :=
        dist_triangle _ _ _
      _ = |r - (-4)| + 2 * phaseTypeOuterEvenIndicator (-4) := by
        norm_num [Real.dist_eq, phaseTypeOuterEvenIndicator]
  · have hmem : (-2 : ℝ) ∈ phaseTypeTritSet := by simp [phaseTypeTritSet]
    calc
      Metric.infDist r phaseTypeTritSet ≤ dist r (-2 : ℝ) :=
        Metric.infDist_le_dist_of_mem hmem
      _ = |r - (-2)| + 2 * phaseTypeOuterEvenIndicator (-2) := by
        norm_num [Real.dist_eq, phaseTypeOuterEvenIndicator]
  · have hmem : (0 : ℝ) ∈ phaseTypeTritSet := by simp [phaseTypeTritSet]
    calc
      Metric.infDist r phaseTypeTritSet ≤ dist r (0 : ℝ) :=
        Metric.infDist_le_dist_of_mem hmem
      _ = |r - 0| + 2 * phaseTypeOuterEvenIndicator 0 := by
        norm_num [Real.dist_eq, phaseTypeOuterEvenIndicator]
  · have hmem : (2 : ℝ) ∈ phaseTypeTritSet := by simp [phaseTypeTritSet]
    calc
      Metric.infDist r phaseTypeTritSet ≤ dist r (2 : ℝ) :=
        Metric.infDist_le_dist_of_mem hmem
      _ = |r - 2| + 2 * phaseTypeOuterEvenIndicator 2 := by
        norm_num [Real.dist_eq, phaseTypeOuterEvenIndicator]
  · have hmem : (2 : ℝ) ∈ phaseTypeTritSet := by simp [phaseTypeTritSet]
    calc
      Metric.infDist r phaseTypeTritSet ≤ dist r (2 : ℝ) :=
        Metric.infDist_le_dist_of_mem hmem
      _ ≤ dist r (4 : ℝ) + dist (4 : ℝ) (2 : ℝ) :=
        dist_triangle _ _ _
      _ = |r - 4| + 2 * phaseTypeOuterEvenIndicator 4 := by
        norm_num [Real.dist_eq, phaseTypeOuterEvenIndicator]

/-- Squared pointwise form of even rounding back to the trit alphabet. -/
theorem phaseTypeTritDistance_sq_le_roundingError_add_outerEvenIndicator
    {r rbar : ℝ}
    (hcases : rbar = -4 ∨ rbar = -2 ∨ rbar = 0 ∨ rbar = 2 ∨ rbar = 4) :
    phaseTypeTritDistance r ^ 2 ≤
      2 * (r - rbar) ^ 2 + 8 * phaseTypeOuterEvenIndicator rbar := by
  have hle := phaseTypeTritDistance_le_abs_sub_add_two_outerEvenIndicator
    (r := r) hcases
  have htrit : 0 ≤ phaseTypeTritDistance r := Metric.infDist_nonneg
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · norm_num [phaseTypeOuterEvenIndicator] at hle ⊢
    have hsq := sq_le_two_mul_sq_add_eight_of_nonneg_of_le_add_two
      htrit (abs_nonneg (r + 4)) hle
    rw [sq_abs] at hsq
    exact hsq
  · norm_num [phaseTypeOuterEvenIndicator] at hle ⊢
    have hsq := sq_le_two_mul_sq_of_nonneg_of_le
      htrit (abs_nonneg (r + 2)) hle
    rw [sq_abs] at hsq
    exact hsq
  · norm_num [phaseTypeOuterEvenIndicator] at hle ⊢
    have hsq := sq_le_two_mul_sq_of_nonneg_of_le
      htrit (abs_nonneg r) hle
    rw [sq_abs] at hsq
    exact hsq
  · norm_num [phaseTypeOuterEvenIndicator] at hle ⊢
    have hsq := sq_le_two_mul_sq_of_nonneg_of_le
      htrit (abs_nonneg (r - 2)) hle
    rw [sq_abs] at hsq
    exact hsq
  · norm_num [phaseTypeOuterEvenIndicator] at hle ⊢
    have hsq := sq_le_two_mul_sq_add_eight_of_nonneg_of_le_add_two
      htrit (abs_nonneg (r - 4)) hle
    rw [sq_abs] at hsq
    exact hsq

/-- Trit-distance conclusion of the even case for the first function: if `|F|, |G| ≤ 4`, `F` and
`G` are within mean squared distance `4η²` of the even lattice, `G` is antisymmetric under a
fixed-point-free involution, and the trit-distance bound `η²` holds for the sum, then
`E[phaseTypeTritDistance(F)²] ≤ 110η²`. -/
theorem avg_sq_phaseTypeTritDistance_le_of_even_phase
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    [Nonempty alpha] [Nonempty beta]
    (tau : alpha ≃ alpha) (sigma : beta ≃ beta)
    (F : alpha → ℝ) (G : beta → ℝ) (eta : ℝ) (heta : 0 ≤ eta)
    (hboundF : ∀ x, |F x| ≤ 4) (hboundG : ∀ y, |G y| ≤ 4)
    (hsigmaInvolutive : ∀ y, sigma (sigma y) = y)
    (hsigmaFree : ∀ y, sigma y ≠ y)
    (hantisymmetricG : ∀ y, G (sigma y) = -G y)
    (hSum : Probability.avg (fun pair : alpha × beta ↦
      phaseTypeTritDistance (F pair.1 + G pair.2) ^ 2) ≤ eta ^ 2)
    (hF : Probability.avg (fun x ↦ parityLatticeDistance 0 (F x) ^ 2) ≤
      4 * eta ^ 2)
    (hG : Probability.avg (fun y ↦ parityLatticeDistance 0 (G y) ^ 2) ≤
      4 * eta ^ 2) :
    Probability.avg (fun x ↦ phaseTypeTritDistance (F x) ^ 2) ≤ 110 * eta ^ 2 := by
  let Fbar : alpha → ℝ := orbitwiseParityRound tau F 0
  have htail : Probability.avg (fun x ↦ phaseTypeOuterEvenIndicator (Fbar x)) ≤
      25 / 2 * eta ^ 2 :=
    avg_outerEvenIndicator_le tau sigma F G eta heta hboundF hboundG
      hsigmaInvolutive hsigmaFree hantisymmetricG hSum hF hG
  have herror : Probability.avg (fun x ↦ (F x - Fbar x) ^ 2) ≤ 4 * eta ^ 2 := by
    rw [avg_sq_sub_orbitwiseParityRound_eq]
    exact hF
  have hpointwise : ∀ x, phaseTypeTritDistance (F x) ^ 2 ≤
      2 * (F x - Fbar x) ^ 2 + 8 * phaseTypeOuterEvenIndicator (Fbar x) := by
    intro x
    exact phaseTypeTritDistance_sq_le_roundingError_add_outerEvenIndicator
      (orbitwiseParityRound_zero_value_cases tau F hboundF x)
  have havg := Probability.avg_le_avg hpointwise
  rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left] at havg
  nlinarith [sq_nonneg eta]

/-- Even case of the phase-type lemma (Step 5): both functions have mean squared trit distance at
most `110η²`, and the smaller of their second moments is at most `50η`. -/
theorem phaseType_even_phase_conclusions
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    [Nonempty alpha] [Nonempty beta]
    (tau : alpha ≃ alpha) (sigma : beta ≃ beta)
    (F : alpha → ℝ) (G : beta → ℝ) (eta : ℝ)
    (heta : 0 ≤ eta) (hetaSmall : eta ≤ 1 / 20)
    (hboundF : ∀ x, |F x| ≤ 4) (hboundG : ∀ y, |G y| ≤ 4)
    (htauInvolutive : ∀ x, tau (tau x) = x) (htauFree : ∀ x, tau x ≠ x)
    (hsigmaInvolutive : ∀ y, sigma (sigma y) = y)
    (hsigmaFree : ∀ y, sigma y ≠ y)
    (hantisymmetricF : ∀ x, F (tau x) = -F x)
    (hantisymmetricG : ∀ y, G (sigma y) = -G y)
    (hSum : Probability.avg (fun pair : alpha × beta ↦
      phaseTypeTritDistance (F pair.1 + G pair.2) ^ 2) ≤ eta ^ 2)
    (hF : Probability.avg (fun x ↦ parityLatticeDistance 0 (F x) ^ 2) ≤
      4 * eta ^ 2)
    (hG : Probability.avg (fun y ↦ parityLatticeDistance 0 (G y) ^ 2) ≤
      4 * eta ^ 2) :
    Probability.avg (fun x ↦ phaseTypeTritDistance (F x) ^ 2) ≤ 110 * eta ^ 2 ∧
      Probability.avg (fun y ↦ phaseTypeTritDistance (G y) ^ 2) ≤ 110 * eta ^ 2 ∧
      min (Probability.avg (fun x ↦ F x ^ 2)) (Probability.avg (fun y ↦ G y ^ 2)) ≤ 50 * eta := by
  have hfirst := avg_sq_phaseTypeTritDistance_le_of_even_phase
    tau sigma F G eta heta hboundF hboundG hsigmaInvolutive hsigmaFree
      hantisymmetricG hSum hF hG
  have hSumComm := avg_sq_phaseTypeTritDistance_add_comm_le F G eta hSum
  have hsecond := avg_sq_phaseTypeTritDistance_le_of_even_phase
    sigma tau G F eta heta hboundG hboundF htauInvolutive htauFree
      hantisymmetricF hSumComm hG hF
  have henergy := min_avg_sq_le_fifty_eta_of_even_phase
    tau sigma F G eta heta hetaSmall hboundF hboundG htauInvolutive htauFree
      hsigmaInvolutive hsigmaFree hantisymmetricF hantisymmetricG hSum hF hG
  exact ⟨hfirst, hsecond, henergy⟩

end
end Grassmann.BilinearForms
