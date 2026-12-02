import Grassmann.BilinearForms.PhaseType.Trit
import Probability.Average.L2Triangle

/-!
# Odd-phase conclusion of the phase-type lemma

This file treats the odd phase of the phase-type lemma. Given real functions `F` and `G`,
bounded by `4` and odd under fixed-point-free involutions, whose sum `F x + G y` is close in
mean square to the trit alphabet `{-2, 0, 2}` and which are each close to the odd integers, it
combines the exact finite `L2` triangle inequality with orbitwise rounding to odd integers. It
proves the `25 / 4 * eta^2` bound on the mass of invalid rounded sums, the bound on the mass of
the outer odd values `±3`, and the final `110 * eta^2` approximation of `F` and `G` by the sign
set `{-1, 1}`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The two signs, viewed as a subset of the reals. -/
def phaseTypeSignSet : Set ℝ :=
  {-1, 1}

/-- Distance to the real sign set. -/
def phaseTypeSignDistance (r : ℝ) : ℝ :=
  Metric.infDist r phaseTypeSignSet

/-- The sign set is nonempty. -/
theorem phaseTypeSignSet_nonempty : phaseTypeSignSet.Nonempty := by
  exact ⟨1, by simp [phaseTypeSignSet]⟩

/-- Indicator of the outer odd values `-3` and `3`. -/
noncomputable def phaseTypeOuterOddIndicator (r : ℝ) : ℝ := by
  classical
  exact if |r| = 3 then 1 else 0

/-- The distance of `F x + G y` to the trit alphabet `{-2, 0, 2}`, as a function on
`alpha × beta`; the first of the three error functions in the rounded-sum comparison. -/
def phaseTypeRoundedSumBaseError
    {alpha beta : Type*} (F : alpha → ℝ) (G : beta → ℝ) :
    alpha × beta → ℝ :=
  fun pair ↦ phaseTypeTritDistance (F pair.1 + G pair.2)

/-- The rounding error `|F x - F̄ x|` of the first summand, where `F̄` is the orbitwise
parity rounding of `F` along `tau` to the lattice of parity `theta`, as a function on
`alpha × beta`. -/
def phaseTypeRoundedFirstError
    {alpha beta : Type*} [Fintype alpha]
    (tau : alpha ≃ alpha) (F : alpha → ℝ) (theta : F2) : alpha × beta → ℝ :=
  fun pair ↦ |F pair.1 - orbitwiseParityRound tau F theta pair.1|

/-- The rounding error `|G y - Ḡ y|` of the second summand, where `Ḡ` is the orbitwise
parity rounding of `G` along `sigma` to the lattice of parity `theta`, as a function on
`alpha × beta`. -/
def phaseTypeRoundedSecondError
    {alpha beta : Type*} [Fintype beta]
    (sigma : beta ≃ beta) (G : beta → ℝ) (theta : F2) : alpha × beta → ℝ :=
  fun pair ↦ |G pair.2 - orbitwiseParityRound sigma G theta pair.2|

/-- The first-coordinate rounding error has the same second moment on the product. -/
theorem avg_sq_phaseTypeRoundedFirstError_le
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    [Nonempty alpha] [Nonempty beta]
    (tau : alpha ≃ alpha) (F : alpha → ℝ) (theta : F2) (eta : ℝ)
    (hF : Probability.avg (fun x ↦ parityLatticeDistance theta (F x) ^ 2) ≤
      4 * eta ^ 2) :
    Probability.avg (fun pair : alpha × beta ↦
      phaseTypeRoundedFirstError tau F theta pair ^ 2) ≤ (2 * eta) ^ 2 := by
  calc
    Probability.avg (fun pair : alpha × beta ↦
        phaseTypeRoundedFirstError tau F theta pair ^ 2) =
        Probability.avg (fun x ↦ |F x - orbitwiseParityRound tau F theta x| ^ 2) := by
      simpa [phaseTypeRoundedFirstError] using
        (Probability.avg_product_right_const (α := alpha) (β := beta)
          (fun x ↦ (F x - orbitwiseParityRound tau F theta x) ^ 2))
    _ = Probability.avg (fun x ↦ (F x - orbitwiseParityRound tau F theta x) ^ 2) := by
      apply congrArg Probability.avg
      funext x
      exact sq_abs _
    _ = Probability.avg (fun x ↦ parityLatticeDistance theta (F x) ^ 2) :=
      avg_sq_sub_orbitwiseParityRound_eq tau F theta
    _ ≤ (2 * eta) ^ 2 := by nlinarith

/-- The second-coordinate rounding error has the same second moment on the product. -/
theorem avg_sq_phaseTypeRoundedSecondError_le
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    [Nonempty alpha] [Nonempty beta]
    (sigma : beta ≃ beta) (G : beta → ℝ) (theta : F2) (eta : ℝ)
    (hG : Probability.avg (fun y ↦ parityLatticeDistance theta (G y) ^ 2) ≤
      4 * eta ^ 2) :
    Probability.avg (fun pair : alpha × beta ↦
      phaseTypeRoundedSecondError sigma G theta pair ^ 2) ≤ (2 * eta) ^ 2 := by
  calc
    Probability.avg (fun pair : alpha × beta ↦
        phaseTypeRoundedSecondError sigma G theta pair ^ 2) =
        Probability.avg (fun y ↦ |G y - orbitwiseParityRound sigma G theta y| ^ 2) := by
      simpa [phaseTypeRoundedSecondError] using
        (avg_product_left_const (alpha := alpha) (beta := beta)
          (fun y ↦ (G y - orbitwiseParityRound sigma G theta y) ^ 2))
    _ = Probability.avg (fun y ↦ (G y - orbitwiseParityRound sigma G theta y) ^ 2) := by
      apply congrArg Probability.avg
      funext y
      exact sq_abs _
    _ = Probability.avg (fun y ↦ parityLatticeDistance theta (G y) ^ 2) :=
      avg_sq_sub_orbitwiseParityRound_eq sigma G theta
    _ ≤ (2 * eta) ^ 2 := by nlinarith

/-- The rounded sum has mean-square trit distance at most `(5 * eta)^2`. -/
theorem avg_sq_roundedSum_phaseTypeTritDistance_le
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    [Nonempty alpha] [Nonempty beta]
    (tau : alpha ≃ alpha) (sigma : beta ≃ beta)
    (F : alpha → ℝ) (G : beta → ℝ) (theta : F2) (eta : ℝ)
    (heta : 0 ≤ eta)
    (hSum : Probability.avg (fun pair : alpha × beta ↦
      phaseTypeTritDistance (F pair.1 + G pair.2) ^ 2) ≤ eta ^ 2)
    (hF : Probability.avg (fun x ↦ parityLatticeDistance theta (F x) ^ 2) ≤
      4 * eta ^ 2)
    (hG : Probability.avg (fun y ↦ parityLatticeDistance theta (G y) ^ 2) ≤
      4 * eta ^ 2) :
    Probability.avg (fun pair : alpha × beta ↦
      phaseTypeTritDistance
        (orbitwiseParityRound tau F theta pair.1 +
          orbitwiseParityRound sigma G theta pair.2) ^ 2) ≤ (5 * eta) ^ 2 := by
  let e0 := phaseTypeRoundedSumBaseError F G
  let eF := phaseTypeRoundedFirstError (beta := beta) tau F theta
  let eG := phaseTypeRoundedSecondError (alpha := alpha) sigma G theta
  have h0 : Probability.avg (fun pair ↦ e0 pair ^ 2) ≤ eta ^ 2 := hSum
  have hFirst : Probability.avg (fun pair ↦ eF pair ^ 2) ≤ (2 * eta) ^ 2 :=
    avg_sq_phaseTypeRoundedFirstError_le tau F theta eta hF
  have hSecond : Probability.avg (fun pair ↦ eG pair ^ 2) ≤ (2 * eta) ^ 2 :=
    avg_sq_phaseTypeRoundedSecondError_le sigma G theta eta hG
  have htriangle : Probability.avg (fun pair ↦ (e0 pair + eF pair + eG pair) ^ 2) ≤
      (eta + 2 * eta + 2 * eta) ^ 2 :=
    Probability.avg_sq_add_add_le_sq_add_add_bounds e0 eF eG eta (2 * eta) (2 * eta)
      heta (by positivity) (by positivity) h0 hFirst hSecond
  calc
    Probability.avg (fun pair : alpha × beta ↦
        phaseTypeTritDistance
          (orbitwiseParityRound tau F theta pair.1 +
            orbitwiseParityRound sigma G theta pair.2) ^ 2) ≤
        Probability.avg (fun pair ↦ (e0 pair + eF pair + eG pair) ^ 2) := by
      apply Probability.avg_le_avg
      intro pair
      have hle := phaseTypeTritDistance_add_le_add_errors
        (F pair.1) (G pair.2) (orbitwiseParityRound tau F theta pair.1)
          (orbitwiseParityRound sigma G theta pair.2)
      have hleft : 0 ≤ phaseTypeTritDistance
          (orbitwiseParityRound tau F theta pair.1 +
            orbitwiseParityRound sigma G theta pair.2) := Metric.infDist_nonneg
      have hright : 0 ≤ e0 pair + eF pair + eG pair := by
        dsimp [e0, eF, eG, phaseTypeRoundedSumBaseError,
          phaseTypeRoundedFirstError, phaseTypeRoundedSecondError]
        exact add_nonneg
          (add_nonneg Metric.infDist_nonneg (abs_nonneg _)) (abs_nonneg _)
      dsimp [e0, eF, eG, phaseTypeRoundedSumBaseError,
        phaseTypeRoundedFirstError, phaseTypeRoundedSecondError]
      nlinarith
    _ ≤ (eta + 2 * eta + 2 * eta) ^ 2 := htriangle
    _ = (5 * eta) ^ 2 := by ring

/-- The probability mass of invalid rounded sums is at most `25 / 4 * eta^2`. -/
theorem avg_roundedSumFailureIndicator_le
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    [Nonempty alpha] [Nonempty beta]
    (tau : alpha ≃ alpha) (sigma : beta ≃ beta)
    (F : alpha → ℝ) (G : beta → ℝ) (theta : F2) (eta : ℝ)
    (heta : 0 ≤ eta)
    (hSum : Probability.avg (fun pair : alpha × beta ↦
      phaseTypeTritDistance (F pair.1 + G pair.2) ^ 2) ≤ eta ^ 2)
    (hF : Probability.avg (fun x ↦ parityLatticeDistance theta (F x) ^ 2) ≤
      4 * eta ^ 2)
    (hG : Probability.avg (fun y ↦ parityLatticeDistance theta (G y) ^ 2) ≤
      4 * eta ^ 2) :
    Probability.avg (fun pair : alpha × beta ↦ phaseTypeTritFailureIndicator
      (orbitwiseParityRound tau F theta pair.1 +
        orbitwiseParityRound sigma G theta pair.2)) ≤ 25 / 4 * eta ^ 2 := by
  have hdistance := avg_sq_roundedSum_phaseTypeTritDistance_le
    tau sigma F G theta eta heta hSum hF hG
  have hpointwise : ∀ pair : alpha × beta,
      4 * phaseTypeTritFailureIndicator
        (orbitwiseParityRound tau F theta pair.1 +
          orbitwiseParityRound sigma G theta pair.2) ≤
        phaseTypeTritDistance
          (orbitwiseParityRound tau F theta pair.1 +
            orbitwiseParityRound sigma G theta pair.2) ^ 2 := by
    intro pair
    apply four_mul_phaseTypeTritFailureIndicator_le_sq
    exact add_orbitwiseParityRound_mem_parityLattice_zero
      tau sigma F G theta pair.1 pair.2
  have havg := Probability.avg_le_avg hpointwise
  rw [Probability.avg_mul_left] at havg
  nlinarith

/-- For outer odd `a` and any allowed odd `b`, one of `a + b` and `a - b` leaves the
trit alphabet. -/
theorem one_le_failureIndicator_add_failureIndicator_sub_of_outer_odd
    {a b : ℝ} (ha : a = -3 ∨ a = 3)
    (hb : b = -3 ∨ b = -1 ∨ b = 1 ∨ b = 3) :
    1 ≤ phaseTypeTritFailureIndicator (a + b) +
      phaseTypeTritFailureIndicator (a - b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    norm_num [phaseTypeTritFailureIndicator, phaseTypeTritSet]

/-- Antisymmetry makes at least half of a fiber invalid when the fixed odd value is outer. -/
theorem half_le_avg_failureIndicator_add_antisymmetric_odd
    {beta : Type*} [Fintype beta] [Nonempty beta]
    (sigma : beta ≃ beta) (B : beta → ℝ) (a : ℝ)
    (ha : a = -3 ∨ a = 3) (hantisymmetric : ∀ y, B (sigma y) = -B y)
    (hBvalues : ∀ y, B y = -3 ∨ B y = -1 ∨ B y = 1 ∨ B y = 3) :
    1 / 2 ≤ Probability.avg (fun y ↦ phaseTypeTritFailureIndicator (a + B y)) := by
  let bad : beta → ℝ := fun y ↦ phaseTypeTritFailureIndicator (a + B y)
  have hpair : ∀ y, 1 ≤ bad y + bad (sigma y) := by
    intro y
    dsimp [bad]
    rw [hantisymmetric]
    change 1 ≤ phaseTypeTritFailureIndicator (a + B y) +
      phaseTypeTritFailureIndicator (a - B y)
    exact one_le_failureIndicator_add_failureIndicator_sub_of_outer_odd
      ha (hBvalues y)
  have havgPair : 1 ≤ Probability.avg bad + Probability.avg bad := by
    calc
      1 = Probability.avg (fun _y : beta ↦ (1 : ℝ)) := by rw [Probability.avg_const]
      _ ≤ Probability.avg (fun y ↦ bad y + bad (sigma y)) := Probability.avg_le_avg hpair
      _ = Probability.avg bad + Probability.avg (fun y ↦ bad (sigma y)) := by rw [Probability.avg_add]
      _ = Probability.avg bad + Probability.avg bad := by rw [Probability.avg_equiv sigma bad]
  linarith

/-- The outer odd mass of the first rounded summand is at most twice the invalid-sum
mass. -/
theorem avg_outerOddIndicator_le_two_mul_avg_failureIndicator
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    [Nonempty alpha] [Nonempty beta]
    (tau : alpha ≃ alpha) (sigma : beta ≃ beta)
    (F : alpha → ℝ) (G : beta → ℝ)
    (hboundF : ∀ x, |F x| ≤ 4) (hboundG : ∀ y, |G y| ≤ 4)
    (hsigmaInvolutive : ∀ y, sigma (sigma y) = y)
    (hsigmaFree : ∀ y, sigma y ≠ y)
    (hantisymmetricG : ∀ y, G (sigma y) = -G y) :
    Probability.avg (fun x ↦ phaseTypeOuterOddIndicator
      (orbitwiseParityRound tau F 1 x)) ≤
      2 * Probability.avg (fun pair : alpha × beta ↦ phaseTypeTritFailureIndicator
        (orbitwiseParityRound tau F 1 pair.1 +
          orbitwiseParityRound sigma G 1 pair.2)) := by
  let Abar : alpha → ℝ := orbitwiseParityRound tau F 1
  let Bbar : beta → ℝ := orbitwiseParityRound sigma G 1
  have hBanti : ∀ y, Bbar (sigma y) = -Bbar y := by
    intro y
    exact orbitwiseParityRound_antisymmetric sigma G 1
      hsigmaInvolutive hsigmaFree hantisymmetricG y
  have hBvalues : ∀ y, Bbar y = -3 ∨ Bbar y = -1 ∨ Bbar y = 1 ∨ Bbar y = 3 :=
    fun y ↦ orbitwiseParityRound_one_value_cases sigma G hboundG y
  have hfiber : ∀ x, (1 / 2) * phaseTypeOuterOddIndicator (Abar x) ≤
      Probability.avg (fun y ↦ phaseTypeTritFailureIndicator (Abar x + Bbar y)) := by
    intro x
    by_cases hx : |Abar x| = 3
    · have houter : Abar x = -3 ∨ Abar x = 3 := by
        rcases orbitwiseParityRound_one_value_cases tau F hboundF x with h | h | h | h
        · left
          exact h
        · change Abar x = -1 at h
          rw [h] at hx
          norm_num at hx
        · change Abar x = 1 at h
          rw [h] at hx
          norm_num at hx
        · right
          exact h
      simp [phaseTypeOuterOddIndicator, hx]
      simpa only [one_div] using
        (half_le_avg_failureIndicator_add_antisymmetric_odd
          sigma Bbar (Abar x) houter hBanti hBvalues)
    · simp [phaseTypeOuterOddIndicator, hx]
      apply Probability.avg_nonneg
      intro y
      unfold phaseTypeTritFailureIndicator
      split_ifs <;> norm_num
  have havg := Probability.avg_le_avg hfiber
  rw [Probability.avg_mul_left] at havg
  rw [← Probability.avg_prod_eq_avg_avg] at havg
  nlinarith

/-- The outer odd mass of the first rounded summand is at most `25 / 2 * eta^2`. -/
theorem avg_outerOddIndicator_le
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
    (hF : Probability.avg (fun x ↦ parityLatticeDistance 1 (F x) ^ 2) ≤
      4 * eta ^ 2)
    (hG : Probability.avg (fun y ↦ parityLatticeDistance 1 (G y) ^ 2) ≤
      4 * eta ^ 2) :
    Probability.avg (fun x ↦ phaseTypeOuterOddIndicator
      (orbitwiseParityRound tau F 1 x)) ≤ 25 / 2 * eta ^ 2 := by
  have htail := avg_outerOddIndicator_le_two_mul_avg_failureIndicator
    tau sigma F G hboundF hboundG hsigmaInvolutive hsigmaFree hantisymmetricG
  have hbad := avg_roundedSumFailureIndicator_le
    tau sigma F G 1 eta heta hSum hF hG
  nlinarith

/-- Pointwise sign-distance estimate from an odd rounded value. -/
theorem phaseTypeSignDistance_le_abs_sub_add_two_outerOddIndicator
    {r rbar : ℝ}
    (hcases : rbar = -3 ∨ rbar = -1 ∨ rbar = 1 ∨ rbar = 3) :
    phaseTypeSignDistance r ≤
      |r - rbar| + 2 * phaseTypeOuterOddIndicator rbar := by
  unfold phaseTypeSignDistance
  rcases hcases with rfl | rfl | rfl | rfl
  · have hmem : (-1 : ℝ) ∈ phaseTypeSignSet := by simp [phaseTypeSignSet]
    calc
      Metric.infDist r phaseTypeSignSet ≤ dist r (-1 : ℝ) :=
        Metric.infDist_le_dist_of_mem hmem
      _ ≤ dist r (-3 : ℝ) + dist (-3 : ℝ) (-1 : ℝ) :=
        dist_triangle _ _ _
      _ = |r - (-3)| + 2 * phaseTypeOuterOddIndicator (-3) := by
        norm_num [Real.dist_eq, phaseTypeOuterOddIndicator]
  · have hmem : (-1 : ℝ) ∈ phaseTypeSignSet := by simp [phaseTypeSignSet]
    calc
      Metric.infDist r phaseTypeSignSet ≤ dist r (-1 : ℝ) :=
        Metric.infDist_le_dist_of_mem hmem
      _ = |r - (-1)| + 2 * phaseTypeOuterOddIndicator (-1) := by
        norm_num [Real.dist_eq, phaseTypeOuterOddIndicator]
  · have hmem : (1 : ℝ) ∈ phaseTypeSignSet := by simp [phaseTypeSignSet]
    calc
      Metric.infDist r phaseTypeSignSet ≤ dist r (1 : ℝ) :=
        Metric.infDist_le_dist_of_mem hmem
      _ = |r - 1| + 2 * phaseTypeOuterOddIndicator 1 := by
        norm_num [Real.dist_eq, phaseTypeOuterOddIndicator]
  · have hmem : (1 : ℝ) ∈ phaseTypeSignSet := by simp [phaseTypeSignSet]
    calc
      Metric.infDist r phaseTypeSignSet ≤ dist r (1 : ℝ) :=
        Metric.infDist_le_dist_of_mem hmem
      _ ≤ dist r (3 : ℝ) + dist (3 : ℝ) (1 : ℝ) :=
        dist_triangle _ _ _
      _ = |r - 3| + 2 * phaseTypeOuterOddIndicator 3 := by
        norm_num [Real.dist_eq, phaseTypeOuterOddIndicator]

/-- Squaring a nonnegative comparison loses at most the harmless factor two used in the
odd-phase estimate. -/
theorem sq_le_two_mul_sq_of_nonneg_of_le {d e : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hle : d ≤ e) :
    d ^ 2 ≤ 2 * e ^ 2 := by
  have hmono : d ^ 2 ≤ e ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) (add_nonneg he hd)]
  nlinarith [sq_nonneg e]

/-- If `d ≤ e + 2`, then `d^2 ≤ 2 e^2 + 8`; equality in the second comparison occurs at
`e = 2`. -/
theorem sq_le_two_mul_sq_add_eight_of_nonneg_of_le_add_two {d e : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hle : d ≤ e + 2) :
    d ^ 2 ≤ 2 * e ^ 2 + 8 := by
  have hdiff : 0 ≤ (e + 2) - d := sub_nonneg.mpr hle
  have hsum : 0 ≤ (e + 2) + d := by linarith
  have hmono : d ^ 2 ≤ (e + 2) ^ 2 := by
    nlinarith [mul_nonneg hdiff hsum]
  nlinarith [sq_nonneg (e - 2)]

/-- Squared pointwise form of the odd rounding-to-sign estimate. -/
theorem phaseTypeSignDistance_sq_le_roundingError_add_outerOddIndicator
    {r rbar : ℝ}
    (hcases : rbar = -3 ∨ rbar = -1 ∨ rbar = 1 ∨ rbar = 3) :
    phaseTypeSignDistance r ^ 2 ≤
      2 * (r - rbar) ^ 2 + 8 * phaseTypeOuterOddIndicator rbar := by
  have hle := phaseTypeSignDistance_le_abs_sub_add_two_outerOddIndicator
    (r := r) hcases
  have hsign : 0 ≤ phaseTypeSignDistance r := Metric.infDist_nonneg
  rcases hcases with rfl | rfl | rfl | rfl
  · norm_num [phaseTypeOuterOddIndicator] at hle ⊢
    have hsq := sq_le_two_mul_sq_add_eight_of_nonneg_of_le_add_two
      hsign (abs_nonneg (r + 3)) hle
    rw [sq_abs] at hsq
    exact hsq
  · norm_num [phaseTypeOuterOddIndicator] at hle ⊢
    have hsq := sq_le_two_mul_sq_of_nonneg_of_le
      hsign (abs_nonneg (r + 1)) hle
    rw [sq_abs] at hsq
    exact hsq
  · norm_num [phaseTypeOuterOddIndicator] at hle ⊢
    have hsq := sq_le_two_mul_sq_of_nonneg_of_le
      hsign (abs_nonneg (r - 1)) hle
    rw [sq_abs] at hsq
    exact hsq
  · norm_num [phaseTypeOuterOddIndicator] at hle ⊢
    have hsq := sq_le_two_mul_sq_add_eight_of_nonneg_of_le_add_two
      hsign (abs_nonneg (r - 3)) hle
    rw [sq_abs] at hsq
    exact hsq

/-- Phase-type lemma, odd conclusion for the first summand: if `|F|, |G| ≤ 4`, `G` is odd under
a fixed-point-free involution `sigma`, the sum `F x + G y` has mean-square distance at most
`eta^2` from `{-2, 0, 2}`, and `F` and `G` have mean-square distance at most `4 eta^2` from the
odd integers, then `F` has mean-square distance at most `110 eta^2` from `{-1, 1}`. -/
theorem avg_sq_phaseTypeSignDistance_le_of_odd_phase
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
    (hF : Probability.avg (fun x ↦ parityLatticeDistance 1 (F x) ^ 2) ≤
      4 * eta ^ 2)
    (hG : Probability.avg (fun y ↦ parityLatticeDistance 1 (G y) ^ 2) ≤
      4 * eta ^ 2) :
    Probability.avg (fun x ↦ phaseTypeSignDistance (F x) ^ 2) ≤ 110 * eta ^ 2 := by
  let Fbar : alpha → ℝ := orbitwiseParityRound tau F 1
  have htail : Probability.avg (fun x ↦ phaseTypeOuterOddIndicator (Fbar x)) ≤
      25 / 2 * eta ^ 2 :=
    avg_outerOddIndicator_le tau sigma F G eta heta hboundF hboundG
      hsigmaInvolutive hsigmaFree hantisymmetricG hSum hF hG
  have herror : Probability.avg (fun x ↦ (F x - Fbar x) ^ 2) ≤ 4 * eta ^ 2 := by
    rw [avg_sq_sub_orbitwiseParityRound_eq]
    exact hF
  have hpointwise : ∀ x, phaseTypeSignDistance (F x) ^ 2 ≤
      2 * (F x - Fbar x) ^ 2 + 8 * phaseTypeOuterOddIndicator (Fbar x) := by
    intro x
    exact phaseTypeSignDistance_sq_le_roundingError_add_outerOddIndicator
      (orbitwiseParityRound_one_value_cases tau F hboundF x)
  have havg := Probability.avg_le_avg hpointwise
  rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left] at havg
  nlinarith [sq_nonneg eta]

/-- Phase-type lemma, odd-phase conclusion for both summands: under the hypotheses of
`avg_sq_phaseTypeSignDistance_le_of_odd_phase`, with both `F` and `G` odd under fixed-point-free
involutions, both `F` and `G` have mean-square distance at most `110 eta^2` from `{-1, 1}`. -/
theorem phaseType_odd_phase_conclusions
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    [Nonempty alpha] [Nonempty beta]
    (tau : alpha ≃ alpha) (sigma : beta ≃ beta)
    (F : alpha → ℝ) (G : beta → ℝ) (eta : ℝ) (heta : 0 ≤ eta)
    (hboundF : ∀ x, |F x| ≤ 4) (hboundG : ∀ y, |G y| ≤ 4)
    (htauInvolutive : ∀ x, tau (tau x) = x) (htauFree : ∀ x, tau x ≠ x)
    (hsigmaInvolutive : ∀ y, sigma (sigma y) = y)
    (hsigmaFree : ∀ y, sigma y ≠ y)
    (hantisymmetricF : ∀ x, F (tau x) = -F x)
    (hantisymmetricG : ∀ y, G (sigma y) = -G y)
    (hSum : Probability.avg (fun pair : alpha × beta ↦
      phaseTypeTritDistance (F pair.1 + G pair.2) ^ 2) ≤ eta ^ 2)
    (hF : Probability.avg (fun x ↦ parityLatticeDistance 1 (F x) ^ 2) ≤
      4 * eta ^ 2)
    (hG : Probability.avg (fun y ↦ parityLatticeDistance 1 (G y) ^ 2) ≤
      4 * eta ^ 2) :
    Probability.avg (fun x ↦ phaseTypeSignDistance (F x) ^ 2) ≤ 110 * eta ^ 2 ∧
      Probability.avg (fun y ↦ phaseTypeSignDistance (G y) ^ 2) ≤ 110 * eta ^ 2 := by
  have hfirst := avg_sq_phaseTypeSignDistance_le_of_odd_phase
    tau sigma F G eta heta hboundF hboundG hsigmaInvolutive hsigmaFree
      hantisymmetricG hSum hF hG
  have hSumComm : Probability.avg (fun pair : beta × alpha ↦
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
  have hsecond := avg_sq_phaseTypeSignDistance_le_of_odd_phase
    sigma tau G F eta heta hboundG hboundF htauInvolutive htauFree
      hantisymmetricF hSumComm hG hF
  exact ⟨hfirst, hsecond⟩

end
end Grassmann.BilinearForms
