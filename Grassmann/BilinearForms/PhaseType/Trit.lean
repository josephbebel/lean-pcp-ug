import Grassmann.BilinearForms.PhaseType.OrbitRounding

/-!
# The trit alphabet in the phase-type lemma

This file introduces the trit alphabet `{-2, 0, 2}` (`phaseTypeTritSet`) and the distance to it,
and relates it to the even parity lattice `2 * ℤ`. It proves the two-unit gap from an even integer
outside `{-2, 0, 2}` to the alphabet, and the resulting pointwise bound
`four_mul_roundedSumFailureIndicator_le_errorSum_sq` on the failure indicator of a sum of
orbitwise-rounded values, which is used in both the odd-phase and the even-phase step of
`phaseTypeLemma`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The trit alphabet `{-2, 0, 2}`: the possible values of a difference of two signs, and the
target alphabet for sums of two ruling derivatives in `phaseTypeLemma`. -/
def phaseTypeTritSet : Set ℝ :=
  {-2, 0, 2}

/-- Distance to the trit alphabet `{-2, 0, 2}`. -/
def phaseTypeTritDistance (r : ℝ) : ℝ :=
  Metric.infDist r phaseTypeTritSet

/-- The trit alphabet is nonempty. -/
theorem phaseTypeTritSet_nonempty : phaseTypeTritSet.Nonempty := by
  exact ⟨0, by simp [phaseTypeTritSet]⟩

/-- Every trit value is an even integer. -/
theorem phaseTypeTritSet_subset_parityLattice_zero :
    phaseTypeTritSet ⊆ parityLattice 0 := by
  intro r hr
  simp only [phaseTypeTritSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨-1, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨1, by norm_num⟩

/-- Distance to the even lattice is at most distance to the trit alphabet. -/
theorem parityLatticeDistance_zero_le_phaseTypeTritDistance (r : ℝ) :
    parityLatticeDistance 0 r ≤ phaseTypeTritDistance r := by
  unfold parityLatticeDistance phaseTypeTritDistance
  exact Metric.infDist_le_infDist_of_subset
    phaseTypeTritSet_subset_parityLattice_zero phaseTypeTritSet_nonempty

/-- The squared even-lattice error is at most the squared trit-alphabet error. -/
theorem parityLatticeDistance_zero_sq_le_phaseTypeTritDistance_sq (r : ℝ) :
    parityLatticeDistance 0 r ^ 2 ≤ phaseTypeTritDistance r ^ 2 := by
  have hle := parityLatticeDistance_zero_le_phaseTypeTritDistance r
  have heven : 0 ≤ parityLatticeDistance 0 r := Metric.infDist_nonneg
  have htrit : 0 ≤ phaseTypeTritDistance r := Metric.infDist_nonneg
  nlinarith

/-- The mean squared distance of `F x + G y` to the even lattice is at most its mean squared
distance to `{-2, 0, 2}`. -/
theorem avg_sq_parityLatticeDistance_zero_le_of_avg_sq_phaseTypeTritDistance_le
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    (F : alpha → ℝ) (G : beta → ℝ) (eta : ℝ)
    (hSum : Probability.avg (fun pair : alpha × beta ↦
      phaseTypeTritDistance (F pair.1 + G pair.2) ^ 2) ≤ eta ^ 2) :
    Probability.avg (fun pair : alpha × beta ↦
      parityLatticeDistance 0 (F pair.1 + G pair.2) ^ 2) ≤ eta ^ 2 := by
  let evenError : alpha × beta → ℝ := fun pair ↦
    parityLatticeDistance 0 (F pair.1 + G pair.2) ^ 2
  let tritError : alpha × beta → ℝ := fun pair ↦
    phaseTypeTritDistance (F pair.1 + G pair.2) ^ 2
  change Probability.avg evenError ≤ eta ^ 2
  change Probability.avg tritError ≤ eta ^ 2 at hSum
  calc
    Probability.avg evenError ≤ Probability.avg tritError := by
      apply Probability.avg_le_avg
      intro pair
      exact parityLatticeDistance_zero_sq_le_phaseTypeTritDistance_sq
        (F pair.1 + G pair.2)
    _ ≤ eta ^ 2 := hSum

/-- Steps 1 and 2 of `phaseTypeLemma`: if `F` and `G` are antisymmetric under involutions and the
mean squared distance from `F x + G y` to `{-2, 0, 2}` is at most `eta ^ 2`, with
`0 ≤ eta ≤ 1 / 20`, then for some phase `theta` both `F` and `G` have mean squared distance at most
`4 * eta ^ 2` from `theta + 2 * ℤ`. -/
theorem exists_commonParityPhase_of_antisymmetric_trit_sum_close
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    [Nonempty alpha] [Nonempty beta]
    (tau : alpha ≃ alpha) (sigma : beta ≃ beta)
    (F : alpha → ℝ) (G : beta → ℝ) (eta : ℝ)
    (heta : 0 ≤ eta) (hetaSmall : eta ≤ 1 / 20)
    (hantisymmetricF : ∀ x, F (tau x) = -F x)
    (hantisymmetricG : ∀ y, G (sigma y) = -G y)
    (hSum : Probability.avg (fun pair : alpha × beta ↦
      phaseTypeTritDistance (F pair.1 + G pair.2) ^ 2) ≤ eta ^ 2) :
    ∃ theta : F2,
      Probability.avg (fun x ↦ parityLatticeDistance theta (F x) ^ 2) ≤ 4 * eta ^ 2 ∧
      Probability.avg (fun y ↦ parityLatticeDistance theta (G y) ^ 2) ≤ 4 * eta ^ 2 := by
  apply exists_commonParityPhase_of_antisymmetric_independent_sum_close
    tau sigma F G eta heta hetaSmall hantisymmetricF hantisymmetricG
  exact avg_sq_parityLatticeDistance_zero_le_of_avg_sq_phaseTypeTritDistance_le
    F G eta hSum

/-- An even integer outside `{-2, 0, 2}` is at distance at least two from every trit. -/
theorem two_le_dist_of_mem_parityLattice_zero_of_not_mem_phaseTypeTritSet
    {r y : ℝ} (hre : r ∈ parityLattice 0) (hrnot : r ∉ phaseTypeTritSet)
    (hy : y ∈ phaseTypeTritSet) :
    2 ≤ dist r y := by
  obtain ⟨k, hk⟩ := hre
  simp only [phaseTypeTritSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  have hkNot : k ≠ -1 ∧ k ≠ 0 ∧ k ≠ 1 := by
    constructor
    · intro h
      apply hrnot
      left
      rw [hk, h]
      norm_num
    constructor
    · intro h
      apply hrnot
      right
      left
      rw [hk, h]
      norm_num
    · intro h
      apply hrnot
      right
      right
      rw [hk, h]
      norm_num
  rw [Real.dist_eq, hk]
  simp only [phaseBitReal_zero, zero_add]
  rcases hy with rfl | rfl | rfl
  · have hkCases : k ≤ -2 ∨ 0 ≤ k := by omega
    rcases hkCases with hle | hge
    · rw [abs_of_nonpos]
      · exact_mod_cast (show (2 : ℤ) ≤ -(2 * k - -2) by omega)
      · exact_mod_cast (show 2 * k - (-2 : ℤ) ≤ 0 by omega)
    · rw [abs_of_nonneg]
      · exact_mod_cast (show (2 : ℤ) ≤ 2 * k - -2 by omega)
      · exact_mod_cast (show (0 : ℤ) ≤ 2 * k - -2 by omega)
  · have hkCases : k ≤ -1 ∨ 1 ≤ k := by omega
    rcases hkCases with hle | hge
    · rw [abs_of_nonpos]
      · exact_mod_cast (show (2 : ℤ) ≤ -(2 * k - 0) by omega)
      · exact_mod_cast (show 2 * k - (0 : ℤ) ≤ 0 by omega)
    · rw [abs_of_nonneg]
      · exact_mod_cast (show (2 : ℤ) ≤ 2 * k - 0 by omega)
      · exact_mod_cast (show (0 : ℤ) ≤ 2 * k - 0 by omega)
  · have hkCases : k ≤ 0 ∨ 2 ≤ k := by omega
    rcases hkCases with hle | hge
    · rw [abs_of_nonpos]
      · exact_mod_cast (show (2 : ℤ) ≤ -(2 * k - 2) by omega)
      · exact_mod_cast (show 2 * k - (2 : ℤ) ≤ 0 by omega)
    · rw [abs_of_nonneg]
      · exact_mod_cast (show (2 : ℤ) ≤ 2 * k - 2 by omega)
      · exact_mod_cast (show (0 : ℤ) ≤ 2 * k - 2 by omega)

/-- The discrete two-unit gap from an invalid even integer to the trit alphabet. -/
theorem two_le_phaseTypeTritDistance_of_mem_parityLattice_zero_of_not_mem
    {r : ℝ} (hre : r ∈ parityLattice 0) (hrnot : r ∉ phaseTypeTritSet) :
    2 ≤ phaseTypeTritDistance r := by
  unfold phaseTypeTritDistance
  rw [Metric.le_infDist phaseTypeTritSet_nonempty]
  intro y hy
  exact two_le_dist_of_mem_parityLattice_zero_of_not_mem_phaseTypeTritSet hre hrnot hy

/-- Indicator of leaving the trit alphabet. -/
noncomputable def phaseTypeTritFailureIndicator (r : ℝ) : ℝ := by
  classical
  exact if r ∈ phaseTypeTritSet then 0 else 1

/-- For an even integer, four times the failure indicator is bounded by squared distance
to the trit alphabet. -/
theorem four_mul_phaseTypeTritFailureIndicator_le_sq
    {r : ℝ} (hre : r ∈ parityLattice 0) :
    4 * phaseTypeTritFailureIndicator r ≤ phaseTypeTritDistance r ^ 2 := by
  by_cases hr : r ∈ phaseTypeTritSet
  · simp [phaseTypeTritFailureIndicator, hr]
    exact sq_nonneg _
  · simp only [phaseTypeTritFailureIndicator, hr, ite_false, mul_one]
    have hgap := two_le_phaseTypeTritDistance_of_mem_parityLattice_zero_of_not_mem hre hr
    have hnonneg : 0 ≤ phaseTypeTritDistance r := Metric.infDist_nonneg
    nlinarith

/-- Orbitwise rounding of `F` and `G` to the same parity lattice `theta + 2 * ℤ` gives values whose
sum is an even integer. -/
theorem add_orbitwiseParityRound_mem_parityLattice_zero
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    (tau : alpha ≃ alpha) (sigma : beta ≃ beta)
    (F : alpha → ℝ) (G : beta → ℝ) (theta : F2) (x : alpha) (y : beta) :
    orbitwiseParityRound tau F theta x + orbitwiseParityRound sigma G theta y ∈
      parityLattice 0 := by
  have hadd := add_mem_parityLattice
    (orbitwiseParityRound_mem tau F theta x)
    (orbitwiseParityRound_mem sigma G theta y)
  have htheta : theta + theta = 0 := f2_add_self theta
  rw [htheta] at hadd
  exact hadd

/-- Perturbing both summands changes trit distance by at most the sum of the two
perturbations. -/
theorem phaseTypeTritDistance_add_le_add_errors
    (a b a' b' : ℝ) :
    phaseTypeTritDistance (a' + b') ≤
      phaseTypeTritDistance (a + b) + |a - a'| + |b - b'| := by
  have hdist : dist (a' + b') (a + b) ≤ |a - a'| + |b - b'| := by
    rw [Real.dist_eq]
    have hrewrite : a' + b' - (a + b) = -(a - a') + -(b - b') := by ring
    rw [hrewrite]
    calc
      |-(a - a') + -(b - b')| ≤ |-(a - a')| + |-(b - b')| := abs_add_le _ _
      _ = |a - a'| + |b - b'| := by rw [abs_neg, abs_neg]
  unfold phaseTypeTritDistance
  calc
    Metric.infDist (a' + b') phaseTypeTritSet ≤
        Metric.infDist (a + b) phaseTypeTritSet + dist (a' + b') (a + b) :=
      Metric.infDist_le_infDist_add_dist
    _ ≤ Metric.infDist (a + b) phaseTypeTritSet + |a - a'| + |b - b'| := by
      linarith

/-- Pointwise bad-sum estimate: four times the indicator that the sum of the rounded values of `F`
and `G` leaves `{-2, 0, 2}` is at most the square of the trit distance of `F x + G y` plus the two
rounding errors. -/
theorem four_mul_roundedSumFailureIndicator_le_errorSum_sq
    {alpha beta : Type*} [Fintype alpha] [Fintype beta]
    (tau : alpha ≃ alpha) (sigma : beta ≃ beta)
    (F : alpha → ℝ) (G : beta → ℝ) (theta : F2) (x : alpha) (y : beta) :
    4 * phaseTypeTritFailureIndicator
        (orbitwiseParityRound tau F theta x + orbitwiseParityRound sigma G theta y) ≤
      (phaseTypeTritDistance (F x + G y) +
        |F x - orbitwiseParityRound tau F theta x| +
        |G y - orbitwiseParityRound sigma G theta y|) ^ 2 := by
  let roundedSum :=
    orbitwiseParityRound tau F theta x + orbitwiseParityRound sigma G theta y
  let errorSum := phaseTypeTritDistance (F x + G y) +
    |F x - orbitwiseParityRound tau F theta x| +
    |G y - orbitwiseParityRound sigma G theta y|
  have heven : roundedSum ∈ parityLattice 0 :=
    add_orbitwiseParityRound_mem_parityLattice_zero tau sigma F G theta x y
  have hfailure : 4 * phaseTypeTritFailureIndicator roundedSum ≤
      phaseTypeTritDistance roundedSum ^ 2 :=
    four_mul_phaseTypeTritFailureIndicator_le_sq heven
  have hdistance : phaseTypeTritDistance roundedSum ≤ errorSum := by
    exact phaseTypeTritDistance_add_le_add_errors
      (F x) (G y) (orbitwiseParityRound tau F theta x)
        (orbitwiseParityRound sigma G theta y)
  have hdistanceNonneg : 0 ≤ phaseTypeTritDistance roundedSum := Metric.infDist_nonneg
  have herrorNonneg : 0 ≤ errorSum := by
    dsimp [errorSum]
    exact add_nonneg
      (add_nonneg Metric.infDist_nonneg (abs_nonneg _)) (abs_nonneg _)
  exact le_trans hfailure (by nlinarith)

end
end Grassmann.BilinearForms
