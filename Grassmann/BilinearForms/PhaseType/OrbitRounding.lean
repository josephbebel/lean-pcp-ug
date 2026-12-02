import Mathlib.Data.Fintype.EquivFin
import Grassmann.BilinearForms.PhaseType.Extraction

/-!
# Orbitwise parity-lattice rounding

This file is Step 3 of the phase-type lemma (`phaseTypeLemma`): rounding an antisymmetric function
`F` (with `F ∘ tau = -F`) to a parity lattice `theta + 2 * ℤ` so that the rounded function is again
antisymmetric (`orbitwiseParityRound`). A negative value is rounded to its nearest lattice point,
a positive value `r` to minus the rounding of `-r`, and on a two-cycle where `F` vanishes the two
points receive opposite nearest lattice points. Ties are thus resolved toward the origin; in
particular, odd-lattice rounding sends `-4` and `4` to `-3` and `3`, not to `-5` and `5`. The
rounding error equals the distance to the lattice pointwise, and for `|F| ≤ 4` the rounded values
lie in `{-3, -1, 1, 3}` (odd phase) or `{-4, -2, 0, 2, 4}` (even phase).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- A canonical nearest point of the parity lattice.  At a tie it chooses the larger
lattice point; orbitwise rounding below only applies this function to nonpositive inputs. -/
def nearestParityLatticePoint (theta : F2) (r : ℝ) : ℝ :=
  phaseBitReal theta +
    2 * (round ((r - phaseBitReal theta) / 2) : ℝ)

/-- The canonical nearest point belongs to its parity lattice. -/
theorem nearestParityLatticePoint_mem (theta : F2) (r : ℝ) :
    nearestParityLatticePoint theta r ∈ parityLattice theta := by
  exact ⟨round ((r - phaseBitReal theta) / 2), rfl⟩

/-- `nearestParityLatticePoint theta r` is a nearest point of the parity lattice to `r`. -/
theorem dist_nearestParityLatticePoint_le_dist_of_mem
    (theta : F2) (r : ℝ) {y : ℝ} (hy : y ∈ parityLattice theta) :
    dist r (nearestParityLatticePoint theta r) ≤ dist r y := by
  obtain ⟨k, rfl⟩ := hy
  have hround := round_le ((r - phaseBitReal theta) / 2) k
  rw [Real.dist_eq, Real.dist_eq]
  unfold nearestParityLatticePoint
  have hleft : r - (phaseBitReal theta +
      2 * (round ((r - phaseBitReal theta) / 2) : ℝ)) =
      2 * ((r - phaseBitReal theta) / 2 -
        (round ((r - phaseBitReal theta) / 2) : ℝ)) := by
    ring
  have hright : r - (phaseBitReal theta + 2 * (k : ℝ)) =
      2 * ((r - phaseBitReal theta) / 2 - (k : ℝ)) := by
    ring
  rw [hleft, hright, abs_mul, abs_mul]
  norm_num
  exact hround

/-- The canonical rounded point realizes the infimum distance to the parity lattice. -/
theorem dist_nearestParityLatticePoint_eq (theta : F2) (r : ℝ) :
    dist r (nearestParityLatticePoint theta r) = parityLatticeDistance theta r := by
  unfold parityLatticeDistance
  apply le_antisymm
  · rw [Metric.le_infDist (parityLattice_nonempty theta)]
    intro y hy
    exact dist_nearestParityLatticePoint_le_dist_of_mem theta r hy
  · exact Metric.infDist_le_dist_of_mem (nearestParityLatticePoint_mem theta r)

/-- Parity lattices are invariant under negation. -/
theorem neg_mem_parityLattice {theta : F2} {r : ℝ}
    (hr : r ∈ parityLattice theta) : -r ∈ parityLattice theta := by
  obtain ⟨k, hk⟩ := hr
  rcases f2_eq_zero_or_one theta with rfl | rfl
  · refine ⟨-k, ?_⟩
    rw [hk]
    simp
  · refine ⟨-k - 1, ?_⟩
    rw [hk]
    simp
    ring

/-- Negating a point preserves its distance to either parity lattice. -/
theorem parityLatticeDistance_neg (theta : F2) (r : ℝ) :
    parityLatticeDistance theta (-r) = parityLatticeDistance theta r := by
  have hneg : Isometry (fun x : ℝ ↦ -x) := by
    apply Isometry.of_dist_eq
    intro x y
    simp [Real.dist_eq]
  have himage : (fun x : ℝ ↦ -x) '' parityLattice theta = parityLattice theta := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact neg_mem_parityLattice hx
    · intro x hx
      exact ⟨-x, neg_mem_parityLattice hx, by simp⟩
  unfold parityLatticeDistance
  calc
    Metric.infDist (-r) (parityLattice theta) =
        Metric.infDist (-r) ((fun x : ℝ ↦ -x) '' parityLattice theta) := by
      rw [himage]
    _ = Metric.infDist r (parityLattice theta) := Metric.infDist_image hneg

/-- On the interval `[-4, 0]`, even-lattice nearest rounding stays in `[-4, 0]`. -/
theorem nearestParityLatticePoint_zero_mem_Icc_of_nonpositive
    {r : ℝ} (hlower : -4 ≤ r) (hupper : r ≤ 0) :
    nearestParityLatticePoint 0 r ∈ Set.Icc (-4 : ℝ) 0 := by
  let k : ℤ := round (r / 2)
  have hkLowerReal : (-5 : ℝ) / 2 < (k : ℝ) := by
    dsimp [k]
    have hround := sub_half_lt_round (r / 2)
    linarith
  have hkUpperReal : (k : ℝ) ≤ 1 / 2 := by
    dsimp [k]
    have hround := round_le_add_half (r / 2)
    linarith
  have hkLower : (-2 : ℤ) ≤ k := by
    have hkReal : (-3 : ℝ) < (k : ℝ) := by linarith
    have hkInt : (-3 : ℤ) < k := by exact_mod_cast hkReal
    omega
  have hkUpper : k ≤ 0 := by
    have hkInt : k < (1 : ℤ) := by
      exact_mod_cast (show (k : ℝ) < 1 by linarith)
    omega
  have hkBounds : -4 ≤ 2 * (k : ℝ) ∧ 2 * (k : ℝ) ≤ 0 := by
    constructor
    · exact_mod_cast (show (-4 : ℤ) ≤ 2 * k by omega)
    · exact_mod_cast (show 2 * k ≤ (0 : ℤ) by omega)
  simpa [Set.mem_Icc, nearestParityLatticePoint, k] using hkBounds

/-- On the interval `[-4, 0]`, odd-lattice nearest rounding stays in `[-3, 1]`.  The
lower endpoint is the tie-sensitive fact that excludes `-5`. -/
theorem nearestParityLatticePoint_one_mem_Icc_of_nonpositive
    {r : ℝ} (hlower : -4 ≤ r) (hupper : r ≤ 0) :
    nearestParityLatticePoint 1 r ∈ Set.Icc (-3 : ℝ) 1 := by
  let k : ℤ := round ((r - 1) / 2)
  have hkLowerReal : (-3 : ℝ) < (k : ℝ) := by
    dsimp [k]
    have hround := sub_half_lt_round ((r - 1) / 2)
    linarith
  have hkUpperReal : (k : ℝ) ≤ 0 := by
    dsimp [k]
    have hround := round_le_add_half ((r - 1) / 2)
    linarith
  have hkLower : (-2 : ℤ) ≤ k := by
    have hkInt : (-3 : ℤ) < k := by exact_mod_cast hkLowerReal
    omega
  have hkUpper : k ≤ 0 := by exact_mod_cast hkUpperReal
  change -3 ≤ 1 + 2 * (k : ℝ) ∧ 1 + 2 * (k : ℝ) ≤ 1
  constructor
  · exact_mod_cast (show (-3 : ℤ) ≤ 1 + 2 * k by omega)
  · exact_mod_cast (show 1 + 2 * k ≤ (1 : ℤ) by omega)

/-- Canonical rounding of any nonpositive input of absolute value at most four has
absolute value at most four. -/
theorem abs_nearestParityLatticePoint_le_four_of_nonpositive
    (theta : F2) {r : ℝ} (hlower : -4 ≤ r) (hupper : r ≤ 0) :
    |nearestParityLatticePoint theta r| ≤ 4 := by
  rcases f2_eq_zero_or_one theta with rfl | rfl
  · have hrange := nearestParityLatticePoint_zero_mem_Icc_of_nonpositive hlower hupper
    rw [abs_le]
    exact ⟨by linarith [hrange.1], by linarith [hrange.2]⟩
  · have hrange := nearestParityLatticePoint_one_mem_Icc_of_nonpositive hlower hupper
    rw [abs_le]
    exact ⟨by linarith [hrange.1], by linarith [hrange.2]⟩

/-- Odd canonical rounding of a nonpositive input in `[-4, 0]` has absolute value at most
three. -/
theorem abs_nearestParityLatticePoint_one_le_three_of_nonpositive
    {r : ℝ} (hlower : -4 ≤ r) (hupper : r ≤ 0) :
    |nearestParityLatticePoint 1 r| ≤ 3 := by
  have hrange := nearestParityLatticePoint_one_mem_Icc_of_nonpositive hlower hupper
  rw [abs_le]
  exact ⟨hrange.1, by linarith [hrange.2]⟩

/-- Orbitwise parity rounding with respect to a linear order on the domain: negative values of `F`
are rounded to their nearest lattice point, a positive value `r` to minus the rounding of `-r`, and
a zero value at `x` to the rounding of `0` or its negative according as `x < tau x` or not. The
order only matters on two-cycles where `F` vanishes, where it gives the two points opposite nearest
lattice points. -/
def orbitwiseParityRoundWithOrder {X : Type*} [LinearOrder X]
    (tau : X ≃ X) (F : X → ℝ) (theta : F2) (x : X) : ℝ :=
  if F x < 0 then
    nearestParityLatticePoint theta (F x)
  else if 0 < F x then
    -nearestParityLatticePoint theta (-F x)
  else if x < tau x then
    nearestParityLatticePoint theta 0
  else
    -nearestParityLatticePoint theta 0

/-- The canonical linear order obtained by identifying a finite type with a finite ordinal. -/
@[implicit_reducible] noncomputable def finiteTypeLinearOrder
    (X : Type*) [Fintype X] : LinearOrder X :=
  LinearOrder.lift' (Fintype.equivFin X) (Fintype.equivFin X).injective

/-- Orbitwise parity rounding (`orbitwiseParityRoundWithOrder`) using the linear order
`finiteTypeLinearOrder` of the finite domain. -/
noncomputable def orbitwiseParityRound {X : Type*} [Fintype X]
    (tau : X ≃ X) (F : X → ℝ) (theta : F2) (x : X) : ℝ := by
  letI := finiteTypeLinearOrder X
  exact orbitwiseParityRoundWithOrder tau F theta x

/-- Ordered orbitwise rounding lands in the selected parity lattice. -/
theorem orbitwiseParityRoundWithOrder_mem {X : Type*} [LinearOrder X]
    (tau : X ≃ X) (F : X → ℝ) (theta : F2) (x : X) :
    orbitwiseParityRoundWithOrder tau F theta x ∈ parityLattice theta := by
  unfold orbitwiseParityRoundWithOrder
  split_ifs
  · exact nearestParityLatticePoint_mem theta (F x)
  · exact neg_mem_parityLattice (nearestParityLatticePoint_mem theta (-F x))
  · exact nearestParityLatticePoint_mem theta 0
  · exact neg_mem_parityLattice (nearestParityLatticePoint_mem theta 0)

/-- Ordered orbitwise rounding realizes the exact parity-lattice distance pointwise. -/
theorem dist_orbitwiseParityRoundWithOrder_eq {X : Type*} [LinearOrder X]
    (tau : X ≃ X) (F : X → ℝ) (theta : F2) (x : X) :
    dist (F x) (orbitwiseParityRoundWithOrder tau F theta x) =
      parityLatticeDistance theta (F x) := by
  unfold orbitwiseParityRoundWithOrder
  split_ifs with hneg hpos horder
  · exact dist_nearestParityLatticePoint_eq theta (F x)
  · have hdist : dist (F x) (-nearestParityLatticePoint theta (-F x)) =
        dist (-F x) (nearestParityLatticePoint theta (-F x)) := by
      rw [Real.dist_eq, Real.dist_eq, sub_neg_eq_add]
      have heq : -F x - nearestParityLatticePoint theta (-F x) =
          -(F x + nearestParityLatticePoint theta (-F x)) := by ring
      rw [heq, abs_neg]
    rw [hdist, dist_nearestParityLatticePoint_eq]
    exact parityLatticeDistance_neg theta (F x)
  · have hxZero : F x = 0 := by linarith
    rw [hxZero, dist_nearestParityLatticePoint_eq]
  · have hxZero : F x = 0 := by linarith
    rw [hxZero]
    have hdist : dist 0 (-nearestParityLatticePoint theta 0) =
        dist 0 (nearestParityLatticePoint theta 0) := by
      simp [Real.dist_eq]
    rw [hdist, dist_nearestParityLatticePoint_eq]

/-- Ordered orbitwise rounding is exactly antisymmetric when `tau` is a fixed-point-free
involution and `F` is antisymmetric. -/
theorem orbitwiseParityRoundWithOrder_antisymmetric
    {X : Type*} [LinearOrder X]
    (tau : X ≃ X) (F : X → ℝ) (theta : F2)
    (htau : ∀ x, tau (tau x) = x) (hfree : ∀ x, tau x ≠ x)
    (hantisymmetric : ∀ x, F (tau x) = -F x) (x : X) :
    orbitwiseParityRoundWithOrder tau F theta (tau x) =
      -orbitwiseParityRoundWithOrder tau F theta x := by
  unfold orbitwiseParityRoundWithOrder
  rw [hantisymmetric, htau]
  by_cases hneg : F x < 0
  · have hpos : 0 < -F x := by linarith
    have hnotNeg : ¬ -F x < 0 := by linarith
    simp [hneg, hpos, hnotNeg]
  · by_cases hpos : 0 < F x
    · have hneg' : -F x < 0 := by linarith
      simp [hneg, hpos, hneg']
    · have hxZero : F x = 0 := by linarith
      have hne : tau x ≠ x := hfree x
      rw [hxZero]
      simp only [neg_zero, lt_self_iff_false, ite_false]
      by_cases horder : x < tau x
      · have hnotReverse : ¬ tau x < x := not_lt_of_ge horder.le
        simp [horder, hnotReverse]
      · have hreverse : tau x < x := lt_of_le_of_ne (le_of_not_gt horder) hne
        simp [horder, hreverse]

/-- The orbitwise rounding lands in the parity lattice. -/
theorem orbitwiseParityRound_mem {X : Type*} [Fintype X]
    (tau : X ≃ X) (F : X → ℝ) (theta : F2) (x : X) :
    orbitwiseParityRound tau F theta x ∈ parityLattice theta := by
  classical
  let := finiteTypeLinearOrder X
  exact orbitwiseParityRoundWithOrder_mem tau F theta x

/-- The orbitwise rounding realizes exact parity-lattice distance. -/
theorem dist_orbitwiseParityRound_eq {X : Type*} [Fintype X]
    (tau : X ≃ X) (F : X → ℝ) (theta : F2) (x : X) :
    dist (F x) (orbitwiseParityRound tau F theta x) =
      parityLatticeDistance theta (F x) := by
  classical
  let := finiteTypeLinearOrder X
  exact dist_orbitwiseParityRoundWithOrder_eq tau F theta x

/-- The orbitwise rounding preserves antisymmetry exactly. -/
theorem orbitwiseParityRound_antisymmetric {X : Type*} [Fintype X]
    (tau : X ≃ X) (F : X → ℝ) (theta : F2)
    (htau : ∀ x, tau (tau x) = x) (hfree : ∀ x, tau x ≠ x)
    (hantisymmetric : ∀ x, F (tau x) = -F x) (x : X) :
    orbitwiseParityRound tau F theta (tau x) =
      -orbitwiseParityRound tau F theta x := by
  classical
  let := finiteTypeLinearOrder X
  exact orbitwiseParityRoundWithOrder_antisymmetric
    tau F theta htau hfree hantisymmetric x

/-- Under the hypothesis `|F| ≤ 4`, orbitwise rounding also has absolute value at
most four. -/
theorem abs_orbitwiseParityRound_le_four {X : Type*} [Fintype X]
    (tau : X ≃ X) (F : X → ℝ) (theta : F2)
    (hbound : ∀ x, |F x| ≤ 4) (x : X) :
    |orbitwiseParityRound tau F theta x| ≤ 4 := by
  classical
  let := finiteTypeLinearOrder X
  unfold orbitwiseParityRound orbitwiseParityRoundWithOrder
  split_ifs with hneg hpos horder
  · apply abs_nearestParityLatticePoint_le_four_of_nonpositive theta
    · have hb := hbound x
      rw [abs_le] at hb
      exact hb.1
    · exact hneg.le
  · rw [abs_neg]
    apply abs_nearestParityLatticePoint_le_four_of_nonpositive theta
    · have hb := hbound x
      rw [abs_le] at hb
      linarith [hb.2]
    · linarith
  · apply abs_nearestParityLatticePoint_le_four_of_nonpositive theta <;> norm_num
  · rw [abs_neg]
    apply abs_nearestParityLatticePoint_le_four_of_nonpositive theta <;> norm_num

/-- In the odd phase, bounded orbitwise rounding has absolute value at most three. -/
theorem abs_orbitwiseParityRound_one_le_three {X : Type*} [Fintype X]
    (tau : X ≃ X) (F : X → ℝ) (hbound : ∀ x, |F x| ≤ 4) (x : X) :
    |orbitwiseParityRound tau F 1 x| ≤ 3 := by
  classical
  let := finiteTypeLinearOrder X
  unfold orbitwiseParityRound orbitwiseParityRoundWithOrder
  split_ifs with hneg hpos horder
  · apply abs_nearestParityLatticePoint_one_le_three_of_nonpositive
    · have hb := hbound x
      rw [abs_le] at hb
      exact hb.1
    · exact hneg.le
  · rw [abs_neg]
    apply abs_nearestParityLatticePoint_one_le_three_of_nonpositive
    · have hb := hbound x
      rw [abs_le] at hb
      linarith [hb.2]
    · linarith
  · apply abs_nearestParityLatticePoint_one_le_three_of_nonpositive <;> norm_num
  · rw [abs_neg]
    apply abs_nearestParityLatticePoint_one_le_three_of_nonpositive <;> norm_num

/-- A point in the odd parity lattice with absolute value at most three is one of the four
odd values used in the phase-type lemma. -/
theorem eq_neg_three_or_neg_one_or_one_or_three_of_mem_parityLattice_one
    {r : ℝ} (hr : r ∈ parityLattice 1) (hbound : |r| ≤ 3) :
    r = -3 ∨ r = -1 ∨ r = 1 ∨ r = 3 := by
  obtain ⟨k, hk⟩ := hr
  have hrange : -3 ≤ r ∧ r ≤ 3 := (abs_le.mp hbound)
  have hkLowerReal : (-2 : ℝ) ≤ (k : ℝ) := by
    rw [hk] at hrange
    simp at hrange
    linarith
  have hkUpperReal : (k : ℝ) ≤ 1 := by
    rw [hk] at hrange
    simp at hrange
    linarith
  have hkLower : (-2 : ℤ) ≤ k := by exact_mod_cast hkLowerReal
  have hkUpper : k ≤ 1 := by exact_mod_cast hkUpperReal
  interval_cases k <;> norm_num at hk ⊢ <;> simp [hk]

/-- A point in the even parity lattice with absolute value at most four is one of the five
even values used in the phase-type lemma. -/
theorem eq_neg_four_or_neg_two_or_zero_or_two_or_four_of_mem_parityLattice_zero
    {r : ℝ} (hr : r ∈ parityLattice 0) (hbound : |r| ≤ 4) :
    r = -4 ∨ r = -2 ∨ r = 0 ∨ r = 2 ∨ r = 4 := by
  obtain ⟨k, hk⟩ := hr
  have hrange : -4 ≤ r ∧ r ≤ 4 := abs_le.mp hbound
  have hkLowerReal : (-2 : ℝ) ≤ (k : ℝ) := by
    rw [hk] at hrange
    simp at hrange
    linarith
  have hkUpperReal : (k : ℝ) ≤ 2 := by
    rw [hk] at hrange
    simp at hrange
    linarith
  have hkLower : (-2 : ℤ) ≤ k := by exact_mod_cast hkLowerReal
  have hkUpper : k ≤ 2 := by exact_mod_cast hkUpperReal
  interval_cases k <;> norm_num at hk ⊢ <;> simp [hk]

/-- If `|F| ≤ 4`, the odd orbitwise rounding of `F` takes one of the values `-3`, `-1`, `1`, `3`
(the values used in Step 4 of `phaseTypeLemma`). -/
theorem orbitwiseParityRound_one_value_cases {X : Type*} [Fintype X]
    (tau : X ≃ X) (F : X → ℝ) (hbound : ∀ x, |F x| ≤ 4) (x : X) :
    orbitwiseParityRound tau F 1 x = -3 ∨
      orbitwiseParityRound tau F 1 x = -1 ∨
      orbitwiseParityRound tau F 1 x = 1 ∨
      orbitwiseParityRound tau F 1 x = 3 := by
  exact eq_neg_three_or_neg_one_or_one_or_three_of_mem_parityLattice_one
    (orbitwiseParityRound_mem tau F 1 x)
    (abs_orbitwiseParityRound_one_le_three tau F hbound x)

/-- If `|F| ≤ 4`, the even orbitwise rounding of `F` takes one of the values `-4`, `-2`, `0`, `2`,
`4`. -/
theorem orbitwiseParityRound_zero_value_cases {X : Type*} [Fintype X]
    (tau : X ≃ X) (F : X → ℝ) (hbound : ∀ x, |F x| ≤ 4) (x : X) :
    orbitwiseParityRound tau F 0 x = -4 ∨
      orbitwiseParityRound tau F 0 x = -2 ∨
      orbitwiseParityRound tau F 0 x = 0 ∨
      orbitwiseParityRound tau F 0 x = 2 ∨
      orbitwiseParityRound tau F 0 x = 4 := by
  exact eq_neg_four_or_neg_two_or_zero_or_two_or_four_of_mem_parityLattice_zero
    (orbitwiseParityRound_mem tau F 0 x)
    (abs_orbitwiseParityRound_le_four tau F 0 hbound x)

/-- The mean squared error of orbitwise rounding equals the mean squared distance of `F` to the
parity lattice. -/
theorem avg_sq_sub_orbitwiseParityRound_eq {X : Type*} [Fintype X]
    (tau : X ≃ X) (F : X → ℝ) (theta : F2) :
    Probability.avg (fun x ↦ (F x - orbitwiseParityRound tau F theta x) ^ 2) =
      Probability.avg (fun x ↦ parityLatticeDistance theta (F x) ^ 2) := by
  apply congrArg Probability.avg
  funext x
  rw [← dist_orbitwiseParityRound_eq tau F theta x, Real.dist_eq]
  exact (sq_abs _).symm

end
end Grassmann.BilinearForms
