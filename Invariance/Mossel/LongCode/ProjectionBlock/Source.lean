import Invariance.Mossel.CorrelatedSpaces.FullSupport
import UniqueGames.LongCode.Averaging

/-!
# The projection block law

For a projection edge, the left coordinates in one right fiber form, together with the right
coordinate, a single correlated block. This file defines that block law
(`projectionBlockJointMass`) and proves the two facts needed to apply the finite
Majority-Is-Stablest (MIST) theorem: for `ρ < 1` every atom has mass at least
`α = (1/q) ((1 - ρ)/q)^m`, and hence the block has maximal correlation at most `1 - α²/2 < 1`. Both
bounds are also stated uniformly over block sizes `m ≤ D`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability UniqueGames UniqueGames

noncomputable section

namespace FiniteProbabilityMass

/-- The atom lower bound `(1/q) ((1 - ρ)/q)^m` for a projection block of size `m`. -/
def projectionBlockAtomLower (q m : ℕ) (ρ : ℝ) : ℝ :=
  ((1 : ℝ) / q) * (((1 - ρ) / q) ^ m)

/--
Joint law of one projection block: sample `y : ZMod q` uniformly and then
sample each left block coordinate independently as a `ρ`-noisy copy of `y`.
-/
def projectionBlockJointMass
    (q m : ℕ) [NeZero q] (ρ : ℝ) (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    FiniteProbabilityMass (LongCodePoint q m × LongCodeValue q) where
  weight xy :=
    ((1 : ℝ) / q) *
      longCodeKernel (q := q) (R := m) ρ
        (longCodeConstPoint (q := q) (R := m) xy.2) xy.1
  nonneg xy := by
    exact mul_nonneg (by positivity)
      (longCodeKernel_nonneg_of_unitInterval
        (q := q) (R := m) hρ
        (longCodeConstPoint (q := q) (R := m) xy.2) xy.1)
  total := by
    classical
    have hq_pos : (0 : ℝ) < q := by
      exact_mod_cast Nat.pos_of_neZero q
    have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    calc
      ∑ xy : LongCodePoint q m × LongCodeValue q,
          ((1 : ℝ) / q) *
            longCodeKernel (q := q) (R := m) ρ
              (longCodeConstPoint (q := q) (R := m) xy.2) xy.1
          =
        ∑ x : LongCodePoint q m, ∑ y : LongCodeValue q,
          ((1 : ℝ) / q) *
            longCodeKernel (q := q) (R := m) ρ
              (longCodeConstPoint (q := q) (R := m) y) x := by
          rw [Fintype.sum_prod_type]
      _ =
        ∑ y : LongCodeValue q, ∑ x : LongCodePoint q m,
          ((1 : ℝ) / q) *
            longCodeKernel (q := q) (R := m) ρ
              (longCodeConstPoint (q := q) (R := m) y) x := by
          rw [Finset.sum_comm]
      _ = ∑ _y : LongCodeValue q, ((1 : ℝ) / q) := by
          refine Finset.sum_congr rfl ?_
          intro y _hy
          rw [← Finset.mul_sum]
          simp [sum_longCodeKernel_eq_one (q := q) (R := m) ρ
            (longCodeConstPoint (q := q) (R := m) y)]
      _ = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul]
          simp [LongCodeValue, ZMod.card]

/-- The q-ary coordinate noise kernel is at least its refresh part `(1 - ρ)/q`. -/
theorem longCodeCoordKernel_refresh_le
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (x y : LongCodeValue q) :
    (1 - ρ) / q ≤ longCodeCoordKernel (q := q) ρ x y := by
  by_cases hxy : y = x
  · simp [longCodeCoordKernel, hxy]
    linarith
  · simp [longCodeCoordKernel, hxy]

/-- For `0 ≤ ρ < 1`, every entry of the q-ary coordinate noise kernel is positive. -/
theorem longCodeCoordKernel_pos_of_lt_one
    {q : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (x y : LongCodeValue q) :
    0 < longCodeCoordKernel (q := q) ρ x y := by
  have hbase_pos : 0 < (1 - ρ) / (q : ℝ) := by
    have hq_pos : (0 : ℝ) < q := by
      exact_mod_cast Nat.pos_of_neZero q
    exact div_pos (sub_pos.mpr hρ1) hq_pos
  exact lt_of_lt_of_le hbase_pos
    (longCodeCoordKernel_refresh_le (q := q) hρ0 x y)

/-- The explicit projection-block atom lower bound is positive when `ρ < 1`. -/
theorem projectionBlockAtomLower_pos
    {q m : ℕ} [NeZero q] {ρ : ℝ} (hρ1 : ρ < 1) :
    0 < projectionBlockAtomLower q m ρ := by
  unfold projectionBlockAtomLower
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hbase_pos : 0 < (1 - ρ) / (q : ℝ) :=
    div_pos (sub_pos.mpr hρ1) hq_pos
  exact mul_pos (one_div_pos.mpr hq_pos) (pow_pos hbase_pos m)

/--
Every atom of the size-`m` projection block law has mass at least `projectionBlockAtomLower q m ρ`.
-/
theorem projectionBlockJointMass_atomMassAtLeast
    {q m : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    atomMassAtLeast
      (projectionBlockJointMass q m ρ ⟨hρ0, hρ1⟩)
      (projectionBlockAtomLower q m ρ) := by
  intro xy
  rcases xy with ⟨x, y⟩
  let base : ℝ := (1 - ρ) / q
  have hbase_nonneg : 0 ≤ base := by
    dsimp [base]
    have hq_pos : (0 : ℝ) < q := by
      exact_mod_cast Nat.pos_of_neZero q
    exact div_nonneg (sub_nonneg.mpr hρ1) (le_of_lt hq_pos)
  have hprod :
      base ^ m ≤
        longCodeKernel (q := q) (R := m) ρ
          (longCodeConstPoint (q := q) (R := m) y) x := by
    calc
      base ^ m = ∏ _i : Fin m, base := by
        simp
      _ ≤
          ∏ i : Fin m,
            longCodeCoordKernel (q := q) ρ
              ((longCodeConstPoint (q := q) (R := m) y) i) (x i) := by
            exact Finset.prod_le_prod₀
              (fun _i _hi => hbase_nonneg)
              (fun i _hi =>
                longCodeCoordKernel_refresh_le
                  (q := q) hρ0
                  ((longCodeConstPoint (q := q) (R := m) y) i) (x i))
      _ =
          longCodeKernel (q := q) (R := m) ρ
            (longCodeConstPoint (q := q) (R := m) y) x := by
            rfl
  have hscale_nonneg : 0 ≤ (1 / (q : ℝ)) := by
    positivity
  unfold projectionBlockJointMass projectionBlockAtomLower
  dsimp [base]
  exact mul_le_mul_of_nonneg_left hprod hscale_nonneg

/--
The atom lower bound decreases in the block size: for `m ≤ D` and `0 ≤ ρ ≤ 1`, the size-`D` bound
is at most the size-`m` bound, so it applies to every block of size at most `D`.
-/
theorem projectionBlockAtomLower_le_of_le
    {q m D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hmD : m ≤ D) :
    projectionBlockAtomLower q D ρ ≤ projectionBlockAtomLower q m ρ := by
  let base : ℝ := (1 - ρ) / q
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  have hq_one : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_neZero q)
  have hbase_nonneg : 0 ≤ base := by
    dsimp [base]
    exact div_nonneg (sub_nonneg.mpr hρ1) (le_of_lt hq_pos)
  have hbase_le_one : base ≤ 1 := by
    dsimp [base]
    rw [div_le_iff₀ hq_pos]
    nlinarith
  have hpow : base ^ D ≤ base ^ m := by
    exact pow_le_pow_of_le_one hbase_nonneg hbase_le_one hmD
  have hscale_nonneg : 0 ≤ (1 / (q : ℝ)) := by
    positivity
  unfold projectionBlockAtomLower
  change ((1 : ℝ) / q) * base ^ D ≤ ((1 : ℝ) / q) * base ^ m
  exact mul_le_mul_of_nonneg_left hpow hscale_nonneg

/--
Uniform atom lower bound for every projection block whose size is at most `D`.
-/
theorem projectionBlockJointMass_uniform_atomMassAtLeast
    {q m D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hmD : m ≤ D) :
    atomMassAtLeast
      (projectionBlockJointMass q m ρ ⟨hρ0, hρ1⟩)
      (projectionBlockAtomLower q D ρ) := by
  intro xy
  exact (projectionBlockAtomLower_le_of_le
    (q := q) (m := m) (D := D) hρ0 hρ1 hmD).trans
    (projectionBlockJointMass_atomMassAtLeast
      (q := q) (m := m) hρ0 hρ1 xy)

/--
For `0 ≤ ρ < 1`, the projection block law has maximal correlation at most `1 - α²/2`, where
`α = projectionBlockAtomLower q m ρ`; this follows from the atom lower bound by a Cheeger-type
argument (`maxCorrelationAtMost_of_atomMassAtLeast_pos`).
-/
theorem projectionBlockJointMass_maxCorrelationAtMost
    {q m : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    maxCorrelationAtMost
      (projectionBlockJointMass q m ρ ⟨hρ0, le_of_lt hρ1⟩)
      (1 - projectionBlockAtomLower q m ρ ^ (2 : ℕ) / 2) := by
  exact maxCorrelationAtMost_of_atomMassAtLeast_pos
    (projectionBlockJointMass q m ρ ⟨hρ0, le_of_lt hρ1⟩)
    (projectionBlockAtomLower_pos (q := q) (m := m) hρ1)
    (projectionBlockJointMass_atomMassAtLeast
      (q := q) (m := m) hρ0 (le_of_lt hρ1))

/-- The explicit projection-block maximal-correlation constant is strictly below one. -/
theorem projectionBlockJointMass_correlationBound_lt_one
    {q m : ℕ} [NeZero q] {ρ : ℝ} (hρ1 : ρ < 1) :
    1 - projectionBlockAtomLower q m ρ ^ (2 : ℕ) / 2 < 1 := by
  exact one_sub_atom_sq_div_two_lt_one
    (projectionBlockAtomLower_pos (q := q) (m := m) hρ1)

/--
Uniform maximal-correlation bound for all projection blocks of size at most
`D`.
-/
theorem projectionBlockJointMass_uniform_maxCorrelationAtMost
    {q m D : ℕ} [NeZero q] {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hmD : m ≤ D) :
    maxCorrelationAtMost
      (projectionBlockJointMass q m ρ ⟨hρ0, le_of_lt hρ1⟩)
      (1 - projectionBlockAtomLower q D ρ ^ (2 : ℕ) / 2) := by
  exact maxCorrelationAtMost_of_atomMassAtLeast_pos
    (projectionBlockJointMass q m ρ ⟨hρ0, le_of_lt hρ1⟩)
    (projectionBlockAtomLower_pos (q := q) (m := D) hρ1)
    (projectionBlockJointMass_uniform_atomMassAtLeast
      (q := q) (m := m) (D := D) hρ0 (le_of_lt hρ1) hmD)

/-- The uniform projection-block correlation constant is strictly below one. -/
theorem projectionBlockJointMass_uniform_correlationBound_lt_one
    {q D : ℕ} [NeZero q] {ρ : ℝ} (hρ1 : ρ < 1) :
    1 - projectionBlockAtomLower q D ρ ^ (2 : ℕ) / 2 < 1 := by
  exact one_sub_atom_sq_div_two_lt_one
    (projectionBlockAtomLower_pos (q := q) (m := D) hρ1)

end FiniteProbabilityMass

end

end Invariance.Mossel
