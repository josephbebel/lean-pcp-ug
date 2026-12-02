import Games.FeigeKilian.McKayWormald.Loops.Switching
import Games.FeigeKilian.McKayWormald.DoubleLinks.SwitchingMultiplicity

/-!
# McKay--Wormald: switching ratios between configuration classes

The `l`-switchings (removing a loop) and `d`-switchings (removing a double link) of McKay--Wormald
give bounds on the ratio of the sizes of two adjacent configuration classes, with explicit
natural-number error terms.  This file normalizes these bounds relative to the main factors
`(d - 1) / (2 ell)` and `(d - 1)² / (4 delta)`, makes them uniform on a rectangle `ell ≤ L`,
`delta ≤ D` of classes without triple links, telescopes them along chains of classes, and sums the
resulting factorial/exponential bounds over the rectangle.  The last part of the file decomposes
the total mass of the classes without triple links into the rectangle and an outside event, and
bounds the probability of that event by the loop-count and double-link-count tails.

The lower bounds keep the natural subtraction from the finite estimates; it is relaxed to real
subtraction only where the normalization needs it.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The residual port count `nd - 2 ell - 4 delta` of the class `(ell, delta, 0)`: the ports not
used by its loops and double links. -/
def mckayWormaldLSwitchingResidual {n d : ℕ}
    (i : mckayWormaldClassIndex n d) : ℕ :=
  n * d - 2 * i.1.1 - 4 * i.2.1.1

/-- The residual port count of the predecessor class, which has one loop fewer. -/
def mckayWormaldLSwitchingResidualPred {n d : ℕ}
    (i : mckayWormaldClassIndex n d) : ℕ :=
  n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1

/-- The coefficient `8d + 3d²` of the collision term in the forward `l`-switching bound. -/
def mckayWormaldLSwitchingCollisionCoefficient (d : ℕ) : ℕ :=
  8 * d + 3 * d ^ 2

/-- The collision error in the bound on the number of forward `l`-switchings out of a class. -/
def mckayWormaldLSwitchingForwardError {n d : ℕ}
    (i : mckayWormaldClassIndex n d) : ℕ :=
  4 * i.1.1 * d * mckayWormaldLSwitchingResidual i +
    (4 * i.1.1 * d * mckayWormaldLSwitchingResidual i +
      3 * i.1.1 * d ^ 2 * mckayWormaldLSwitchingResidual i)

/-- The error in the bound on the number of reverse `l`-switchings into a class. -/
def mckayWormaldLSwitchingReverseError {n d : ℕ}
    (i : mckayWormaldClassIndex n d) : ℕ :=
  2 * (i.1.1 - 1) * d ^ 2 * mckayWormaldLSwitchingResidualPred i +
    6 * (n * Nat.choose d 2) * d +
    3 * (4 * i.2.1.1) * d * mckayWormaldLSwitchingResidualPred i +
    2 * (n * Nat.choose d 2) * d ^ 2

/-- Real-algebra normalization of the lower `l`-switching bound: for `0 < R ≤ nd`,
`(nd(d-1)/2 · (R + 2) - F) / (ell R²)` is at least `(d - 1) / (2 ell)` times
`1 - 2F / ((d - 1) R²)`. -/
theorem mckayWormaldLSwitching_lowerEndpoint_normalized
    {n d ell : ℝ} {R F : ℝ}
    (hd : 1 < d)
    (hell : 0 < ell)
    (hR : 0 < R)
    (hRle : R ≤ n * d) :
    ((d - 1) / (2 * ell)) *
        (1 - 2 * F / ((d - 1) * R ^ 2)) ≤
      (n * d * (d - 1) / 2 * (R + 2) - F) /
        (ell * R ^ 2) := by
  have hd1 : 0 < d - 1 := by
    linarith
  have hden : 0 < ell * R ^ 2 := by
    positivity
  have hprod := mul_nonneg
    (sub_nonneg.mpr hRle) (by positivity : (0 : ℝ) ≤ R + 2)
  have hmain : R ^ 2 ≤ n * d * (R + 2) := by
    nlinarith [hprod]
  apply (le_div_iff₀ hden).2
  field_simp [ne_of_gt hell, ne_of_gt hd1, ne_of_gt hR]
  nlinarith [hmain]

/-- Real-algebra normalization of the upper `l`-switching bound, using `nd = R + 2 ell + 4 delta`:
the bound equals `(d - 1) / (2 ell)` times one plus an explicit relative correction. -/
theorem mckayWormaldLSwitching_upperEndpoint_normalized
    {n d ell delta R C : ℝ}
    (hell : 0 < ell)
    (hR : 0 < R)
    (hRC : 0 < R - C)
    (hrel : n * d = R + 2 * ell + 4 * delta) :
    (n * d * (d - 1) / 2 * (R + 2)) /
          (ell * R ^ 2 - ell * R * C) =
      ((d - 1) / (2 * ell)) *
        (1 + ((2 * ell + 4 * delta + C) * R + 2 * n * d) /
          (R * (R - C))) := by
  have hell0 : ell ≠ 0 := ne_of_gt hell
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hRC0 : R - C ≠ 0 := ne_of_gt hRC
  field_simp [hell0, hR0, hRC0]
  rw [hrel]
  ring

set_option maxHeartbeats 1200000 in
/-- The `l`-switching ratio bounds: for a class `i` with `ell > 0` loops and no triple links, the
ratio `|C_i| / |C_i'|` (with `i'` the class with one loop fewer) lies between `(d - 1) / (2 ell)`
times `1 - 2 E_rev / ((d - 1) R²)` and `(d - 1) / (2 ell)` times `1 +` an explicit forward
correction over `R (R - c_d)`. -/
theorem mckayWormaldLSwitching_adjacentClass_ratio_relative_bounds
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.1.1)
    (hzero : i.2.2.1 = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hd : 2 ≤ d)
    (hres : mckayWormaldLSwitchingCollisionCoefficient d <
      mckayWormaldLSwitchingResidual i) :
    ((d : ℝ) - 1) / (2 * (i.1.1 : ℝ)) *
        (1 - 2 * (mckayWormaldLSwitchingReverseError i : ℝ) /
          (((d : ℝ) - 1) *
            (mckayWormaldLSwitchingResidual i : ℝ) ^ 2)) ≤
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexPred i)) : ℝ) ∧
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexPred i)) : ℝ) ≤
        ((d : ℝ) - 1) / (2 * (i.1.1 : ℝ)) *
          (1 + (((2 * i.1.1 + 4 * i.2.1.1 +
              mckayWormaldLSwitchingCollisionCoefficient d) *
              mckayWormaldLSwitchingResidual i + 2 * n * d : ℕ) : ℝ) /
            ((mckayWormaldLSwitchingResidual i : ℝ) *
              ((mckayWormaldLSwitchingResidual i -
                mckayWormaldLSwitchingCollisionCoefficient d : ℕ) : ℝ))) := by
  have hC : mckayWormaldLSwitchingCollisionCoefficient d <
      mckayWormaldLSwitchingResidual i := hres
  have hR : 0 < mckayWormaldLSwitchingResidual i :=
    lt_of_le_of_lt (Nat.zero_le _) hC
  have hRC : 0 < mckayWormaldLSwitchingResidual i -
      mckayWormaldLSwitchingCollisionCoefficient d :=
    Nat.sub_pos_of_lt hC
  have hsum : 2 * i.1.1 + 4 * i.2.1.1 ≤ n * d := by
    dsimp [mckayWormaldLSwitchingResidual] at hR
    omega
  have hrelN : n * d = mckayWormaldLSwitchingResidual i +
      2 * i.1.1 + 4 * i.2.1.1 := by
    dsimp [mckayWormaldLSwitchingResidual]
    omega
  have hrelR : (n : ℝ) * d =
      (mckayWormaldLSwitchingResidual i : ℝ) +
        2 * i.1.1 + 4 * i.2.1.1 := by
    exact_mod_cast hrelN
  have hRp : mckayWormaldLSwitchingResidualPred i =
      mckayWormaldLSwitchingResidual i + 2 := by
    dsimp [mckayWormaldLSwitchingResidualPred,
      mckayWormaldLSwitchingResidual]
    omega
  have hRpR : (mckayWormaldLSwitchingResidualPred i : ℝ) =
      (mckayWormaldLSwitchingResidual i : ℝ) + 2 := by
    exact_mod_cast hRp
  have hchooseN : 2 * Nat.choose d 2 = d * (d - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one d)
  have hchooseR :
      2 * (Nat.choose d 2 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) hchooseN
    rw [Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ d)] at h
    norm_num at h ⊢
    exact h
  have hchooseRdiv :
      (Nat.choose d 2 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
    linarith [hchooseR]
  have hforward :
      0 < i.1.1 * (mckayWormaldLSwitchingResidual i) ^ 2 -
        mckayWormaldLSwitchingForwardError i := by
    have h :=
      mckayWormaldLSwitching_forwardBound_pos_of_residual_large i hi
        (by simpa [mckayWormaldLSwitchingCollisionCoefficient,
          mckayWormaldLSwitchingResidual] using hres)
    simpa [mckayWormaldLSwitchingForwardError,
      mckayWormaldLSwitchingResidual] using h
  have hElt : mckayWormaldLSwitchingForwardError i <
      i.1.1 * (mckayWormaldLSwitchingResidual i) ^ 2 :=
    Nat.sub_pos_iff_lt.mp hforward
  have hden :
      ((i.1.1 * (mckayWormaldLSwitchingResidual i) ^ 2 -
        mckayWormaldLSwitchingForwardError i : ℕ) : ℝ) =
        (i.1.1 : ℝ) *
            (mckayWormaldLSwitchingResidual i : ℝ) ^ 2 -
          (i.1.1 : ℝ) *
            (mckayWormaldLSwitchingResidual i : ℝ) *
            (mckayWormaldLSwitchingCollisionCoefficient d : ℝ) := by
    rw [Nat.cast_sub (Nat.le_of_lt hElt)]
    push_cast
    unfold mckayWormaldLSwitchingForwardError
      mckayWormaldLSwitchingCollisionCoefficient
    push_cast
    ring
  have hnum :
      ((n * Nat.choose d 2 *
        mckayWormaldLSwitchingResidualPred i : ℕ) : ℝ) =
        (n : ℝ) * d * ((d : ℝ) - 1) / 2 *
          ((mckayWormaldLSwitchingResidual i : ℝ) + 2) := by
    push_cast
    rw [hchooseRdiv, hRpR]
    ring
  have hRCr : (0 : ℝ) <
      (mckayWormaldLSwitchingResidual i : ℝ) -
        (mckayWormaldLSwitchingCollisionCoefficient d : ℝ) := by
    rw [← Nat.cast_sub (Nat.le_of_lt hC)]
    exact_mod_cast hRC
  have hupperEq :
      ((n * Nat.choose d 2 *
        mckayWormaldLSwitchingResidualPred i : ℕ) : ℝ) /
          ((i.1.1 * (mckayWormaldLSwitchingResidual i) ^ 2 -
            mckayWormaldLSwitchingForwardError i : ℕ) : ℝ) =
        ((d : ℝ) - 1) / (2 * (i.1.1 : ℝ)) *
          (1 + (((2 * i.1.1 + 4 * i.2.1.1 +
              mckayWormaldLSwitchingCollisionCoefficient d) *
              mckayWormaldLSwitchingResidual i + 2 * n * d : ℕ) : ℝ) /
            ((mckayWormaldLSwitchingResidual i : ℝ) *
              ((mckayWormaldLSwitchingResidual i -
                mckayWormaldLSwitchingCollisionCoefficient d : ℕ) : ℝ))) := by
    rw [hden, hnum, Nat.cast_sub (Nat.le_of_lt hC)]
    push_cast
    have hellR : (0 : ℝ) < (i.1.1 : ℝ) := by
      exact_mod_cast hi
    have hRR : (0 : ℝ) <
        (mckayWormaldLSwitchingResidual i : ℝ) := by
      exact_mod_cast hR
    exact mckayWormaldLSwitching_upperEndpoint_normalized
      hellR hRR hRCr hrelR
  have hlower :=
    mckayWormaldLSwitching_adjacentClass_ratio_ge i hi hzero hcard
      (by simpa [mckayWormaldLSwitchingCollisionCoefficient,
        mckayWormaldLSwitchingResidual] using hres)
  change
      ((n * Nat.choose d 2 *
        mckayWormaldLSwitchingResidualPred i -
          mckayWormaldLSwitchingReverseError i : ℕ) : ℝ) /
          ((i.1.1 * (mckayWormaldLSwitchingResidual i) ^ 2 : ℕ) : ℝ) ≤
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexPred i)) : ℝ) at hlower
  have hupper :=
    mckayWormaldLSwitching_adjacentClass_ratio_le i hi hzero hcard
      (by simpa [mckayWormaldLSwitchingCollisionCoefficient,
        mckayWormaldLSwitchingResidual] using hres)
  change
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexPred i)) : ℝ) ≤
        ((n * Nat.choose d 2 *
          mckayWormaldLSwitchingResidualPred i : ℕ) : ℝ) /
          ((i.1.1 * (mckayWormaldLSwitchingResidual i) ^ 2 -
            mckayWormaldLSwitchingForwardError i : ℕ) : ℝ) at hupper
  have hdenPos : (0 : ℝ) < (i.1.1 : ℝ) *
      (mckayWormaldLSwitchingResidual i : ℝ) ^ 2 := by
    positivity
  have hsubCast :
      ((n : ℝ) * d * ((d : ℝ) - 1) / 2 *
          ((mckayWormaldLSwitchingResidual i : ℝ) + 2) -
        (mckayWormaldLSwitchingReverseError i : ℝ)) ≤
        ((n * Nat.choose d 2 *
          mckayWormaldLSwitchingResidualPred i -
            mckayWormaldLSwitchingReverseError i : ℕ) : ℝ) := by
    have hsubCastNat :
        ((n * Nat.choose d 2 *
          mckayWormaldLSwitchingResidualPred i : ℕ) : ℝ) -
            (mckayWormaldLSwitchingReverseError i : ℝ) ≤
          ((n * Nat.choose d 2 *
            mckayWormaldLSwitchingResidualPred i -
              mckayWormaldLSwitchingReverseError i : ℕ) : ℝ) := by
      by_cases hF : mckayWormaldLSwitchingReverseError i ≤
          n * Nat.choose d 2 * mckayWormaldLSwitchingResidualPred i
      · rw [Nat.cast_sub hF]
      · have hNF : n * Nat.choose d 2 *
            mckayWormaldLSwitchingResidualPred i -
              mckayWormaldLSwitchingReverseError i = 0 :=
          Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hF)
        rw [hNF]
        have hlt : n * Nat.choose d 2 *
            mckayWormaldLSwitchingResidualPred i <
              mckayWormaldLSwitchingReverseError i :=
          lt_of_not_ge hF
        have hltR :
            ((n * Nat.choose d 2 *
              mckayWormaldLSwitchingResidualPred i : ℕ) : ℝ) <
              (mckayWormaldLSwitchingReverseError i : ℝ) := by
          exact_mod_cast hlt
        linarith
    rw [hnum] at hsubCastNat
    exact hsubCastNat
  have hbaseLower :
      ((d : ℝ) - 1) / (2 * (i.1.1 : ℝ)) *
          (1 - 2 * (mckayWormaldLSwitchingReverseError i : ℝ) /
            (((d : ℝ) - 1) *
              (mckayWormaldLSwitchingResidual i : ℝ) ^ 2)) ≤
        ((n : ℝ) * d * ((d : ℝ) - 1) / 2 *
            ((mckayWormaldLSwitchingResidual i : ℝ) + 2) -
          (mckayWormaldLSwitchingReverseError i : ℝ)) /
          ((i.1.1 : ℝ) *
            (mckayWormaldLSwitchingResidual i : ℝ) ^ 2) := by
    have hell : (0 : ℝ) < (i.1.1 : ℝ) := by
      exact_mod_cast hi
    have hRR : (0 : ℝ) <
        (mckayWormaldLSwitchingResidual i : ℝ) := by
      exact_mod_cast hR
    have hnd : (mckayWormaldLSwitchingResidual i : ℝ) ≤
        (n : ℝ) * d := by
      nlinarith [hrelR]
    exact mckayWormaldLSwitching_lowerEndpoint_normalized
      (by exact_mod_cast (show 1 < d by omega)) hell hRR hnd
  have hlowerEndpoint :
      ((d : ℝ) - 1) / (2 * (i.1.1 : ℝ)) *
          (1 - 2 * (mckayWormaldLSwitchingReverseError i : ℝ) /
            (((d : ℝ) - 1) *
              (mckayWormaldLSwitchingResidual i : ℝ) ^ 2)) ≤
        ((n * Nat.choose d 2 *
          mckayWormaldLSwitchingResidualPred i -
            mckayWormaldLSwitchingReverseError i : ℕ) : ℝ) /
          ((i.1.1 *
            (mckayWormaldLSwitchingResidual i) ^ 2 : ℕ) : ℝ) := by
    have hdiv := (div_le_div_iff_of_pos_right hdenPos).2 hsubCast
    rw [show ((i.1.1 *
        (mckayWormaldLSwitchingResidual i) ^ 2 : ℕ) : ℝ) =
      (i.1.1 : ℝ) *
        (mckayWormaldLSwitchingResidual i : ℝ) ^ 2 by
      push_cast
      ring]
    exact hbaseLower.trans hdiv
  constructor
  · exact hlowerEndpoint.trans hlower
  · exact hupper.trans_eq hupperEq

/-- Elementary capacity bound for the upper `l`-switching correction: if `N ≤ 2R` and `2C ≤ R`,
then `((S + C) R + 2N) / (R (R - C)) ≤ 2 (S + C + 4) / R`. -/
theorem mckayWormaldLSwitching_upperEndpoint_correction_le_of_capacity
    {N S R C : ℝ}
    (hR : 0 < R)
    (hS : 0 ≤ S)
    (hN : N ≤ 2 * R)
    (hC : 0 ≤ C)
    (hCcap : 2 * C ≤ R) :
    ((S + C) * R + 2 * N) / (R * (R - C)) ≤
      2 * (S + C + 4) / R := by
  have hRC : 0 < R - C := by
    nlinarith
  have hden : 0 < R * (R - C) := by
    positivity
  have hA : 0 ≤ S + C + 4 := by
    positivity
  have hnum : (S + C) * R + 2 * N ≤
      (S + C + 4) * R := by
    nlinarith [hN]
  have hfactor : R ≤ 2 * (R - C) := by
    nlinarith
  have hprod : (S + C + 4) * R ≤
      2 * (S + C + 4) * (R - C) := by
    calc
      (S + C + 4) * R ≤
          (S + C + 4) * (2 * (R - C)) :=
        mul_le_mul_of_nonneg_left hfactor hA
      _ = 2 * (S + C + 4) * (R - C) := by ring
  have hRhs :
      2 * (S + C + 4) / R =
        (2 * (S + C + 4) * (R - C)) /
          (R * (R - C)) := by
    field_simp [ne_of_gt hR, ne_of_gt hRC]
  rw [hRhs]
  apply (div_le_div_iff_of_pos_right hden).2
  calc
    (S + C) * R + 2 * N ≤ (S + C + 4) * R := hnum
    _ ≤ 2 * (S + C + 4) * (R - C) := hprod

/-- Elementary capacity bound for the upper `d`-switching correction: if `N = R + S ≤ 2R` and
`2C ≤ R`, then `((2S + C) R + S²) / (R (R - C)) ≤ 2 (3S + C) / R`. -/
theorem mckayWormaldDSwitching_upperEndpoint_correction_le_of_capacity
    {N S R C : ℝ}
    (hR : 0 < R)
    (hS : 0 ≤ S)
    (hrel : N = R + S)
    (hN : N ≤ 2 * R)
    (hC : 0 ≤ C)
    (hCcap : 2 * C ≤ R) :
    ((2 * S + C) * R + S ^ 2) / (R * (R - C)) ≤
      2 * (3 * S + C) / R := by
  have hSle : S ≤ R := by
    nlinarith [hrel, hN]
  have hRC : 0 < R - C := by
    nlinarith
  have hden : 0 < R * (R - C) := by
    positivity
  have hnum : (2 * S + C) * R + S ^ 2 ≤
      (3 * S + C) * R := by
    nlinarith [hSle, hS]
  have hfactor : R ≤ 2 * (R - C) := by
    nlinarith
  have hA : 0 ≤ 3 * S + C := by
    positivity
  have hprod : (3 * S + C) * R ≤
      2 * (3 * S + C) * (R - C) := by
    calc
      (3 * S + C) * R ≤
          (3 * S + C) * (2 * (R - C)) :=
        mul_le_mul_of_nonneg_left hfactor hA
      _ = 2 * (3 * S + C) * (R - C) := by ring
  have hRhs :
      2 * (3 * S + C) / R =
        (2 * (3 * S + C) * (R - C)) /
          (R * (R - C)) := by
    field_simp [ne_of_gt hR, ne_of_gt hRC]
  rw [hRhs]
  apply (div_le_div_iff_of_pos_right hden).2
  calc
    (2 * S + C) * R + S ^ 2 ≤ (3 * S + C) * R := hnum
    _ ≤ 2 * (3 * S + C) * (R - C) := hprod

/-- On the rectangle `ell ≤ L`, `delta ≤ D`, the relative reverse error of the `l`-switching
ratio is at most `4 (d² + 12 L d + 3d + 72 D) / R`. -/
theorem mckayWormaldLSwitching_lowerEndpoint_correction_le_of_rectangle
    {n d L D : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.1.1)
    (hd : 2 ≤ d)
    (hR : 0 < mckayWormaldLSwitchingResidual i)
    (hloop : i.1.1 ≤ L)
    (hdelta : i.2.1.1 ≤ D)
    (hN : n * d ≤ 2 * mckayWormaldLSwitchingResidual i) :
    2 * (mckayWormaldLSwitchingReverseError i : ℝ) /
        (((d : ℝ) - 1) *
          (mckayWormaldLSwitchingResidual i : ℝ) ^ 2) ≤
      4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
        (mckayWormaldLSwitchingResidual i : ℝ) := by
  have hRpred :
      mckayWormaldLSwitchingResidualPred i =
        mckayWormaldLSwitchingResidual i + 2 := by
    have hR' := hR
    dsimp [mckayWormaldLSwitchingResidual] at hR'
    dsimp [mckayWormaldLSwitchingResidualPred,
      mckayWormaldLSwitchingResidual]
    omega
  have hRle : mckayWormaldLSwitchingResidual i ≤ n * d := by
    dsimp [mckayWormaldLSwitchingResidual]
    omega
  have hRplus :
      mckayWormaldLSwitchingResidual i + 2 ≤ 3 * (n * d) := by
    omega
  have hEllSub : i.1.1 - 1 ≤ L :=
    (Nat.sub_le _ _).trans hloop
  have hdle : d ≤ 2 * (d - 1) := by
    omega
  have hdsq : d ^ 2 ≤ 2 * d * (d - 1) := by
    calc
      d ^ 2 = d * d := by ring
      _ ≤ d * (2 * (d - 1)) := Nat.mul_le_mul_left d hdle
      _ = 2 * d * (d - 1) := by ring
  have hterm1 :
      2 * (i.1.1 - 1) * d ^ 2 *
          mckayWormaldLSwitchingResidualPred i ≤
        (n * d) * (d - 1) * (12 * L * d) := by
    rw [hRpred]
    calc
      2 * (i.1.1 - 1) * d ^ 2 *
            (mckayWormaldLSwitchingResidual i + 2) ≤
          2 * L * d ^ 2 *
            (mckayWormaldLSwitchingResidual i + 2) := by
        gcongr
      _ ≤ 2 * L * (2 * d * (d - 1)) *
            (mckayWormaldLSwitchingResidual i + 2) := by
        gcongr
      _ ≤ 2 * L * (2 * d * (d - 1)) * (3 * (n * d)) := by
        gcongr
      _ = (n * d) * (d - 1) * (12 * L * d) := by ring
  have hchooseN : 2 * Nat.choose d 2 = d * (d - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one d)
  have hterm2 :
      6 * (n * Nat.choose d 2) * d =
        (n * d) * (d - 1) * (3 * d) := by
    calc
      6 * (n * Nat.choose d 2) * d =
          3 * (n * (2 * Nat.choose d 2)) * d := by ring
      _ = (n * d) * (d - 1) * (3 * d) := by
        rw [hchooseN]
        ring
  have hterm3 :
      3 * (4 * i.2.1.1) * d *
          mckayWormaldLSwitchingResidualPred i ≤
        (n * d) * (d - 1) * (72 * D) := by
    rw [hRpred]
    calc
      3 * (4 * i.2.1.1) * d *
            (mckayWormaldLSwitchingResidual i + 2) =
          12 * i.2.1.1 * d *
            (mckayWormaldLSwitchingResidual i + 2) := by ring
      _ ≤ 12 * D * d *
            (mckayWormaldLSwitchingResidual i + 2) := by
        gcongr
      _ ≤ 12 * D * d * (3 * (n * d)) := by
        gcongr
      _ = 36 * D * d * (n * d) := by ring
      _ ≤ 36 * D * (2 * (d - 1)) * (n * d) := by
        gcongr
      _ = (n * d) * (d - 1) * (72 * D) := by ring
  have hterm4 :
      2 * (n * Nat.choose d 2) * d ^ 2 =
        (n * d) * (d - 1) * d ^ 2 := by
    calc
      2 * (n * Nat.choose d 2) * d ^ 2 =
          (n * (2 * Nat.choose d 2)) * d ^ 2 := by ring
      _ = (n * d) * (d - 1) * d ^ 2 := by
        rw [hchooseN]
        ring
  have hfactorBound :
      mckayWormaldLSwitchingReverseError i ≤
        (n * d) * (d - 1) *
          (d ^ 2 + 12 * L * d + 3 * d + 72 * D) := by
    unfold mckayWormaldLSwitchingReverseError
    calc
      2 * (i.1.1 - 1) * d ^ 2 *
            mckayWormaldLSwitchingResidualPred i +
          6 * (n * Nat.choose d 2) * d +
          3 * (4 * i.2.1.1) * d *
            mckayWormaldLSwitchingResidualPred i +
          2 * (n * Nat.choose d 2) * d ^ 2 ≤
          (n * d) * (d - 1) * (12 * L * d) +
            6 * (n * Nat.choose d 2) * d +
            (n * d) * (d - 1) * (72 * D) +
            2 * (n * Nat.choose d 2) * d ^ 2 := by
        gcongr
      _ = (n * d) * (d - 1) *
            (d ^ 2 + 12 * L * d + 3 * d + 72 * D) := by
        rw [hterm2, hterm4]
        ring
  have hEreal :
      (mckayWormaldLSwitchingReverseError i : ℝ) ≤
        ((n * d : ℕ) : ℝ) * ((d : ℝ) - 1) *
          ((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ) := by
    have hcast :
        (mckayWormaldLSwitchingReverseError i : ℝ) ≤
          (((n * d) * (d - 1) *
            (d ^ 2 + 12 * L * d + 3 * d + 72 * D) : ℕ) : ℝ) := by
      exact_mod_cast hfactorBound
    simpa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d)] using hcast
  have hNreal :
      ((n * d : ℕ) : ℝ) ≤
        2 * (mckayWormaldLSwitchingResidual i : ℝ) := by
    exact_mod_cast hN
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have hd1' : (1 : ℝ) < (d : ℝ) := by
      exact_mod_cast (show 1 < d by omega)
    linarith
  have hRreal :
      (0 : ℝ) < mckayWormaldLSwitchingResidual i := by
    exact_mod_cast hR
  have hBreal : (0 : ℝ) ≤
      ((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ) := by
    positivity
  have hscaled :
      2 * (mckayWormaldLSwitchingReverseError i : ℝ) ≤
        2 * (((n * d : ℕ) : ℝ) * ((d : ℝ) - 1) *
          ((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left hEreal (by norm_num)
  have hden :
      0 < ((d : ℝ) - 1) *
        (mckayWormaldLSwitchingResidual i : ℝ) ^ 2 := by
    positivity
  have hfirst :
      2 * (mckayWormaldLSwitchingReverseError i : ℝ) /
          (((d : ℝ) - 1) *
            (mckayWormaldLSwitchingResidual i : ℝ) ^ 2) ≤
        2 * (((n * d : ℕ) : ℝ) * ((d : ℝ) - 1) *
          ((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
          (((d : ℝ) - 1) *
            (mckayWormaldLSwitchingResidual i : ℝ) ^ 2) :=
    div_le_div_of_nonneg_right hscaled (le_of_lt hden)
  have hcancel :
      2 * (((n * d : ℕ) : ℝ) * ((d : ℝ) - 1) *
          ((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
          (((d : ℝ) - 1) *
            (mckayWormaldLSwitchingResidual i : ℝ) ^ 2) =
        2 * ((n * d : ℕ) : ℝ) *
          ((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ) /
          (mckayWormaldLSwitchingResidual i : ℝ) ^ 2 := by
    field_simp [ne_of_gt hd1, ne_of_gt hRreal]
  have hNB :
      2 * ((n * d : ℕ) : ℝ) *
          ((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ) ≤
        4 * (mckayWormaldLSwitchingResidual i : ℝ) *
          ((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ) := by
    have hNB0 := mul_le_mul_of_nonneg_right hNreal hBreal
    nlinarith
  have hmiddle :
      2 * ((n * d : ℕ) : ℝ) *
          ((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ) /
          (mckayWormaldLSwitchingResidual i : ℝ) ^ 2 ≤
        4 * (mckayWormaldLSwitchingResidual i : ℝ) *
          ((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ) /
          (mckayWormaldLSwitchingResidual i : ℝ) ^ 2 :=
    (div_le_div_iff_of_pos_right (sq_pos_of_pos hRreal)).2 hNB
  have hcancel' :
      4 * (mckayWormaldLSwitchingResidual i : ℝ) *
          ((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ) /
          (mckayWormaldLSwitchingResidual i : ℝ) ^ 2 =
        4 * ((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ) /
          (mckayWormaldLSwitchingResidual i : ℝ) := by
    field_simp [ne_of_gt hRreal]
  calc
    2 * (mckayWormaldLSwitchingReverseError i : ℝ) /
          (((d : ℝ) - 1) *
            (mckayWormaldLSwitchingResidual i : ℝ) ^ 2) ≤
        2 * (((n * d : ℕ) : ℝ) * ((d : ℝ) - 1) *
          ((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
          (((d : ℝ) - 1) *
            (mckayWormaldLSwitchingResidual i : ℝ) ^ 2) := hfirst
    _ = 2 * ((n * d : ℕ) : ℝ) *
          ((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ) /
          (mckayWormaldLSwitchingResidual i : ℝ) ^ 2 := hcancel
    _ ≤ 4 * (mckayWormaldLSwitchingResidual i : ℝ) *
          ((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ) /
          (mckayWormaldLSwitchingResidual i : ℝ) ^ 2 := hmiddle
    _ = 4 * ((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ) /
          (mckayWormaldLSwitchingResidual i : ℝ) := hcancel'

set_option maxHeartbeats 1200000 in
/-- The `l`-switching ratio bounds made uniform on the rectangle `ell ≤ L`, `delta ≤ D`:
`|C_i| / |C_i'|` lies between `(d - 1) / (2 ell)` times `1 - 4 (d² + 12 L d + 3d + 72 D) / R` and
`(d - 1) / (2 ell)` times `1 + 2 (2L + 4D + c_d + 4) / R`. -/
theorem mckayWormaldLSwitching_adjacentClass_ratio_uniform_bounds
    {n d L D : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.1.1)
    (hzero : i.2.2.1 = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hd : 2 ≤ d)
    (hres : mckayWormaldLSwitchingCollisionCoefficient d <
      mckayWormaldLSwitchingResidual i)
    (hR : 0 < mckayWormaldLSwitchingResidual i)
    (hloop : i.1.1 ≤ L)
    (hdelta : i.2.1.1 ≤ D)
    (hN : n * d ≤ 2 * mckayWormaldLSwitchingResidual i)
    (hCcap : 2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
      mckayWormaldLSwitchingResidual i) :
    ((d : ℝ) - 1) / (2 * (i.1.1 : ℝ)) *
        (1 -
          4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
            (mckayWormaldLSwitchingResidual i : ℝ)) ≤
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexPred i)) : ℝ) ∧
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexPred i)) : ℝ) ≤
        ((d : ℝ) - 1) / (2 * (i.1.1 : ℝ)) *
          (1 +
            2 * (((2 * L + 4 * D +
              mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
              (mckayWormaldLSwitchingResidual i : ℝ)) := by
  have hraw :=
    mckayWormaldLSwitching_adjacentClass_ratio_relative_bounds
      i hi hzero hcard hd hres
  have herr :=
    mckayWormaldLSwitching_lowerEndpoint_correction_le_of_rectangle
      i hi hd hR hloop hdelta hN
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have hd1' : (1 : ℝ) < (d : ℝ) := by
      exact_mod_cast (show 1 < d by omega)
    linarith
  have hmain : 0 ≤
      ((d : ℝ) - 1) / (2 * (i.1.1 : ℝ)) := by
    have hell : (0 : ℝ) < (i.1.1 : ℝ) := by
      exact_mod_cast hi
    exact div_nonneg (le_of_lt hd1) (by positivity)
  have hlowerError :
      1 -
          4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
            (mckayWormaldLSwitchingResidual i : ℝ) ≤
        1 -
          2 * (mckayWormaldLSwitchingReverseError i : ℝ) /
            (((d : ℝ) - 1) *
              (mckayWormaldLSwitchingResidual i : ℝ) ^ 2) := by
    linarith
  have hlower :
      ((d : ℝ) - 1) / (2 * (i.1.1 : ℝ)) *
          (1 -
            4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
              (mckayWormaldLSwitchingResidual i : ℝ)) ≤
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexPred i)) : ℝ) :=
    (mul_le_mul_of_nonneg_left hlowerError hmain).trans hraw.1
  have hRreal :
      (0 : ℝ) < mckayWormaldLSwitchingResidual i := by
    exact_mod_cast hR
  have hNreal :
      ((n * d : ℕ) : ℝ) ≤
        2 * (mckayWormaldLSwitchingResidual i : ℝ) := by
    exact_mod_cast hN
  have hCreal : (0 : ℝ) ≤
      mckayWormaldLSwitchingCollisionCoefficient d := by
    positivity
  have hCcapReal :
      2 * (mckayWormaldLSwitchingCollisionCoefficient d : ℝ) ≤
        (mckayWormaldLSwitchingResidual i : ℝ) := by
    exact_mod_cast hCcap
  have hSreal : (0 : ℝ) ≤
      ((2 * i.1.1 + 4 * i.2.1.1 : ℕ) : ℝ) := by
    positivity
  have hupperCapacity :=
    mckayWormaldLSwitching_upperEndpoint_correction_le_of_capacity
      (N := ((n * d : ℕ) : ℝ))
      (S := ((2 * i.1.1 + 4 * i.2.1.1 : ℕ) : ℝ))
      (R := (mckayWormaldLSwitchingResidual i : ℝ))
      (C := (mckayWormaldLSwitchingCollisionCoefficient d : ℝ))
      hRreal hSreal hNreal hCreal hCcapReal
  have hupperCapacity' :
      (((2 * i.1.1 + 4 * i.2.1.1 +
          mckayWormaldLSwitchingCollisionCoefficient d) *
          mckayWormaldLSwitchingResidual i + 2 * n * d : ℕ) : ℝ) /
          ((mckayWormaldLSwitchingResidual i : ℝ) *
            ((mckayWormaldLSwitchingResidual i -
              mckayWormaldLSwitchingCollisionCoefficient d : ℕ) : ℝ)) ≤
        2 * (((2 * i.1.1 + 4 * i.2.1.1 : ℕ) : ℝ) +
          (mckayWormaldLSwitchingCollisionCoefficient d : ℝ) + 4) /
          (mckayWormaldLSwitchingResidual i : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub (Nat.le_of_lt hres), mul_assoc] using hupperCapacity
  have hSbound :
      2 * i.1.1 + 4 * i.2.1.1 ≤ 2 * L + 4 * D := by
    gcongr
  have hSboundReal :
      ((2 * i.1.1 + 4 * i.2.1.1 : ℕ) : ℝ) ≤
        ((2 * L + 4 * D : ℕ) : ℝ) := by
    exact_mod_cast hSbound
  have hupperRect :
      2 * (((2 * i.1.1 + 4 * i.2.1.1 : ℕ) : ℝ) +
          (mckayWormaldLSwitchingCollisionCoefficient d : ℝ) + 4) /
          (mckayWormaldLSwitchingResidual i : ℝ) ≤
        2 * (((2 * L + 4 * D +
          mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
          (mckayWormaldLSwitchingResidual i : ℝ) := by
    apply (div_le_div_iff_of_pos_right hRreal).2
    push_cast
    gcongr
  have hupperCorrection :
      (((2 * i.1.1 + 4 * i.2.1.1 +
          mckayWormaldLSwitchingCollisionCoefficient d) *
          mckayWormaldLSwitchingResidual i + 2 * n * d : ℕ) : ℝ) /
          ((mckayWormaldLSwitchingResidual i : ℝ) *
            ((mckayWormaldLSwitchingResidual i -
              mckayWormaldLSwitchingCollisionCoefficient d : ℕ) : ℝ)) ≤
        2 * (((2 * L + 4 * D +
          mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
          (mckayWormaldLSwitchingResidual i : ℝ) :=
    hupperCapacity'.trans hupperRect
  have hupper :
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexPred i)) : ℝ) ≤
        ((d : ℝ) - 1) / (2 * (i.1.1 : ℝ)) *
          (1 +
            2 * (((2 * L + 4 * D +
              mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
              (mckayWormaldLSwitchingResidual i : ℝ)) := by
    apply hraw.2.trans
    apply mul_le_mul_of_nonneg_left
    · linarith [hupperCorrection]
    · exact hmain
  exact ⟨hlower, hupper⟩

/-- Real algebra for the relative `d`-switching error: if `N ≤ 2R` and `E ≤ N (d - 1) B`, then
`E / ((d - 1)² R²) ≤ 2B / ((d - 1) R)`. -/
theorem mckayWormaldDSwitching_lowerError_normalized_le_of_factor_bound
    {N d R B E : ℝ}
    (hd1 : 0 < d - 1)
    (hR : 0 < R)
    (hN : N ≤ 2 * R)
    (hB : 0 ≤ B)
    (hE : E ≤ N * (d - 1) * B) :
    E / ((d - 1) ^ 2 * R ^ 2) ≤
      2 * B / ((d - 1) * R) := by
  have hden : 0 < (d - 1) ^ 2 * R ^ 2 := by
    positivity
  have hden' : 0 < (d - 1) * R ^ 2 := by
    positivity
  have hNB : N * B ≤ (2 * R) * B :=
    mul_le_mul_of_nonneg_right hN hB
  have hfirst :
      E / ((d - 1) ^ 2 * R ^ 2) ≤
        (N * (d - 1) * B) /
          ((d - 1) ^ 2 * R ^ 2) :=
    div_le_div_of_nonneg_right hE (le_of_lt hden)
  have hcancel :
      (N * (d - 1) * B) /
          ((d - 1) ^ 2 * R ^ 2) =
        (N * B) / ((d - 1) * R ^ 2) := by
    field_simp [ne_of_gt hd1, ne_of_gt hR]
  have hmiddle :
      (N * B) / ((d - 1) * R ^ 2) ≤
        ((2 * R) * B) / ((d - 1) * R ^ 2) :=
    (div_le_div_iff_of_pos_right hden').2 hNB
  have hcancel' :
      ((2 * R) * B) / ((d - 1) * R ^ 2) =
        2 * B / ((d - 1) * R) := by
    field_simp [ne_of_gt hd1, ne_of_gt hR]
  calc
    E / ((d - 1) ^ 2 * R ^ 2) ≤
        (N * (d - 1) * B) /
          ((d - 1) ^ 2 * R ^ 2) := hfirst
    _ = (N * B) / ((d - 1) * R ^ 2) := hcancel
    _ ≤ ((2 * R) * B) / ((d - 1) * R ^ 2) := hmiddle
    _ = 2 * B / ((d - 1) * R) := hcancel'

end
end
end Games.FeigeKilian

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The residual port count `nd - 2 ell - 4 delta` of the class `(ell, delta, 0)`, as used for the
`d`-switching. -/
def mckayWormaldDSwitchingResidual {n d : ℕ}
    (i : mckayWormaldClassIndex n d) : ℕ :=
  n * d - 2 * i.1.1 - 4 * i.2.1.1

/-- The coefficient `11d + 4d²` of the collision term in the forward `d`-switching bound. -/
def mckayWormaldDSwitchingCollisionCoefficient (d : ℕ) : ℕ :=
  11 * d + 4 * d ^ 2

/-- The collision error in the bound on the number of forward `d`-switchings out of a class. -/
def mckayWormaldDSwitchingForwardError {n d : ℕ}
    (i : mckayWormaldClassIndex n d) : ℕ :=
  11 * (4 * i.2.1.1) * d * mckayWormaldDSwitchingResidual i +
    4 * (4 * i.2.1.1) * d ^ 2 * mckayWormaldDSwitchingResidual i

/-- The error in the bound on the number of reverse `d`-switchings into a class. -/
def mckayWormaldDSwitchingReverseError {n d : ℕ}
    (i : mckayWormaldClassIndex n d) : ℕ :=
  n * d * (d - 1) * (d * (d - 1)) +
    8 * (n * d * (d - 1)) * d ^ 2 +
    3 * (n * d * (d - 1)) * d ^ 3 +
    2 * (2 * i.1.1) * (d * (d - 1)) *
      (n * d * (d - 1)) +
    6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
    8 * (4 * (i.2.1.1 - 1)) * d *
      (n * d * (d - 1))

/-- Real-algebra normalization of the lower `d`-switching bound: for `0 < R ≤ nd`,
`((nd(d-1))² - E) / (4 delta R²)` is at least `(d - 1)² / (4 delta)` times
`1 - E / ((d - 1)² R²)`. -/
theorem mckayWormaldDSwitching_lowerEndpoint_normalized
    {n d delta R E : ℝ}
    (hd : 1 < d)
    (hdelta : 0 < delta)
    (hR : 0 < R)
    (hRle : R ≤ n * d) :
    ((d - 1) ^ 2 / (4 * delta)) *
        (1 - E / ((d - 1) ^ 2 * R ^ 2)) ≤
      ((n * d * (d - 1)) ^ 2 - E) /
        (4 * delta * R ^ 2) := by
  have hd1 : 0 < d - 1 := by
    linarith
  have hden : 0 < 4 * delta * R ^ 2 := by
    positivity
  have hnd : 0 ≤ n * d := by
    linarith
  have hsq : R ^ 2 ≤ (n * d) ^ 2 := by
    nlinarith [hRle]
  have hmain :
      (d - 1) ^ 2 * R ^ 2 ≤
        (n * d * (d - 1)) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (d - 1))
      (sub_nonneg.mpr hsq)]
  apply (le_div_iff₀ hden).2
  field_simp [ne_of_gt hdelta, ne_of_gt hd1, ne_of_gt hR]
  nlinarith [hmain]

/-- Real-algebra normalization of the upper `d`-switching bound, using
`nd = R + 2 ell + 4 delta`: the bound equals `(d - 1)² / (4 delta)` times one plus an explicit
relative correction. -/
theorem mckayWormaldDSwitching_upperEndpoint_normalized
    {n d ell delta R C : ℝ}
    (hdelta : 0 < delta)
    (hR : 0 < R)
    (hRC : 0 < R - C)
    (hrel : n * d = R + 2 * ell + 4 * delta) :
    (n * d * (d - 1)) ^ 2 /
          (4 * delta * R ^ 2 - 4 * delta * R * C) =
      ((d - 1) ^ 2 / (4 * delta)) *
        (1 + ((2 * (2 * ell + 4 * delta) + C) * R +
          (2 * ell + 4 * delta) ^ 2) /
          (R * (R - C))) := by
  have hdelta0 : delta ≠ 0 := ne_of_gt hdelta
  have hR0 : R ≠ 0 := ne_of_gt hR
  have hRC0 : R - C ≠ 0 := ne_of_gt hRC
  field_simp [hdelta0, hR0, hRC0]
  have hrel2 :
      n ^ 2 * d ^ 2 = (R + 2 * ell + 4 * delta) ^ 2 := by
    calc
      n ^ 2 * d ^ 2 = (n * d) ^ 2 := by ring
      _ = (R + 2 * ell + 4 * delta) ^ 2 := by rw [hrel]
  rw [hrel2]
  ring

set_option maxHeartbeats 2400000 in
/-- The `d`-switching ratio bounds: for a class `i` with `delta > 0` double links and no triple
links, the ratio `|C_i| / |C_i'|` (with `i'` the class with one double link fewer) lies between
`(d - 1)² / (4 delta)` times `1 - E_rev / ((d - 1)² R²)` and `(d - 1)² / (4 delta)` times `1 +` an
explicit forward correction over `R (R - c_d)`. -/
theorem mckayWormaldDSwitching_adjacentClass_ratio_relative_bounds
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.1.1)
    (hzero : i.2.2.1 = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hd : 2 ≤ d)
    (hres : mckayWormaldDSwitchingCollisionCoefficient d <
      mckayWormaldDSwitchingResidual i) :
    ((d : ℝ) - 1) ^ 2 / (4 * (i.2.1.1 : ℝ)) *
        (1 - (mckayWormaldDSwitchingReverseError i : ℝ) /
          (((d : ℝ) - 1) ^ 2 *
            (mckayWormaldDSwitchingResidual i : ℝ) ^ 2)) ≤
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexDoublePred i)) : ℝ) ∧
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexDoublePred i)) : ℝ) ≤
        ((d : ℝ) - 1) ^ 2 / (4 * (i.2.1.1 : ℝ)) *
          (1 + (((2 * (2 * i.1.1 + 4 * i.2.1.1) +
              mckayWormaldDSwitchingCollisionCoefficient d) *
              mckayWormaldDSwitchingResidual i +
              (2 * i.1.1 + 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) /
            ((mckayWormaldDSwitchingResidual i : ℝ) *
              ((mckayWormaldDSwitchingResidual i -
                mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ))) := by
  have hC : mckayWormaldDSwitchingCollisionCoefficient d <
      mckayWormaldDSwitchingResidual i := hres
  have hR : 0 < mckayWormaldDSwitchingResidual i :=
    lt_of_le_of_lt (Nat.zero_le _) hC
  have hRC : 0 < mckayWormaldDSwitchingResidual i -
      mckayWormaldDSwitchingCollisionCoefficient d :=
    Nat.sub_pos_of_lt hC
  have hsum : 2 * i.1.1 + 4 * i.2.1.1 ≤ n * d := by
    dsimp [mckayWormaldDSwitchingResidual] at hR
    omega
  have hrelN : n * d = mckayWormaldDSwitchingResidual i +
      2 * i.1.1 + 4 * i.2.1.1 := by
    dsimp [mckayWormaldDSwitchingResidual]
    omega
  have hrelR : (n : ℝ) * d =
      (mckayWormaldDSwitchingResidual i : ℝ) +
        2 * i.1.1 + 4 * i.2.1.1 := by
    exact_mod_cast hrelN
  have hforward :
      0 < 4 * i.2.1.1 *
          (mckayWormaldDSwitchingResidual i) ^ 2 -
        mckayWormaldDSwitchingForwardError i := by
    have h0 :=
      mckayWormaldDSwitching_forwardBound_pos_of_residual_large i hi
        (by simpa [mckayWormaldDSwitchingCollisionCoefficient,
          mckayWormaldDSwitchingResidual] using hres)
    simpa [mckayWormaldDSwitchingForwardError,
      mckayWormaldDSwitchingResidual] using h0
  have hElt : mckayWormaldDSwitchingForwardError i <
      4 * i.2.1.1 *
        (mckayWormaldDSwitchingResidual i) ^ 2 :=
    Nat.sub_pos_iff_lt.mp hforward
  have hden :
      ((4 * i.2.1.1 *
          (mckayWormaldDSwitchingResidual i) ^ 2 -
        mckayWormaldDSwitchingForwardError i : ℕ) : ℝ) =
        (4 * i.2.1.1 : ℝ) *
            (mckayWormaldDSwitchingResidual i : ℝ) ^ 2 -
          (4 * i.2.1.1 : ℝ) *
            (mckayWormaldDSwitchingResidual i : ℝ) *
            (mckayWormaldDSwitchingCollisionCoefficient d : ℝ) := by
    rw [Nat.cast_sub (Nat.le_of_lt hElt)]
    push_cast
    unfold mckayWormaldDSwitchingForwardError
      mckayWormaldDSwitchingCollisionCoefficient
    push_cast
    ring
  have hnum :
      (((n * d * (d - 1)) ^ 2 : ℕ) : ℝ) =
        ((n : ℝ) * d * ((d : ℝ) - 1)) ^ 2 := by
    simp only [Nat.cast_pow, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ d)]
    ring
  have hRCr : (0 : ℝ) <
      (mckayWormaldDSwitchingResidual i : ℝ) -
        (mckayWormaldDSwitchingCollisionCoefficient d : ℝ) := by
    rw [← Nat.cast_sub (Nat.le_of_lt hC)]
    exact_mod_cast hRC
  have hupperEq :
      (((n * d * (d - 1)) ^ 2 : ℕ) : ℝ) /
          ((4 * i.2.1.1 *
              (mckayWormaldDSwitchingResidual i) ^ 2 -
            mckayWormaldDSwitchingForwardError i : ℕ) : ℝ) =
        ((d : ℝ) - 1) ^ 2 / (4 * (i.2.1.1 : ℝ)) *
          (1 + (((2 * (2 * i.1.1 + 4 * i.2.1.1) +
              mckayWormaldDSwitchingCollisionCoefficient d) *
              mckayWormaldDSwitchingResidual i +
              (2 * i.1.1 + 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) /
            ((mckayWormaldDSwitchingResidual i : ℝ) *
              ((mckayWormaldDSwitchingResidual i -
                mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ))) := by
    rw [hden, hnum, Nat.cast_sub (Nat.le_of_lt hC)]
    push_cast
    have hdeltaR : (0 : ℝ) < (i.2.1.1 : ℝ) := by
      exact_mod_cast hi
    have hRR : (0 : ℝ) <
        (mckayWormaldDSwitchingResidual i : ℝ) := by
      exact_mod_cast hR
    exact mckayWormaldDSwitching_upperEndpoint_normalized
      hdeltaR hRR hRCr hrelR
  have hincUpper :=
    mckayWormaldDSwitching_adjacentClass_incidence_le i hi hzero
  have hleft :
      0 < Fintype.card (mckayWormaldConfigurationClass i) *
          (4 * i.2.1.1 *
              (mckayWormaldDSwitchingResidual i) ^ 2 -
            mckayWormaldDSwitchingForwardError i) :=
    Nat.mul_pos hcard hforward
  have hinc' :
      Fintype.card (mckayWormaldConfigurationClass i) *
          (4 * i.2.1.1 *
              (mckayWormaldDSwitchingResidual i) ^ 2 -
            mckayWormaldDSwitchingForwardError i) ≤
        Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexDoublePred i)) *
          (n * d * (d - 1)) ^ 2 := by
    simpa [mckayWormaldDSwitchingForwardError,
      mckayWormaldDSwitchingResidual] using hincUpper
  have hright :
      0 < Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexDoublePred i)) *
          (n * d * (d - 1)) ^ 2 :=
    lt_of_lt_of_le hleft hinc'
  have hpred :
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexDoublePred i)) := by
    by_contra h
    have hpred0 :
        Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexDoublePred i)) = 0 :=
      Nat.eq_zero_of_not_pos h
    simp [hpred0] at hright
  have hforwardInitial :
      0 < 4 * i.2.1.1 *
        (mckayWormaldDSwitchingResidual i) ^ 2 :=
    lt_of_lt_of_le hforward (Nat.sub_le _ _)
  have hlower :=
    mckayWormaldDSwitching_adjacentClass_ratio_ge i hi hzero hpred
      hforwardInitial
  change
      (((n * d * (d - 1)) ^ 2 -
        mckayWormaldDSwitchingReverseError i : ℕ) : ℝ) /
          ((4 * i.2.1.1 *
            (mckayWormaldDSwitchingResidual i) ^ 2 : ℕ) : ℝ) ≤
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexDoublePred i)) : ℝ) at hlower
  have hupper :=
    mckayWormaldDSwitching_adjacentClass_ratio_le i hi hzero hcard
      (by simpa [mckayWormaldDSwitchingCollisionCoefficient,
        mckayWormaldDSwitchingResidual] using hres)
  change
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexDoublePred i)) : ℝ) ≤
        (((n * d * (d - 1)) ^ 2 : ℕ) : ℝ) /
          ((4 * i.2.1.1 *
              (mckayWormaldDSwitchingResidual i) ^ 2 -
            mckayWormaldDSwitchingForwardError i : ℕ) : ℝ) at hupper
  have hdenPos : (0 : ℝ) <
      (4 * (i.2.1.1 : ℝ)) *
        (mckayWormaldDSwitchingResidual i : ℝ) ^ 2 := by
    positivity
  have hsubCast :
      ((n : ℝ) * d * ((d : ℝ) - 1)) ^ 2 -
          (mckayWormaldDSwitchingReverseError i : ℝ) ≤
        (((n * d * (d - 1)) ^ 2 -
          mckayWormaldDSwitchingReverseError i : ℕ) : ℝ) := by
    have hsubCastNat :
        (((n * d * (d - 1)) ^ 2 : ℕ) : ℝ) -
            (mckayWormaldDSwitchingReverseError i : ℝ) ≤
          (((n * d * (d - 1)) ^ 2 -
              mckayWormaldDSwitchingReverseError i : ℕ) : ℝ) := by
      by_cases hE : mckayWormaldDSwitchingReverseError i ≤
          (n * d * (d - 1)) ^ 2
      · rw [Nat.cast_sub hE]
      · have hNE : (n * d * (d - 1)) ^ 2 -
            mckayWormaldDSwitchingReverseError i = 0 :=
          Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hE)
        rw [hNE]
        have hlt : (n * d * (d - 1)) ^ 2 <
            mckayWormaldDSwitchingReverseError i :=
          lt_of_not_ge hE
        have hltR :
            (((n * d * (d - 1)) ^ 2 : ℕ) : ℝ) <
              (mckayWormaldDSwitchingReverseError i : ℝ) := by
          exact_mod_cast hlt
        linarith
    rw [hnum] at hsubCastNat
    exact hsubCastNat
  have hbaseLower :
      ((d : ℝ) - 1) ^ 2 / (4 * (i.2.1.1 : ℝ)) *
          (1 - (mckayWormaldDSwitchingReverseError i : ℝ) /
            (((d : ℝ) - 1) ^ 2 *
              (mckayWormaldDSwitchingResidual i : ℝ) ^ 2)) ≤
        (((n : ℝ) * d * ((d : ℝ) - 1)) ^ 2 -
          (mckayWormaldDSwitchingReverseError i : ℝ)) /
          ((4 * (i.2.1.1 : ℝ)) *
            (mckayWormaldDSwitchingResidual i : ℝ) ^ 2) := by
    have hdeltaR : (0 : ℝ) < (i.2.1.1 : ℝ) := by
      exact_mod_cast hi
    have hRR : (0 : ℝ) <
        (mckayWormaldDSwitchingResidual i : ℝ) := by
      exact_mod_cast hR
    have hnd : (mckayWormaldDSwitchingResidual i : ℝ) ≤
        (n : ℝ) * d := by
      nlinarith [hrelR]
    exact mckayWormaldDSwitching_lowerEndpoint_normalized
      (by exact_mod_cast (show 1 < d by omega))
      hdeltaR hRR hnd
  have hlowerEndpoint :
      ((d : ℝ) - 1) ^ 2 / (4 * (i.2.1.1 : ℝ)) *
          (1 - (mckayWormaldDSwitchingReverseError i : ℝ) /
            (((d : ℝ) - 1) ^ 2 *
              (mckayWormaldDSwitchingResidual i : ℝ) ^ 2)) ≤
        (((n * d * (d - 1)) ^ 2 -
          mckayWormaldDSwitchingReverseError i : ℕ) : ℝ) /
          ((4 * i.2.1.1 *
            (mckayWormaldDSwitchingResidual i) ^ 2 : ℕ) : ℝ) := by
    have hdiv := (div_le_div_iff_of_pos_right hdenPos).2 hsubCast
    rw [show ((4 * i.2.1.1 *
        (mckayWormaldDSwitchingResidual i) ^ 2 : ℕ) : ℝ) =
      (4 * (i.2.1.1 : ℝ)) *
        (mckayWormaldDSwitchingResidual i : ℝ) ^ 2 by
      push_cast
      ring]
    exact hbaseLower.trans hdiv
  constructor
  · exact hlowerEndpoint.trans hlower
  · exact hupper.trans_eq hupperEq

/-- On the rectangle `ell ≤ L`, `delta ≤ D`, the relative reverse error of the `d`-switching ratio
is at most `2 (d(d-1) + 8d² + 3d³ + 4Ld(d-1) + 12Ld + 32Dd) / ((d - 1) R)`. -/
theorem mckayWormaldDSwitching_lowerEndpoint_correction_le_of_rectangle
    {n d L D : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hd : 2 ≤ d)
    (hR : 0 < mckayWormaldDSwitchingResidual i)
    (hloop : i.1.1 ≤ L)
    (hdelta : i.2.1.1 ≤ D)
    (hN : n * d ≤ 2 * mckayWormaldDSwitchingResidual i) :
    (mckayWormaldDSwitchingReverseError i : ℝ) /
        (((d : ℝ) - 1) ^ 2 *
          (mckayWormaldDSwitchingResidual i : ℝ) ^ 2) ≤
      2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
          4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
        (((d : ℝ) - 1) *
          (mckayWormaldDSwitchingResidual i : ℝ)) := by
  have hdelta' : i.2.1.1 - 1 ≤ D :=
    (Nat.sub_le _ _).trans hdelta
  have hfactor :
      mckayWormaldDSwitchingReverseError i =
        (n * d * (d - 1)) *
          (d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
            4 * i.1.1 * d * (d - 1) + 12 * i.1.1 * d +
            32 * (i.2.1.1 - 1) * d) := by
    unfold mckayWormaldDSwitchingReverseError
    ring
  have hfactorBound :
      mckayWormaldDSwitchingReverseError i ≤
        (n * d * (d - 1)) *
          (d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
            4 * L * d * (d - 1) + 12 * L * d + 32 * D * d) := by
    rw [hfactor]
    gcongr
  have hER :
      (mckayWormaldDSwitchingReverseError i : ℝ) ≤
        ((n * d * (d - 1) : ℕ) : ℝ) *
          ((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
            4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ) := by
    exact_mod_cast hfactorBound
  have hEreal :
      (mckayWormaldDSwitchingReverseError i : ℝ) ≤
        ((n * d : ℕ) : ℝ) * ((d : ℝ) - 1) *
          ((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
            4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ) := by
    simpa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d)] using hER
  have hNreal :
      ((n * d : ℕ) : ℝ) ≤
        2 * (mckayWormaldDSwitchingResidual i : ℝ) := by
    exact_mod_cast hN
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have hd1' : (1 : ℝ) < (d : ℝ) := by
      exact_mod_cast (show 1 < d by omega)
    linarith
  have hB : (0 : ℝ) ≤
      ((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
        4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ) := by
    positivity
  exact mckayWormaldDSwitching_lowerError_normalized_le_of_factor_bound
    hd1 (by exact_mod_cast hR) hNreal hB hEreal

set_option maxHeartbeats 1200000 in
/-- The `d`-switching ratio bounds made uniform on the rectangle `ell ≤ L`, `delta ≤ D`: the ratio
`|C_i| / |C_i'|` lies between `(d - 1)² / (4 delta)` times one minus the uniform reverse error
and `(d - 1)² / (4 delta)` times `1 + 2 (6L + 12D + c_d) / R`. -/
theorem mckayWormaldDSwitching_adjacentClass_ratio_uniform_bounds
    {n d L D : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.1.1)
    (hzero : i.2.2.1 = 0)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hd : 2 ≤ d)
    (hres : mckayWormaldDSwitchingCollisionCoefficient d <
      mckayWormaldDSwitchingResidual i)
    (hR : 0 < mckayWormaldDSwitchingResidual i)
    (hloop : i.1.1 ≤ L)
    (hdelta : i.2.1.1 ≤ D)
    (hN : n * d ≤ 2 * mckayWormaldDSwitchingResidual i)
    (hCcap : 2 * mckayWormaldDSwitchingCollisionCoefficient d ≤
      mckayWormaldDSwitchingResidual i) :
    ((d : ℝ) - 1) ^ 2 / (4 * (i.2.1.1 : ℝ)) *
        (1 -
          2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
            4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
            (((d : ℝ) - 1) *
              (mckayWormaldDSwitchingResidual i : ℝ))) ≤
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexDoublePred i)) : ℝ) ∧
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexDoublePred i)) : ℝ) ≤
        ((d : ℝ) - 1) ^ 2 / (4 * (i.2.1.1 : ℝ)) *
          (1 +
            2 * (((6 * L + 12 * D +
              mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
              (mckayWormaldDSwitchingResidual i : ℝ)) := by
  have hraw :=
    mckayWormaldDSwitching_adjacentClass_ratio_relative_bounds
      i hi hzero hcard hd hres
  have herr :=
    mckayWormaldDSwitching_lowerEndpoint_correction_le_of_rectangle
      i hd hR hloop hdelta hN
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    have hd1' : (1 : ℝ) < (d : ℝ) := by
      exact_mod_cast (show 1 < d by omega)
    linarith
  have hmain : 0 ≤
      ((d : ℝ) - 1) ^ 2 / (4 * (i.2.1.1 : ℝ)) := by
    have hdeltaR : (0 : ℝ) < (i.2.1.1 : ℝ) := by
      exact_mod_cast hi
    positivity
  have hlowerError :
      1 -
          2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
            4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
            (((d : ℝ) - 1) *
              (mckayWormaldDSwitchingResidual i : ℝ)) ≤
        1 -
          (mckayWormaldDSwitchingReverseError i : ℝ) /
            (((d : ℝ) - 1) ^ 2 *
              (mckayWormaldDSwitchingResidual i : ℝ) ^ 2) := by
    linarith
  have hlower :
      ((d : ℝ) - 1) ^ 2 / (4 * (i.2.1.1 : ℝ)) *
          (1 -
            2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
              4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
              (((d : ℝ) - 1) *
                (mckayWormaldDSwitchingResidual i : ℝ))) ≤
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexDoublePred i)) : ℝ) :=
    (mul_le_mul_of_nonneg_left hlowerError hmain).trans hraw.1
  have hRreal :
      (0 : ℝ) < mckayWormaldDSwitchingResidual i := by
    exact_mod_cast hR
  have hNreal :
      ((n * d : ℕ) : ℝ) ≤
        2 * (mckayWormaldDSwitchingResidual i : ℝ) := by
    exact_mod_cast hN
  have hCreal : (0 : ℝ) ≤
      mckayWormaldDSwitchingCollisionCoefficient d := by
    positivity
  have hCcapReal :
      2 * (mckayWormaldDSwitchingCollisionCoefficient d : ℝ) ≤
        (mckayWormaldDSwitchingResidual i : ℝ) := by
    exact_mod_cast hCcap
  have hrelN :
      n * d = mckayWormaldDSwitchingResidual i +
        2 * i.1.1 + 4 * i.2.1.1 := by
    have hR' := hR
    dsimp [mckayWormaldDSwitchingResidual] at hR'
    dsimp [mckayWormaldDSwitchingResidual]
    omega
  have hrelR :
      ((n * d : ℕ) : ℝ) =
        (mckayWormaldDSwitchingResidual i : ℝ) +
          ((2 * i.1.1 + 4 * i.2.1.1 : ℕ) : ℝ) := by
    have h := congrArg (fun x : ℕ => (x : ℝ)) hrelN
    simpa [Nat.cast_add, Nat.cast_mul, add_assoc] using h
  have hSreal : (0 : ℝ) ≤
      ((2 * i.1.1 + 4 * i.2.1.1 : ℕ) : ℝ) := by
    positivity
  have hupperCapacity :=
    mckayWormaldDSwitching_upperEndpoint_correction_le_of_capacity
      (N := ((n * d : ℕ) : ℝ))
      (S := ((2 * i.1.1 + 4 * i.2.1.1 : ℕ) : ℝ))
      (R := (mckayWormaldDSwitchingResidual i : ℝ))
      (C := (mckayWormaldDSwitchingCollisionCoefficient d : ℝ))
      hRreal hSreal hrelR hNreal hCreal hCcapReal
  have hupperCapacity' :
      (((2 * (2 * i.1.1 + 4 * i.2.1.1) +
          mckayWormaldDSwitchingCollisionCoefficient d) *
          mckayWormaldDSwitchingResidual i +
          (2 * i.1.1 + 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) /
          ((mckayWormaldDSwitchingResidual i : ℝ) *
            ((mckayWormaldDSwitchingResidual i -
              mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) ≤
        2 * (3 * (((2 * i.1.1 + 4 * i.2.1.1 : ℕ) : ℝ)) +
          (mckayWormaldDSwitchingCollisionCoefficient d : ℝ)) /
          (mckayWormaldDSwitchingResidual i : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (Nat.le_of_lt hres), mul_assoc] using hupperCapacity
  have hSbound :
      2 * i.1.1 + 4 * i.2.1.1 ≤ 2 * L + 4 * D := by
    gcongr
  have hSboundReal :
      ((2 * i.1.1 + 4 * i.2.1.1 : ℕ) : ℝ) ≤
        ((2 * L + 4 * D : ℕ) : ℝ) := by
    exact_mod_cast hSbound
  have hSboundScaled :
      3 * ((2 * i.1.1 + 4 * i.2.1.1 : ℕ) : ℝ) ≤
        ((6 * L + 12 * D : ℕ) : ℝ) := by
    calc
      3 * ((2 * i.1.1 + 4 * i.2.1.1 : ℕ) : ℝ) ≤
          3 * ((2 * L + 4 * D : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hSboundReal (by norm_num)
      _ = ((6 * L + 12 * D : ℕ) : ℝ) := by
        push_cast
        ring
  have hSboundScaled' :
      3 * (2 * (i.1.1 : ℝ) + 4 * (i.2.1.1 : ℝ)) ≤
        6 * (L : ℝ) + 12 * (D : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_mul] using hSboundScaled
  have hupperRect :
      2 * (3 * (((2 * i.1.1 + 4 * i.2.1.1 : ℕ) : ℝ)) +
          (mckayWormaldDSwitchingCollisionCoefficient d : ℝ)) /
          (mckayWormaldDSwitchingResidual i : ℝ) ≤
        2 * (((6 * L + 12 * D +
          mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
          (mckayWormaldDSwitchingResidual i : ℝ) := by
    apply (div_le_div_iff_of_pos_right hRreal).2
    push_cast
    gcongr
  have hupperCorrection :
      (((2 * (2 * i.1.1 + 4 * i.2.1.1) +
          mckayWormaldDSwitchingCollisionCoefficient d) *
          mckayWormaldDSwitchingResidual i +
          (2 * i.1.1 + 4 * i.2.1.1) ^ 2 : ℕ) : ℝ) /
          ((mckayWormaldDSwitchingResidual i : ℝ) *
            ((mckayWormaldDSwitchingResidual i -
              mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) ≤
        2 * (((6 * L + 12 * D +
          mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
          (mckayWormaldDSwitchingResidual i : ℝ) :=
    hupperCapacity'.trans hupperRect
  have hupper :
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexDoublePred i)) : ℝ) ≤
        ((d : ℝ) - 1) ^ 2 / (4 * (i.2.1.1 : ℝ)) *
          (1 +
            2 * (((6 * L + 12 * D +
              mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
              (mckayWormaldDSwitchingResidual i : ℝ)) := by
    apply hraw.2.trans
    apply mul_le_mul_of_nonneg_left
    · linarith [hupperCorrection]
    · exact hmain
  exact ⟨hlower, hupper⟩

/-- Telescoping consecutive ratios: if `0 < classMass j` for `j ≤ ell` and each ratio
`classMass (j + 1) / classMass j` lies in `[lower j, upper j]` with nonnegative endpoints, then
`classMass ell / classMass 0` lies between `∏ lower j` and `∏ upper j`.  It is applied to the
class masses `|C_(j, delta, 0)|` with the one-step switching bounds. -/
theorem mckayWormaldLSwitching_class_ratio_chain_bounds
    {ell : ℕ} (classMass lower upper : ℕ → ℝ)
    (hcard : ∀ j ≤ ell, 0 < classMass j)
    (hlower : ∀ j < ell, lower j ≤ classMass (j + 1) / classMass j)
    (hupper : ∀ j < ell, classMass (j + 1) / classMass j ≤ upper j)
    (hlower_nonneg : ∀ j < ell, 0 ≤ lower j)
    (hupper_nonneg : ∀ j < ell, 0 ≤ upper j) :
    (∏ j ∈ Finset.range ell, lower j) ≤ classMass ell / classMass 0 ∧
      classMass ell / classMass 0 ≤
        ∏ j ∈ Finset.range ell, upper j := by
  have hlow : ∀ m ≤ ell,
      (∏ j ∈ Finset.range m, lower j) ≤ classMass m / classMass 0 := by
    intro m hm
    induction m with
    | zero =>
        have hzero : 0 < classMass 0 := hcard 0 (by omega)
        simp [ne_of_gt hzero]
    | succ m ih =>
        have hmell : m < ell := by omega
        have hcm : 0 < classMass m := hcard m (by omega)
        have hc0 : 0 < classMass 0 := hcard 0 (by omega)
        have hratio_nonneg : 0 ≤ classMass m / classMass 0 :=
          le_of_lt (div_pos hcm hc0)
        have hstep :
            lower m * (classMass m / classMass 0) ≤
              (classMass (m + 1) / classMass m) *
                (classMass m / classMass 0) :=
          mul_le_mul_of_nonneg_right (hlower m hmell) hratio_nonneg
        have hcancel :
            (classMass (m + 1) / classMass m) *
                (classMass m / classMass 0) =
              classMass (m + 1) / classMass 0 := by
          field_simp [ne_of_gt hcm, ne_of_gt hc0]
        rw [Finset.prod_range_succ]
        calc
          (∏ j ∈ Finset.range m, lower j) * lower m =
              lower m * (∏ j ∈ Finset.range m, lower j) := by ring
          _ ≤ lower m * (classMass m / classMass 0) :=
            mul_le_mul_of_nonneg_left (ih (by omega))
              (hlower_nonneg m hmell)
          _ ≤ (classMass (m + 1) / classMass m) *
                (classMass m / classMass 0) := hstep
          _ = classMass (m + 1) / classMass 0 := hcancel
  have hupp : ∀ m ≤ ell,
      classMass m / classMass 0 ≤
        ∏ j ∈ Finset.range m, upper j := by
    intro m hm
    induction m with
    | zero =>
        have hzero : 0 < classMass 0 := hcard 0 (by omega)
        simp [ne_of_gt hzero]
    | succ m ih =>
        have hmell : m < ell := by omega
        have hcm : 0 < classMass m := hcard m (by omega)
        have hc0 : 0 < classMass 0 := hcard 0 (by omega)
        have hratio_nonneg : 0 ≤ classMass m / classMass 0 :=
          le_of_lt (div_pos hcm hc0)
        have hstep :
            (classMass (m + 1) / classMass m) *
                (classMass m / classMass 0) ≤
              upper m * (classMass m / classMass 0) :=
          mul_le_mul_of_nonneg_right (hupper m hmell) hratio_nonneg
        have hcancel :
            (classMass (m + 1) / classMass m) *
                (classMass m / classMass 0) =
              classMass (m + 1) / classMass 0 := by
          field_simp [ne_of_gt hcm, ne_of_gt hc0]
        rw [Finset.prod_range_succ]
        calc
          classMass (m + 1) / classMass 0 =
              (classMass (m + 1) / classMass m) *
                (classMass m / classMass 0) := hcancel.symm
          _ ≤ upper m * (classMass m / classMass 0) := hstep
          _ ≤ upper m * (∏ j ∈ Finset.range m, upper j) :=
            mul_le_mul_of_nonneg_left (ih (by omega))
              (hupper_nonneg m hmell)
          _ = (∏ j ∈ Finset.range m, upper j) * upper m := by ring
  exact ⟨hlow ell le_rfl, hupp ell le_rfl⟩

set_option maxHeartbeats 1200000 in
/-- The loop chain at fixed `delta`: along classes `idx 0, …, idx ell` without triple links in the
rectangle, each obtained from the next by removing one loop, the ratio
`|C_(idx ell)| / |C_(idx 0)|` lies between the products of the uniform lower and upper
`l`-switching factors. -/
theorem mckayWormaldLSwitching_class_ratio_chain_uniform_bounds
    {n d ell L D : ℕ}
    (idx : ℕ → mckayWormaldClassIndex n d)
    (hd : 2 ≤ d)
    (hpred : ∀ j < ell,
      mckayWormaldClassIndexPred (idx (j + 1)) = idx j)
    (hloop_pos : ∀ j < ell, 0 < (idx (j + 1)).1.1)
    (hzero : ∀ j ≤ ell, (idx j).2.2.1 = 0)
    (hcard : ∀ j ≤ ell,
      0 < Fintype.card (mckayWormaldConfigurationClass (idx j)))
    (hrect : ∀ j ≤ ell,
      (idx j).1.1 ≤ L ∧
        (idx j).2.1.1 ≤ D ∧
        mckayWormaldLSwitchingCollisionCoefficient d <
          mckayWormaldLSwitchingResidual (idx j) ∧
        n * d ≤ 2 * mckayWormaldLSwitchingResidual (idx j) ∧
        2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
          mckayWormaldLSwitchingResidual (idx j))
    (hlower_factor : ∀ j < ell,
      0 ≤ 1 -
        4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
          (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ)) :
    (∏ j ∈ Finset.range ell,
      ((d : ℝ) - 1) / (2 * ((idx (j + 1)).1.1 : ℝ)) *
        (1 -
          4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
            (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ))) ≤
        (Fintype.card (mckayWormaldConfigurationClass (idx ell)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ) ∧
      (Fintype.card (mckayWormaldConfigurationClass (idx ell)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ) ≤
        (∏ j ∈ Finset.range ell,
          ((d : ℝ) - 1) / (2 * ((idx (j + 1)).1.1 : ℝ)) *
            (1 +
              2 * (((2 * L + 4 * D +
                mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
                (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ))) := by
  let classMass : ℕ → ℝ := fun j =>
    (Fintype.card (mckayWormaldConfigurationClass (idx j)) : ℝ)
  let lower : ℕ → ℝ := fun j =>
    ((d : ℝ) - 1) / (2 * ((idx (j + 1)).1.1 : ℝ)) *
      (1 -
        4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
          (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ))
  let upper : ℕ → ℝ := fun j =>
    ((d : ℝ) - 1) / (2 * ((idx (j + 1)).1.1 : ℝ)) *
      (1 +
        2 * (((2 * L + 4 * D +
          mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
          (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ))
  have hcard' : ∀ j ≤ ell, 0 < classMass j := by
    intro j hj
    dsimp [classMass]
    exact_mod_cast hcard j hj
  have hlower' : ∀ j < ell,
      lower j ≤ classMass (j + 1) / classMass j := by
    intro j hj
    rcases hrect (j + 1) (by omega) with ⟨hloop, hdelta, hres, hN, hCcap⟩
    have hR : 0 < mckayWormaldLSwitchingResidual (idx (j + 1)) :=
      lt_of_le_of_lt (Nat.zero_le _) hres
    have hstep :=
      mckayWormaldLSwitching_adjacentClass_ratio_uniform_bounds
        (idx (j + 1)) (hloop_pos j hj) (hzero (j + 1) (by omega))
        (hcard (j + 1) (by omega)) hd hres hR hloop hdelta hN hCcap
    rw [hpred j hj] at hstep
    dsimp [lower, classMass]
    exact hstep.1
  have hupper' : ∀ j < ell,
      classMass (j + 1) / classMass j ≤ upper j := by
    intro j hj
    rcases hrect (j + 1) (by omega) with ⟨hloop, hdelta, hres, hN, hCcap⟩
    have hR : 0 < mckayWormaldLSwitchingResidual (idx (j + 1)) :=
      lt_of_le_of_lt (Nat.zero_le _) hres
    have hstep :=
      mckayWormaldLSwitching_adjacentClass_ratio_uniform_bounds
        (idx (j + 1)) (hloop_pos j hj) (hzero (j + 1) (by omega))
        (hcard (j + 1) (by omega)) hd hres hR hloop hdelta hN hCcap
    rw [hpred j hj] at hstep
    dsimp [upper, classMass]
    exact hstep.2
  have hlower_nonneg' : ∀ j < ell, 0 ≤ lower j := by
    intro j hj
    dsimp [lower]
    have hmain : 0 ≤
        ((d : ℝ) - 1) / (2 * ((idx (j + 1)).1.1 : ℝ)) := by
      have hd1' : (1 : ℝ) < (d : ℝ) := by
        exact_mod_cast (show 1 < d by omega)
      have hi : (0 : ℝ) < ((idx (j + 1)).1.1 : ℝ) := by
        exact_mod_cast hloop_pos j hj
      positivity
    exact mul_nonneg hmain (hlower_factor j hj)
  have hupper_nonneg' : ∀ j < ell, 0 ≤ upper j := by
    intro j hj
    dsimp [upper]
    rcases hrect (j + 1) (by omega) with ⟨hloop, hdelta, hres, hN, hCcap⟩
    have hR : 0 < mckayWormaldLSwitchingResidual (idx (j + 1)) :=
      lt_of_le_of_lt (Nat.zero_le _) hres
    have hRreal : (0 : ℝ) <
        (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ) := by
      exact_mod_cast hR
    have hi : (0 : ℝ) < ((idx (j + 1)).1.1 : ℝ) := by
      exact_mod_cast hloop_pos j hj
    have hd1' : (1 : ℝ) < (d : ℝ) := by
      exact_mod_cast (show 1 < d by omega)
    positivity
  have hchain :=
    mckayWormaldLSwitching_class_ratio_chain_bounds
      classMass lower upper hcard' hlower' hupper'
        hlower_nonneg' hupper_nonneg'
  simpa [classMass, lower, upper] using hchain

set_option maxHeartbeats 1200000 in
/-- The double-link chain at fixed loop count: along classes `idx 0, …, idx ell` without triple
links in the rectangle, each obtained from the next by removing one double link, the ratio
`|C_(idx ell)| / |C_(idx 0)|` lies between the products of the uniform lower and upper
`d`-switching factors. -/
theorem mckayWormaldDSwitching_class_ratio_chain_uniform_bounds
    {n d ell L D : ℕ}
    (idx : ℕ → mckayWormaldClassIndex n d)
    (hd : 2 ≤ d)
    (hdoublepred : ∀ j < ell,
      mckayWormaldClassIndexDoublePred (idx (j + 1)) = idx j)
    (hdelta_pos : ∀ j < ell, 0 < (idx (j + 1)).2.1.1)
    (hzero : ∀ j ≤ ell, (idx j).2.2.1 = 0)
    (hcard : ∀ j ≤ ell,
      0 < Fintype.card (mckayWormaldConfigurationClass (idx j)))
    (hrect : ∀ j ≤ ell,
      (idx j).1.1 ≤ L ∧
        (idx j).2.1.1 ≤ D ∧
        mckayWormaldDSwitchingCollisionCoefficient d <
          mckayWormaldDSwitchingResidual (idx j) ∧
        n * d ≤ 2 * mckayWormaldDSwitchingResidual (idx j) ∧
        2 * mckayWormaldDSwitchingCollisionCoefficient d ≤
          mckayWormaldDSwitchingResidual (idx j))
    (hlower_factor : ∀ j < ell,
      0 ≤ 1 -
        2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
          4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
          (((d : ℝ) - 1) *
            (mckayWormaldDSwitchingResidual (idx (j + 1)) : ℝ))) :
    (∏ j ∈ Finset.range ell,
      ((d : ℝ) - 1) ^ 2 / (4 * ((idx (j + 1)).2.1.1 : ℝ)) *
        (1 -
          2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
            4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
            (((d : ℝ) - 1) *
              (mckayWormaldDSwitchingResidual (idx (j + 1)) : ℝ)))) ≤
        (Fintype.card (mckayWormaldConfigurationClass (idx ell)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ) ∧
      (Fintype.card (mckayWormaldConfigurationClass (idx ell)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ) ≤
        (∏ j ∈ Finset.range ell,
          ((d : ℝ) - 1) ^ 2 / (4 * ((idx (j + 1)).2.1.1 : ℝ)) *
            (1 +
              2 * (((6 * L + 12 * D +
                mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
                (mckayWormaldDSwitchingResidual (idx (j + 1)) : ℝ))) := by
  let classMass : ℕ → ℝ := fun j =>
    (Fintype.card (mckayWormaldConfigurationClass (idx j)) : ℝ)
  let lower : ℕ → ℝ := fun j =>
    ((d : ℝ) - 1) ^ 2 / (4 * ((idx (j + 1)).2.1.1 : ℝ)) *
      (1 -
        2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
          4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
          (((d : ℝ) - 1) *
            (mckayWormaldDSwitchingResidual (idx (j + 1)) : ℝ)))
  let upper : ℕ → ℝ := fun j =>
    ((d : ℝ) - 1) ^ 2 / (4 * ((idx (j + 1)).2.1.1 : ℝ)) *
      (1 +
        2 * (((6 * L + 12 * D +
          mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
          (mckayWormaldDSwitchingResidual (idx (j + 1)) : ℝ))
  have hcard' : ∀ j ≤ ell, 0 < classMass j := by
    intro j hj
    dsimp [classMass]
    exact_mod_cast hcard j hj
  have hlower' : ∀ j < ell,
      lower j ≤ classMass (j + 1) / classMass j := by
    intro j hj
    rcases hrect (j + 1) (by omega) with ⟨hloop, hdelta, hres, hN, hCcap⟩
    have hR : 0 < mckayWormaldDSwitchingResidual (idx (j + 1)) :=
      lt_of_le_of_lt (Nat.zero_le _) hres
    have hstep :=
      mckayWormaldDSwitching_adjacentClass_ratio_uniform_bounds
        (idx (j + 1)) (hdelta_pos j hj) (hzero (j + 1) (by omega))
        (hcard (j + 1) (by omega)) hd hres hR hloop hdelta hN hCcap
    rw [hdoublepred j hj] at hstep
    dsimp [lower, classMass]
    exact hstep.1
  have hupper' : ∀ j < ell,
      classMass (j + 1) / classMass j ≤ upper j := by
    intro j hj
    rcases hrect (j + 1) (by omega) with ⟨hloop, hdelta, hres, hN, hCcap⟩
    have hR : 0 < mckayWormaldDSwitchingResidual (idx (j + 1)) :=
      lt_of_le_of_lt (Nat.zero_le _) hres
    have hstep :=
      mckayWormaldDSwitching_adjacentClass_ratio_uniform_bounds
        (idx (j + 1)) (hdelta_pos j hj) (hzero (j + 1) (by omega))
        (hcard (j + 1) (by omega)) hd hres hR hloop hdelta hN hCcap
    rw [hdoublepred j hj] at hstep
    dsimp [upper, classMass]
    exact hstep.2
  have hlower_nonneg' : ∀ j < ell, 0 ≤ lower j := by
    intro j hj
    dsimp [lower]
    have hmain : 0 ≤
        ((d : ℝ) - 1) ^ 2 / (4 * ((idx (j + 1)).2.1.1 : ℝ)) := by
      have hd1' : (1 : ℝ) < (d : ℝ) := by
        exact_mod_cast (show 1 < d by omega)
      have hi : (0 : ℝ) < ((idx (j + 1)).2.1.1 : ℝ) := by
        exact_mod_cast hdelta_pos j hj
      positivity
    exact mul_nonneg hmain (hlower_factor j hj)
  have hupper_nonneg' : ∀ j < ell, 0 ≤ upper j := by
    intro j hj
    dsimp [upper]
    rcases hrect (j + 1) (by omega) with ⟨hloop, hdelta, hres, hN, hCcap⟩
    have hR : 0 < mckayWormaldDSwitchingResidual (idx (j + 1)) :=
      lt_of_le_of_lt (Nat.zero_le _) hres
    have hRreal : (0 : ℝ) <
        (mckayWormaldDSwitchingResidual (idx (j + 1)) : ℝ) := by
      exact_mod_cast hR
    have hi : (0 : ℝ) < ((idx (j + 1)).2.1.1 : ℝ) := by
      exact_mod_cast hdelta_pos j hj
    have hd1' : (1 : ℝ) < (d : ℝ) := by
      exact_mod_cast (show 1 < d by omega)
    positivity
  have hchain :=
    mckayWormaldLSwitching_class_ratio_chain_bounds
      classMass lower upper hcard' hlower' hupper'
        hlower_nonneg' hupper_nonneg'
  simpa [classMass, lower, upper] using hchain

set_option maxHeartbeats 1200000 in
/-- Composition of a double-link chain from `doubleIdx 0` to `doubleIdx delta` with a loop chain
from `loopIdx 0 = doubleIdx delta` to `loopIdx ell`: the ratio
`|C_(loopIdx ell)| / |C_(doubleIdx 0)|` lies between the products of the lower bounds and of the
upper bounds of the two chains. -/
theorem mckayWormald_class_ratio_rectangle_accumulation
    {n d ell delta : ℕ}
    (loopIdx doubleIdx : ℕ → mckayWormaldClassIndex n d)
    (loopLower loopUpper doubleLower doubleUpper : ℕ → ℝ)
    (hjoin : loopIdx 0 = doubleIdx delta)
    (hdouble :
      (∏ j ∈ Finset.range delta, doubleLower j) ≤
          (Fintype.card (mckayWormaldConfigurationClass (doubleIdx delta)) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ) ∧
        (Fintype.card (mckayWormaldConfigurationClass (doubleIdx delta)) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ) ≤
          ∏ j ∈ Finset.range delta, doubleUpper j)
    (hloop :
      (∏ j ∈ Finset.range ell, loopLower j) ≤
          (Fintype.card (mckayWormaldConfigurationClass (loopIdx ell)) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass (loopIdx 0)) : ℝ) ∧
        (Fintype.card (mckayWormaldConfigurationClass (loopIdx ell)) : ℝ) /
            (Fintype.card (mckayWormaldConfigurationClass (loopIdx 0)) : ℝ) ≤
          ∏ j ∈ Finset.range ell, loopUpper j)
    (hdouble_upper_nonneg :
      0 ≤ ∏ j ∈ Finset.range delta, doubleUpper j)
    (hloop_lower_nonneg :
      0 ≤ ∏ j ∈ Finset.range ell, loopLower j)
    (hdouble_zero_pos :
      0 < Fintype.card (mckayWormaldConfigurationClass (doubleIdx 0)))
    (hdouble_mid_pos :
      0 < Fintype.card (mckayWormaldConfigurationClass (doubleIdx delta)))
    (hloop_end_pos :
      0 < Fintype.card (mckayWormaldConfigurationClass (loopIdx ell))) :
    (∏ j ∈ Finset.range delta, doubleLower j) *
          (∏ j ∈ Finset.range ell, loopLower j) ≤
        (Fintype.card (mckayWormaldConfigurationClass (loopIdx ell)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ) ∧
      (Fintype.card (mckayWormaldConfigurationClass (loopIdx ell)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ) ≤
        (∏ j ∈ Finset.range delta, doubleUpper j) *
          (∏ j ∈ Finset.range ell, loopUpper j) := by
  let a : ℝ :=
    (Fintype.card (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ)
  let b : ℝ :=
    (Fintype.card (mckayWormaldConfigurationClass (doubleIdx delta)) : ℝ)
  let c : ℝ :=
    (Fintype.card (mckayWormaldConfigurationClass (loopIdx ell)) : ℝ)
  let m : ℝ :=
    (Fintype.card (mckayWormaldConfigurationClass (loopIdx 0)) : ℝ)
  have hm : m = b := by
    dsimp [m, b]
    exact congrArg (fun x : mckayWormaldClassIndex n d =>
      (Fintype.card (mckayWormaldConfigurationClass x) : ℝ)) hjoin
  have hdouble' :
      (∏ j ∈ Finset.range delta, doubleLower j) ≤ b / a ∧
        b / a ≤ ∏ j ∈ Finset.range delta, doubleUpper j := by
    simpa [a, b] using hdouble
  have hloop' :
      (∏ j ∈ Finset.range ell, loopLower j) ≤ c / m ∧
        c / m ≤ ∏ j ∈ Finset.range ell, loopUpper j := by
    simpa [c, m] using hloop
  have ha : 0 < a := by
    dsimp [a]
    exact_mod_cast hdouble_zero_pos
  have hb : 0 < b := by
    dsimp [b]
    exact_mod_cast hdouble_mid_pos
  have hc : 0 < c := by
    dsimp [c]
    exact_mod_cast hloop_end_pos
  have hm_pos : 0 < m := by
    rw [hm]
    exact hb
  have hba_nonneg : 0 ≤ b / a := by
    exact le_of_lt (div_pos hb ha)
  have hcm_nonneg : 0 ≤ c / m := by
    exact le_of_lt (div_pos hc hm_pos)
  have hquot_eq : b / a * (c / m) = c / a := by
    rw [hm]
    field_simp [ne_of_gt ha, ne_of_gt hb]
  constructor
  · calc
      (∏ j ∈ Finset.range delta, doubleLower j) *
          (∏ j ∈ Finset.range ell, loopLower j) ≤
        (b / a) * (∏ j ∈ Finset.range ell, loopLower j) := by
          exact mul_le_mul_of_nonneg_right hdouble'.1 hloop_lower_nonneg
      _ ≤ (b / a) * (c / m) := by
        exact mul_le_mul_of_nonneg_left hloop'.1 hba_nonneg
      _ = c / a := hquot_eq
  · calc
      c / a = (b / a) * (c / m) := hquot_eq.symm
      _ ≤ (∏ j ∈ Finset.range delta, doubleUpper j) * (c / m) := by
        exact mul_le_mul_of_nonneg_right hdouble'.2 hcm_nonneg
      _ ≤ (∏ j ∈ Finset.range delta, doubleUpper j) *
          (∏ j ∈ Finset.range ell, loopUpper j) := by
        exact mul_le_mul_of_nonneg_left hloop'.2 hdouble_upper_nonneg

/-- `∏_{j < m} (a / (j + 1)) f j = a^m / m! · ∏_{j < m} f j`. -/
theorem mckayWormald_prod_const_div_succ_mul
    (a : ℝ) (f : ℕ → ℝ) (m : ℕ) :
    (∏ j ∈ Finset.range m, a / ((j + 1 : ℕ) : ℝ) * f j) =
      a ^ m / (Nat.factorial m : ℝ) *
        ∏ j ∈ Finset.range m, f j := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ih,
        Nat.factorial_succ]
      field_simp
      norm_num [Nat.cast_add, Nat.cast_mul]
      ring

/-- Along a path whose loop count is the path index, the product of the `l`-switching main factors
`(d - 1) / (2 ell)` times `f j` equals `((d - 1) / 2)^m / m!` times `∏ f j`. -/
theorem mckayWormaldLSwitching_endpoint_product_factorial
    {n d m : ℕ}
    (idx : ℕ → mckayWormaldClassIndex n d)
    (f : ℕ → ℝ)
    (hcoord : ∀ j ≤ m, (idx j).1.1 = j) :
    (∏ j ∈ Finset.range m,
      ((d : ℝ) - 1) / (2 * ((idx (j + 1)).1.1 : ℝ)) * f j) =
      (((d : ℝ) - 1) / 2) ^ m / (Nat.factorial m : ℝ) *
        ∏ j ∈ Finset.range m, f j := by
  calc
    (∏ j ∈ Finset.range m,
        ((d : ℝ) - 1) / (2 * ((idx (j + 1)).1.1 : ℝ)) * f j) =
        ∏ j ∈ Finset.range m,
          (((d : ℝ) - 1) / 2) /
            ((j + 1 : ℕ) : ℝ) * f j := by
      apply Finset.prod_congr rfl
      intro j hj
      have hjm : j < m := Finset.mem_range.mp hj
      rw [hcoord (j + 1) (by omega)]
      field_simp
    _ = (((d : ℝ) - 1) / 2) ^ m / (Nat.factorial m : ℝ) *
        ∏ j ∈ Finset.range m, f j :=
      mckayWormald_prod_const_div_succ_mul (((d : ℝ) - 1) / 2) f m

/-- Along a path whose double-link count is the path index, the product of the `d`-switching main
factors `(d - 1)² / (4 delta)` times `f j` equals `((d - 1)² / 4)^m / m!` times `∏ f j`. -/
theorem mckayWormaldDSwitching_endpoint_product_factorial
    {n d m : ℕ}
    (idx : ℕ → mckayWormaldClassIndex n d)
    (f : ℕ → ℝ)
    (hcoord : ∀ j ≤ m, (idx j).2.1.1 = j) :
    (∏ j ∈ Finset.range m,
      ((d : ℝ) - 1) ^ 2 / (4 * ((idx (j + 1)).2.1.1 : ℝ)) * f j) =
      (((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ) *
        ∏ j ∈ Finset.range m, f j := by
  calc
    (∏ j ∈ Finset.range m,
        ((d : ℝ) - 1) ^ 2 / (4 * ((idx (j + 1)).2.1.1 : ℝ)) * f j) =
        ∏ j ∈ Finset.range m,
          (((d : ℝ) - 1) ^ 2 / 4) /
            ((j + 1 : ℕ) : ℝ) * f j := by
      apply Finset.prod_congr rfl
      intro j hj
      have hjm : j < m := Finset.mem_range.mp hj
      rw [hcoord (j + 1) (by omega)]
      field_simp
    _ = (((d : ℝ) - 1) ^ 2 / 4) ^ m / (Nat.factorial m : ℝ) *
        ∏ j ∈ Finset.range m, f j :=
      mckayWormald_prod_const_div_succ_mul (((d : ℝ) - 1) ^ 2 / 4) f m

/-- The bounds of `mckayWormald_class_ratio_rectangle_accumulation` in factorial form: along chains
whose loop and double-link counts are the path indices, the ratio
`|C_(loopIdx ell)| / |C_(doubleIdx 0)|` lies between
`((d-1)²/4)^delta / delta! · ((d-1)/2)^ell / ell!` times the products of the lower error factors,
and the same main term times the products of the upper error factors. -/
theorem mckayWormald_class_ratio_rectangle_factorial_bounds
    {n d ell delta : ℕ}
    (loopIdx doubleIdx : ℕ → mckayWormaldClassIndex n d)
    (loopLower loopUpper doubleLower doubleUpper : ℕ → ℝ)
    (hloop_coord : ∀ j ≤ ell, (loopIdx j).1.1 = j)
    (hdouble_coord : ∀ j ≤ delta, (doubleIdx j).2.1.1 = j)
    (hrectangle :
      (∏ j ∈ Finset.range delta,
        ((d : ℝ) - 1) ^ 2 /
            (4 * ((doubleIdx (j + 1)).2.1.1 : ℝ)) * doubleLower j) *
          (∏ j ∈ Finset.range ell,
            ((d : ℝ) - 1) /
                (2 * ((loopIdx (j + 1)).1.1 : ℝ)) * loopLower j) ≤
        (Fintype.card (mckayWormaldConfigurationClass (loopIdx ell)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ) ∧
      (Fintype.card (mckayWormaldConfigurationClass (loopIdx ell)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ) ≤
        (∏ j ∈ Finset.range delta,
          ((d : ℝ) - 1) ^ 2 /
              (4 * ((doubleIdx (j + 1)).2.1.1 : ℝ)) * doubleUpper j) *
          (∏ j ∈ Finset.range ell,
            ((d : ℝ) - 1) /
                (2 * ((loopIdx (j + 1)).1.1 : ℝ)) * loopUpper j)) :
    (((d : ℝ) - 1) ^ 2 / 4) ^ delta / (Nat.factorial delta : ℝ) *
          (∏ j ∈ Finset.range delta, doubleLower j) *
        (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
          (∏ j ∈ Finset.range ell, loopLower j) ≤
      (Fintype.card (mckayWormaldConfigurationClass (loopIdx ell)) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ) ∧
      (Fintype.card (mckayWormaldConfigurationClass (loopIdx ell)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ) ≤
        (((d : ℝ) - 1) ^ 2 / 4) ^ delta / (Nat.factorial delta : ℝ) *
            (∏ j ∈ Finset.range delta, doubleUpper j) *
          (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
            (∏ j ∈ Finset.range ell, loopUpper j) := by
  have hdoubleLower :=
    mckayWormaldDSwitching_endpoint_product_factorial
      doubleIdx doubleLower hdouble_coord
  have hdoubleUpper :=
    mckayWormaldDSwitching_endpoint_product_factorial
      doubleIdx doubleUpper hdouble_coord
  have hloopLower :=
    mckayWormaldLSwitching_endpoint_product_factorial
      loopIdx loopLower hloop_coord
  have hloopUpper :=
    mckayWormaldLSwitching_endpoint_product_factorial
      loopIdx loopUpper hloop_coord
  constructor
  · calc
      (((d : ℝ) - 1) ^ 2 / 4) ^ delta / (Nat.factorial delta : ℝ) *
            (∏ j ∈ Finset.range delta, doubleLower j) *
          (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
            (∏ j ∈ Finset.range ell, loopLower j) =
          (∏ j ∈ Finset.range delta,
            ((d : ℝ) - 1) ^ 2 /
                (4 * ((doubleIdx (j + 1)).2.1.1 : ℝ)) * doubleLower j) *
            (∏ j ∈ Finset.range ell,
              ((d : ℝ) - 1) /
                  (2 * ((loopIdx (j + 1)).1.1 : ℝ)) * loopLower j) := by
            rw [hdoubleLower, hloopLower]
            ring
      _ ≤ _ := hrectangle.1
  · calc
      (Fintype.card (mckayWormaldConfigurationClass (loopIdx ell)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ) ≤
          (∏ j ∈ Finset.range delta,
            ((d : ℝ) - 1) ^ 2 /
                (4 * ((doubleIdx (j + 1)).2.1.1 : ℝ)) * doubleUpper j) *
            (∏ j ∈ Finset.range ell,
              ((d : ℝ) - 1) /
                  (2 * ((loopIdx (j + 1)).1.1 : ℝ)) * loopUpper j) := hrectangle.2
      _ = (((d : ℝ) - 1) ^ 2 / 4) ^ delta / (Nat.factorial delta : ℝ) *
            (∏ j ∈ Finset.range delta, doubleUpper j) *
          (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
            (∏ j ∈ Finset.range ell, loopUpper j) := by
            rw [hdoubleUpper, hloopUpper]
            ring

/-- The factorial bound for one class `(ell, delta, 0)`:
`((d-1)²/4)^delta / delta! · ∏_{j < delta} doubleError j · ((d-1)/2)^ell / ell! ·
∏_{j < ell} loopError j`. -/
def mckayWormaldFactorialRectangleEnvelope
    (d : ℕ) (doubleError loopError : ℕ → ℝ)
    (ell delta : ℕ) : ℝ :=
  (((d : ℝ) - 1) ^ 2 / 4) ^ delta / (Nat.factorial delta : ℝ) *
      (∏ j ∈ Finset.range delta, doubleError j) *
    (((d : ℝ) - 1) / 2) ^ ell / (Nat.factorial ell : ℝ) *
      (∏ j ∈ Finset.range ell, loopError j)

/-- Summing pointwise factorial bounds over the rectangle: if every ratio
`|C_(classIdx ell delta)| / |C_(0,0,0)|` with `ell ≤ L`, `delta ≤ D` lies between the lower and
upper factorial envelopes, then so does the sum of the ratios, between the sums of the
envelopes. -/
theorem mckayWormald_class_ratio_factorial_sum_bounds
    {n d L D : ℕ}
    (classIdx : ℕ → ℕ → mckayWormaldNoTripleClassIndex n d)
    (doubleLower doubleUpper loopLower loopUpper : ℕ → ℝ)
    (hpoint :
      ∀ ell ≤ L, ∀ delta ≤ D,
        mckayWormaldFactorialRectangleEnvelope
              d doubleLower loopLower ell delta ≤
            (Fintype.card
                (mckayWormaldConfigurationClass (classIdx ell delta).1) : ℝ) /
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldZeroClassIndex n d)) : ℝ) ∧
          (Fintype.card
                (mckayWormaldConfigurationClass (classIdx ell delta).1) : ℝ) /
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldZeroClassIndex n d)) : ℝ) ≤
            mckayWormaldFactorialRectangleEnvelope
              d doubleUpper loopUpper ell delta) :
    (∑ ell ∈ Finset.range (L + 1),
      ∑ delta ∈ Finset.range (D + 1),
        mckayWormaldFactorialRectangleEnvelope
          d doubleLower loopLower ell delta) ≤
      (∑ ell ∈ Finset.range (L + 1),
        ∑ delta ∈ Finset.range (D + 1),
          (Fintype.card
              (mckayWormaldConfigurationClass (classIdx ell delta).1) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldZeroClassIndex n d)) : ℝ)) ∧
    (∑ ell ∈ Finset.range (L + 1),
      ∑ delta ∈ Finset.range (D + 1),
        (Fintype.card
            (mckayWormaldConfigurationClass (classIdx ell delta).1) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldZeroClassIndex n d)) : ℝ)) ≤
      (∑ ell ∈ Finset.range (L + 1),
        ∑ delta ∈ Finset.range (D + 1),
          mckayWormaldFactorialRectangleEnvelope
            d doubleUpper loopUpper ell delta) := by
  constructor
  · apply Finset.sum_le_sum
    intro ell hell
    have hell' : ell < L + 1 := Finset.mem_range.mp hell
    apply Finset.sum_le_sum
    intro delta hdelta
    have hdelta' : delta < D + 1 := Finset.mem_range.mp hdelta
    exact (hpoint ell (by omega) delta (by omega)).1
  · apply Finset.sum_le_sum
    intro ell hell
    have hell' : ell < L + 1 := Finset.mem_range.mp hell
    apply Finset.sum_le_sum
    intro delta hdelta
    have hdelta' : delta < D + 1 := Finset.mem_range.mp hdelta
    exact (hpoint ell (by omega) delta (by omega)).2

/-- The sum of the factorial envelope over the rectangle factors as the product of a double-link
sum and a loop sum. -/
theorem mckayWormald_factorial_rectangle_sum_factor
    (d L D : ℕ) (doubleError loopError : ℕ → ℝ) :
    (∑ ell ∈ Finset.range (L + 1),
      ∑ delta ∈ Finset.range (D + 1),
        mckayWormaldFactorialRectangleEnvelope
          d doubleError loopError ell delta) =
      (∑ delta ∈ Finset.range (D + 1),
        (((d : ℝ) - 1) ^ 2 / 4) ^ delta /
            (Nat.factorial delta : ℝ) *
          (∏ j ∈ Finset.range delta, doubleError j)) *
        (∑ ell ∈ Finset.range (L + 1),
          (((d : ℝ) - 1) / 2) ^ ell /
              (Nat.factorial ell : ℝ) *
            (∏ j ∈ Finset.range ell, loopError j)) := by
  calc
    (∑ ell ∈ Finset.range (L + 1),
        ∑ delta ∈ Finset.range (D + 1),
          mckayWormaldFactorialRectangleEnvelope
            d doubleError loopError ell delta) =
        ∑ ell ∈ Finset.range (L + 1),
          (∑ delta ∈ Finset.range (D + 1),
            (((d : ℝ) - 1) ^ 2 / 4) ^ delta /
                (Nat.factorial delta : ℝ) *
              (∏ j ∈ Finset.range delta, doubleError j)) *
            ((((d : ℝ) - 1) / 2) ^ ell /
              (Nat.factorial ell : ℝ) *
              (∏ j ∈ Finset.range ell, loopError j)) := by
      apply Finset.sum_congr rfl
      intro ell hell
      simp only [mckayWormaldFactorialRectangleEnvelope]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro delta hdelta
      ring
    _ =
        (∑ delta ∈ Finset.range (D + 1),
          (((d : ℝ) - 1) ^ 2 / 4) ^ delta /
              (Nat.factorial delta : ℝ) *
            (∏ j ∈ Finset.range delta, doubleError j)) *
          (∑ ell ∈ Finset.range (L + 1),
            (((d : ℝ) - 1) / 2) ^ ell /
                (Nat.factorial ell : ℝ) *
              (∏ j ∈ Finset.range ell, loopError j)) := by
      rw [Finset.mul_sum]

/-- A truncated exponential series with the `k`-th term weighted by `∏_{j < k} err j`, where
`0 ≤ err j ≤ 1 + q j`, is at most `exp a · exp (∑_{j < m} q j)`. -/
theorem mckayWormald_factorial_series_sum_le_exp_mul_exp
    (a : ℝ) (m : ℕ) (err q : ℕ → ℝ)
    (ha : 0 ≤ a)
    (herr : ∀ j, 0 ≤ err j)
    (hq : ∀ j, 0 ≤ q j)
    (herr_le : ∀ j, err j ≤ 1 + q j) :
    (∑ k ∈ Finset.range (m + 1),
      a ^ k / (Nat.factorial k : ℝ) *
        (∏ j ∈ Finset.range k, err j)) ≤
      Real.exp a *
        Real.exp (∑ j ∈ Finset.range m, q j) := by
  let errorTotal : ℝ := Real.exp (∑ j ∈ Finset.range m, q j)
  have herrorTotal : 0 ≤ errorTotal := by
    dsimp [errorTotal]
    exact (Real.exp_pos _).le
  have hterm : ∀ k ∈ Finset.range (m + 1),
      a ^ k / (Nat.factorial k : ℝ) *
          (∏ j ∈ Finset.range k, err j) ≤
        a ^ k / (Nat.factorial k : ℝ) * errorTotal := by
    intro k hk
    have hklt : k < m + 1 := Finset.mem_range.mp hk
    have hkm : k ≤ m := by omega
    have hprod_le :
        (∏ j ∈ Finset.range k, err j) ≤
          ∏ j ∈ Finset.range k, (1 + q j) :=
      Finset.prod_le_prod₀
        (fun j hj => herr j)
        (fun j hj => herr_le j)
    have hprod_exp :
        (∏ j ∈ Finset.range k, (1 + q j)) ≤
          Real.exp (∑ j ∈ Finset.range k, q j) :=
      Real.prod_one_add_le_exp_sum (Finset.range k) hq
    have hsum_le :
        (∑ j ∈ Finset.range k, q j) ≤
          ∑ j ∈ Finset.range m, q j :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hkm)
        (fun j hj hnot => hq j)
    have hsum_exp :
        Real.exp (∑ j ∈ Finset.range k, q j) ≤
          Real.exp (∑ j ∈ Finset.range m, q j) :=
      (Real.exp_le_exp).2 hsum_le
    have hprod_bound :
        (∏ j ∈ Finset.range k, err j) ≤ errorTotal := by
      dsimp [errorTotal]
      exact hprod_le.trans (hprod_exp.trans hsum_exp)
    have hmain_nonneg : 0 ≤ a ^ k / (Nat.factorial k : ℝ) := by
      positivity
    exact mul_le_mul_of_nonneg_left hprod_bound hmain_nonneg
  have hsum_terms :
      (∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) *
          (∏ j ∈ Finset.range k, err j)) ≤
        ∑ k ∈ Finset.range (m + 1),
          a ^ k / (Nat.factorial k : ℝ) * errorTotal := by
    exact Finset.sum_le_sum hterm
  have hmain_sum :
      (∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ)) ≤ Real.exp a := by
    exact Real.sum_le_exp_of_nonneg ha (m + 1)
  have hscaled :
      (∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ)) * errorTotal ≤
      Real.exp a * errorTotal :=
    mul_le_mul_of_nonneg_right hmain_sum herrorTotal
  calc
    (∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) *
          (∏ j ∈ Finset.range k, err j)) ≤
        ∑ k ∈ Finset.range (m + 1),
          a ^ k / (Nat.factorial k : ℝ) * errorTotal := hsum_terms
    _ = (∑ k ∈ Finset.range (m + 1),
          a ^ k / (Nat.factorial k : ℝ)) * errorTotal := by
      rw [Finset.sum_mul]
    _ ≤ Real.exp a * errorTotal := hscaled
    _ = Real.exp a *
        Real.exp (∑ j ∈ Finset.range m, q j) := by
      rfl

/-- For `0 ≤ q j ≤ 1`, `1 - ∑_{j < m} q j ≤ ∏_{j < m} (1 - q j)`. -/
theorem mckayWormald_prod_one_sub_sum_le_prod
    (m : ℕ) (q : ℕ → ℝ)
    (hq : ∀ j, 0 ≤ q j)
    (hq_one : ∀ j, q j ≤ 1) :
    1 - (∑ j ∈ Finset.range m, q j) ≤
      ∏ j ∈ Finset.range m, (1 - q j) := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have hsum_nonneg :
          0 ≤ ∑ j ∈ Finset.range m, q j :=
        Finset.sum_nonneg (fun j hj => hq j)
      have hq_m : 0 ≤ q m := hq m
      have hq_m_one : q m ≤ 1 := hq_one m
      have hfactor_nonneg : 0 ≤ 1 - q m :=
        sub_nonneg.mpr hq_m_one
      have hmul := mul_le_mul_of_nonneg_right ih hfactor_nonneg
      nlinarith

/-- Lower bound for a truncated exponential series weighted by `∏_{j < k} err j` with
`err j ≥ 1 - q j`, `0 ≤ q j ≤ 1`: it is at least `1 - ∑_{j < m} q j` times the unweighted truncated
series.  The truncated series is kept, rather than replaced by the full exponential. -/
theorem mckayWormald_factorial_series_sum_ge_factor_mul_sum
    (a : ℝ) (m : ℕ) (err q : ℕ → ℝ)
    (ha : 0 ≤ a)
    (hq : ∀ j, 0 ≤ q j)
    (hq_one : ∀ j, q j ≤ 1)
    (herr_ge : ∀ j, 1 - q j ≤ err j) :
    (1 - (∑ j ∈ Finset.range m, q j)) *
        (∑ k ∈ Finset.range (m + 1),
          a ^ k / (Nat.factorial k : ℝ)) ≤
      ∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) *
          (∏ j ∈ Finset.range k, err j) := by
  have hterm : ∀ k ∈ Finset.range (m + 1),
      a ^ k / (Nat.factorial k : ℝ) *
          (1 - (∑ j ∈ Finset.range m, q j)) ≤
        a ^ k / (Nat.factorial k : ℝ) *
          (∏ j ∈ Finset.range k, err j) := by
    intro k hk
    have hklt : k < m + 1 := Finset.mem_range.mp hk
    have hkm : k ≤ m := by omega
    have hprod_lower :
        1 - (∑ j ∈ Finset.range k, q j) ≤
          ∏ j ∈ Finset.range k, err j := by
      have hprod_one_sub :
          1 - (∑ j ∈ Finset.range k, q j) ≤
            ∏ j ∈ Finset.range k, (1 - q j) :=
        mckayWormald_prod_one_sub_sum_le_prod k q hq hq_one
      have hprod_le :
          (∏ j ∈ Finset.range k, (1 - q j)) ≤
            ∏ j ∈ Finset.range k, err j :=
        Finset.prod_le_prod₀
          (fun j hj => sub_nonneg.mpr (hq_one j))
          (fun j hj => herr_ge j)
      exact hprod_one_sub.trans hprod_le
    have hsum_le :
        (∑ j ∈ Finset.range k, q j) ≤
          ∑ j ∈ Finset.range m, q j :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hkm)
        (fun j hj hnot => hq j)
    have hfactor_le :
        1 - (∑ j ∈ Finset.range m, q j) ≤
          1 - (∑ j ∈ Finset.range k, q j) := by
      linarith
    have hmain_nonneg : 0 ≤ a ^ k / (Nat.factorial k : ℝ) := by
      positivity
    exact mul_le_mul_of_nonneg_left
      (hfactor_le.trans hprod_lower) hmain_nonneg
  calc
    (1 - (∑ j ∈ Finset.range m, q j)) *
        (∑ k ∈ Finset.range (m + 1),
          a ^ k / (Nat.factorial k : ℝ)) =
      ∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) *
          (1 - (∑ j ∈ Finset.range m, q j)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk
            ring
    _ ≤ ∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) *
          (∏ j ∈ Finset.range k, err j) := by
      exact Finset.sum_le_sum hterm

/-- Lower tail bound for the truncated exponential series: if `0 ≤ a` and `a / (m + 2) ≤ 1/2`, then
`∑_{k ≤ m} a^k / k! ≥ exp a - 2 a^(m+1) / (m+1)!`. -/
theorem mckayWormald_factorial_partial_sum_ge_exp_sub_tail
    (a : ℝ) (m : ℕ)
    (ha : 0 ≤ a)
    (hscale : a / ((m + 2 : ℕ) : ℝ) ≤ 1 / 2) :
    Real.exp a -
        2 * a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) ≤
      ∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) := by
  have hcomplex :
      ‖(a : ℂ)‖ / (((m + 1).succ : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
    exact hscale
  have hbound := Complex.exp_bound' (x := (a : ℂ)) (n := m + 1) hcomplex
  have hnorm :
      ‖Real.exp a -
          ∑ k ∈ Finset.range (m + 1),
            a ^ k / (Nat.factorial k : ℝ)‖ ≤
        ‖a‖ ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) * 2 := by
    exact_mod_cast hbound
  have hreal :
      |Real.exp a -
          ∑ k ∈ Finset.range (m + 1),
            a ^ k / (Nat.factorial k : ℝ)| ≤
        a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) * 2 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg ha] using hnorm
  have habs := (abs_sub_le_iff.1 hreal).1
  have htail :
      a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) * 2 =
        2 * a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
    ring
  rw [htail] at habs
  linarith

/-- The two preceding lower bounds combined: the weighted truncated series is at least
`(1 - ∑_{j < m} q j) (exp a - 2 a^(m+1) / (m+1)!)`. -/
theorem mckayWormald_factorial_series_sum_ge_factor_exp_sub_tail
    (a : ℝ) (m : ℕ) (err q : ℕ → ℝ)
    (ha : 0 ≤ a)
    (hq : ∀ j, 0 ≤ q j)
    (hq_one : ∀ j, q j ≤ 1)
    (herr_ge : ∀ j, 1 - q j ≤ err j)
    (hscale : a / ((m + 2 : ℕ) : ℝ) ≤ 1 / 2)
    (hcorrection :
      0 ≤ 1 - (∑ j ∈ Finset.range m, q j)) :
    (1 - (∑ j ∈ Finset.range m, q j)) *
        (Real.exp a -
          2 * a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) ≤
      ∑ k ∈ Finset.range (m + 1),
        a ^ k / (Nat.factorial k : ℝ) *
          (∏ j ∈ Finset.range k, err j) := by
  have hpartial :=
    mckayWormald_factorial_partial_sum_ge_exp_sub_tail a m ha hscale
  have hscaled :=
    mul_le_mul_of_nonneg_left hpartial hcorrection
  exact hscaled.trans
    (mckayWormald_factorial_series_sum_ge_factor_mul_sum
      a m err q ha hq hq_one herr_ge)

set_option maxHeartbeats 1200000 in
/-- Upper bound for the loop sum at fixed `delta`: along a loop chain `idx 0, …, idx L` in the
rectangle (loop count `j` at step `j`, no triple links), the sum of `|C_(idx k)| / |C_(idx 0)|` is
at most `exp ((d - 1) / 2)` times `exp` of the sum of the relative upper `l`-switching
corrections. -/
theorem mckayWormaldLSwitching_class_ratio_sum_le_exp_correction
    {n d L D : ℕ}
    (idx : ℕ → mckayWormaldClassIndex n d)
    (hd : 2 ≤ d)
    (hpred : ∀ j < L,
      mckayWormaldClassIndexPred (idx (j + 1)) = idx j)
    (hloop_pos : ∀ j < L, 0 < (idx (j + 1)).1.1)
    (hzero : ∀ j ≤ L, (idx j).2.2.1 = 0)
    (hcard : ∀ j ≤ L,
      0 < Fintype.card (mckayWormaldConfigurationClass (idx j)))
    (hrect : ∀ j ≤ L,
      (idx j).1.1 ≤ L ∧
        (idx j).2.1.1 ≤ D ∧
        mckayWormaldLSwitchingCollisionCoefficient d <
          mckayWormaldLSwitchingResidual (idx j) ∧
        n * d ≤ 2 * mckayWormaldLSwitchingResidual (idx j) ∧
        2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
          mckayWormaldLSwitchingResidual (idx j))
    (hlower_factor : ∀ j < L,
      0 ≤ 1 -
        4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
          (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ))
    (hcoord : ∀ j ≤ L, (idx j).1.1 = j) :
    (∑ k ∈ Finset.range (L + 1),
      (Fintype.card (mckayWormaldConfigurationClass (idx k)) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ)) ≤
      Real.exp (((d : ℝ) - 1) / 2) *
        Real.exp (∑ j ∈ Finset.range L,
          2 * (((2 * L + 4 * D +
            mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
            (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ)) := by
  let q : ℕ → ℝ := fun j =>
    2 * (((2 * L + 4 * D +
      mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
      (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ)
  have hq : ∀ j, 0 ≤ q j := by
    intro j
    dsimp [q]
    positivity
  have herr : ∀ j, 0 ≤ 1 + q j := by
    intro j
    have := hq j
    linarith
  have herr_le : ∀ j, 1 + q j ≤ 1 + q j := by
    intro j
    exact le_rfl
  have hterm : ∀ k ∈ Finset.range (L + 1),
      (Fintype.card (mckayWormaldConfigurationClass (idx k)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ) ≤
        (((d : ℝ) - 1) / 2) ^ k / (Nat.factorial k : ℝ) *
          (∏ j ∈ Finset.range k, (1 + q j)) := by
    intro k hk
    have hkL : k ≤ L := by
      have hk' : k < L + 1 := Finset.mem_range.mp hk
      omega
    have hchain :=
      mckayWormaldLSwitching_class_ratio_chain_uniform_bounds
        (ell := k) (L := L) (D := D) idx hd
        (fun j hj => hpred j (by omega))
        (fun j hj => hloop_pos j (by omega))
        (fun j hj => hzero j (by omega))
        (fun j hj => hcard j (by omega))
        (fun j hj => hrect j (by omega))
        (fun j hj => hlower_factor j (by omega))
    have hfactor :=
      mckayWormaldLSwitching_endpoint_product_factorial
        (m := k) idx (fun j => 1 + q j)
        (fun j hj => hcoord j (by omega))
    calc
      (Fintype.card (mckayWormaldConfigurationClass (idx k)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ) ≤
          ∏ j ∈ Finset.range k,
            ((d : ℝ) - 1) / (2 * ((idx (j + 1)).1.1 : ℝ)) *
              (1 +
                2 * (((2 * L + 4 * D +
                  mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
                  (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ)) :=
        hchain.2
      _ = (((d : ℝ) - 1) / 2) ^ k / (Nat.factorial k : ℝ) *
          (∏ j ∈ Finset.range k, (1 + q j)) := by
        simpa [q] using hfactor
  have ha : 0 ≤ ((d : ℝ) - 1) / 2 := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (show 1 ≤ d by omega)
    positivity
  have hseries :=
    mckayWormald_factorial_series_sum_le_exp_mul_exp
      (((d : ℝ) - 1) / 2) L (fun j => 1 + q j) q
      ha herr hq herr_le
  calc
    (∑ k ∈ Finset.range (L + 1),
        (Fintype.card (mckayWormaldConfigurationClass (idx k)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ)) ≤
        ∑ k ∈ Finset.range (L + 1),
          (((d : ℝ) - 1) / 2) ^ k / (Nat.factorial k : ℝ) *
            (∏ j ∈ Finset.range k, (1 + q j)) :=
      Finset.sum_le_sum hterm
    _ ≤ Real.exp (((d : ℝ) - 1) / 2) *
        Real.exp (∑ j ∈ Finset.range L, q j) := hseries
    _ = Real.exp (((d : ℝ) - 1) / 2) *
        Real.exp (∑ j ∈ Finset.range L,
          2 * (((2 * L + 4 * D +
            mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
            (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ)) := by
      rfl

set_option maxHeartbeats 1200000 in
/-- The loop-sum bound of `mckayWormaldLSwitching_class_ratio_sum_le_exp_correction` with the
corrections made uniform by replacing each residual by the floor `nd - 2L - 4D`. -/
theorem mckayWormaldLSwitching_class_ratio_sum_le_exp_uniform_correction
    {n d L D : ℕ}
    (idx : ℕ → mckayWormaldClassIndex n d)
    (hd : 2 ≤ d)
    (hpred : ∀ j < L,
      mckayWormaldClassIndexPred (idx (j + 1)) = idx j)
    (hloop_pos : ∀ j < L, 0 < (idx (j + 1)).1.1)
    (hzero : ∀ j ≤ L, (idx j).2.2.1 = 0)
    (hcard : ∀ j ≤ L,
      0 < Fintype.card (mckayWormaldConfigurationClass (idx j)))
    (hrect : ∀ j ≤ L,
      (idx j).1.1 ≤ L ∧
        (idx j).2.1.1 ≤ D ∧
        mckayWormaldLSwitchingCollisionCoefficient d <
          mckayWormaldLSwitchingResidual (idx j) ∧
        n * d ≤ 2 * mckayWormaldLSwitchingResidual (idx j) ∧
        2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
          mckayWormaldLSwitchingResidual (idx j))
    (hlower_factor : ∀ j < L,
      0 ≤ 1 -
        4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
          (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ))
    (hcoord : ∀ j ≤ L, (idx j).1.1 = j)
    (hRmin : 0 < n * d - 2 * L - 4 * D) :
    (∑ k ∈ Finset.range (L + 1),
      (Fintype.card (mckayWormaldConfigurationClass (idx k)) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ)) ≤
      Real.exp (((d : ℝ) - 1) / 2) *
        Real.exp ((L : ℝ) *
          (2 * (((2 * L + 4 * D +
            mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
            ((n * d - 2 * L - 4 * D : ℕ) : ℝ))) := by
  let q : ℕ → ℝ := fun j =>
    2 * (((2 * L + 4 * D +
      mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
      (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℝ)
  let qmax : ℝ :=
    2 * (((2 * L + 4 * D +
      mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
      ((n * d - 2 * L - 4 * D : ℕ) : ℝ)
  have hq_le : ∀ j ∈ Finset.range L, q j ≤ qmax := by
    intro j hj
    have hjL : j < L := Finset.mem_range.mp hj
    have hRj := hrect (j + 1) (by omega)
    have hRmin_nat :
        n * d - 2 * L - 4 * D ≤
          mckayWormaldLSwitchingResidual (idx (j + 1)) := by
      rcases hRj with ⟨hloop, hdelta, hres, hN, hCcap⟩
      change n * d - 2 * L - 4 * D ≤
        n * d - 2 * (idx (j + 1)).1.1 - 4 * (idx (j + 1)).2.1.1
      omega
    have hRmin_real :
        (0 : ℝ) < (n * d - 2 * L - 4 * D : ℕ) := by
      exact_mod_cast hRmin
    have hRj_real :
        (0 : ℝ) <
          (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℕ) := by
      exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hRj.2.2.1)
    have hden_order :
        ((n * d - 2 * L - 4 * D : ℕ) : ℝ) ≤
          (mckayWormaldLSwitchingResidual (idx (j + 1)) : ℕ) := by
      exact_mod_cast hRmin_nat
    dsimp [q, qmax]
    apply (div_le_div_iff₀ hRj_real hRmin_real).2
    exact mul_le_mul_of_nonneg_left hden_order (by positivity)
  have hsum :
      (∑ j ∈ Finset.range L, q j) ≤ (L : ℝ) * qmax := by
    calc
      (∑ j ∈ Finset.range L, q j) ≤
          ∑ _j ∈ Finset.range L, qmax := by
        apply Finset.sum_le_sum
        intro j hj
        exact hq_le j hj
      _ = (L : ℝ) * qmax := by
        simp
  have h_exp :
      Real.exp (∑ j ∈ Finset.range L, q j) ≤
        Real.exp ((L : ℝ) * qmax) :=
    (Real.exp_le_exp).2 hsum
  have hconcrete :=
    mckayWormaldLSwitching_class_ratio_sum_le_exp_correction
      idx hd hpred hloop_pos hzero hcard hrect hlower_factor hcoord
  have hmul :
      Real.exp (((d : ℝ) - 1) / 2) *
          Real.exp (∑ j ∈ Finset.range L, q j) ≤
        Real.exp (((d : ℝ) - 1) / 2) *
          Real.exp ((L : ℝ) * qmax) :=
    mul_le_mul_of_nonneg_left h_exp (Real.exp_pos _).le
  calc
    (∑ k ∈ Finset.range (L + 1),
        (Fintype.card (mckayWormaldConfigurationClass (idx k)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ)) ≤
        Real.exp (((d : ℝ) - 1) / 2) *
          Real.exp (∑ j ∈ Finset.range L, q j) := by
      simpa [q] using hconcrete
    _ ≤ Real.exp (((d : ℝ) - 1) / 2) *
        Real.exp ((L : ℝ) * qmax) := hmul
    _ = Real.exp (((d : ℝ) - 1) / 2) *
        Real.exp ((L : ℝ) *
          (2 * (((2 * L + 4 * D +
            mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
            ((n * d - 2 * L - 4 * D : ℕ) : ℝ))) := by
      rfl

set_option maxHeartbeats 1200000 in
/-- Upper bound for the double-link sum at fixed loop count: along a double-link chain
`idx 0, …, idx D` in the rectangle, the sum of `|C_(idx k)| / |C_(idx 0)|` is at most
`exp ((d - 1)² / 4)` times `exp` of the sum of the relative upper `d`-switching corrections. -/
theorem mckayWormaldDSwitching_class_ratio_sum_le_exp_correction
    {n d L D : ℕ}
    (idx : ℕ → mckayWormaldClassIndex n d)
    (hd : 2 ≤ d)
    (hdoublepred : ∀ j < D,
      mckayWormaldClassIndexDoublePred (idx (j + 1)) = idx j)
    (hdelta_pos : ∀ j < D, 0 < (idx (j + 1)).2.1.1)
    (hzero : ∀ j ≤ D, (idx j).2.2.1 = 0)
    (hcard : ∀ j ≤ D,
      0 < Fintype.card (mckayWormaldConfigurationClass (idx j)))
    (hrect : ∀ j ≤ D,
      (idx j).1.1 ≤ L ∧
        (idx j).2.1.1 ≤ D ∧
        mckayWormaldDSwitchingCollisionCoefficient d <
          mckayWormaldDSwitchingResidual (idx j) ∧
        n * d ≤ 2 * mckayWormaldDSwitchingResidual (idx j) ∧
        2 * mckayWormaldDSwitchingCollisionCoefficient d ≤
          mckayWormaldDSwitchingResidual (idx j))
    (hlower_factor : ∀ j < D,
      0 ≤ 1 -
        2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
          4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
          (((d : ℝ) - 1) *
            (mckayWormaldDSwitchingResidual (idx (j + 1)) : ℝ)))
    (hcoord : ∀ j ≤ D, (idx j).2.1.1 = j) :
    (∑ k ∈ Finset.range (D + 1),
      (Fintype.card (mckayWormaldConfigurationClass (idx k)) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ)) ≤
      Real.exp (((d : ℝ) - 1) ^ 2 / 4) *
        Real.exp (∑ j ∈ Finset.range D,
          2 * (((6 * L + 12 * D +
            mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
            (mckayWormaldDSwitchingResidual (idx (j + 1)) : ℝ)) := by
  let q : ℕ → ℝ := fun j =>
    2 * (((6 * L + 12 * D +
      mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
      (mckayWormaldDSwitchingResidual (idx (j + 1)) : ℝ)
  have hq : ∀ j, 0 ≤ q j := by
    intro j
    dsimp [q]
    positivity
  have herr : ∀ j, 0 ≤ 1 + q j := by
    intro j
    have := hq j
    linarith
  have herr_le : ∀ j, 1 + q j ≤ 1 + q j := by
    intro j
    exact le_rfl
  have hterm : ∀ k ∈ Finset.range (D + 1),
      (Fintype.card (mckayWormaldConfigurationClass (idx k)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ) ≤
        (((d : ℝ) - 1) ^ 2 / 4) ^ k / (Nat.factorial k : ℝ) *
          (∏ j ∈ Finset.range k, (1 + q j)) := by
    intro k hk
    have hkD : k ≤ D := by
      have hk' : k < D + 1 := Finset.mem_range.mp hk
      omega
    have hchain :=
      mckayWormaldDSwitching_class_ratio_chain_uniform_bounds
        (ell := k) (L := L) (D := D) idx hd
        (fun j hj => hdoublepred j (by omega))
        (fun j hj => hdelta_pos j (by omega))
        (fun j hj => hzero j (by omega))
        (fun j hj => hcard j (by omega))
        (fun j hj => hrect j (by omega))
        (fun j hj => hlower_factor j (by omega))
    have hfactor :=
      mckayWormaldDSwitching_endpoint_product_factorial
        (m := k) idx (fun j => 1 + q j)
        (fun j hj => hcoord j (by omega))
    calc
      (Fintype.card (mckayWormaldConfigurationClass (idx k)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ) ≤
          ∏ j ∈ Finset.range k,
            ((d : ℝ) - 1) ^ 2 / (4 * ((idx (j + 1)).2.1.1 : ℝ)) *
              (1 +
                2 * (((6 * L + 12 * D +
                  mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
                  (mckayWormaldDSwitchingResidual (idx (j + 1)) : ℝ)) :=
        hchain.2
      _ = (((d : ℝ) - 1) ^ 2 / 4) ^ k / (Nat.factorial k : ℝ) *
          (∏ j ∈ Finset.range k, (1 + q j)) := by
        simpa [q] using hfactor
  have ha : 0 ≤ ((d : ℝ) - 1) ^ 2 / 4 := by
    positivity
  have hseries :=
    mckayWormald_factorial_series_sum_le_exp_mul_exp
      (((d : ℝ) - 1) ^ 2 / 4) D (fun j => 1 + q j) q
      ha herr hq herr_le
  calc
    (∑ k ∈ Finset.range (D + 1),
        (Fintype.card (mckayWormaldConfigurationClass (idx k)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ)) ≤
        ∑ k ∈ Finset.range (D + 1),
          (((d : ℝ) - 1) ^ 2 / 4) ^ k / (Nat.factorial k : ℝ) *
            (∏ j ∈ Finset.range k, (1 + q j)) :=
      Finset.sum_le_sum hterm
    _ ≤ Real.exp (((d : ℝ) - 1) ^ 2 / 4) *
        Real.exp (∑ j ∈ Finset.range D, q j) := hseries
    _ = Real.exp (((d : ℝ) - 1) ^ 2 / 4) *
        Real.exp (∑ j ∈ Finset.range D,
          2 * (((6 * L + 12 * D +
            mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
            (mckayWormaldDSwitchingResidual (idx (j + 1)) : ℝ)) := by
      rfl

set_option maxHeartbeats 1200000 in
/-- The double-link-sum bound of `mckayWormaldDSwitching_class_ratio_sum_le_exp_correction` with
the corrections made uniform by replacing each residual by the floor `nd - 2L - 4D`. -/
theorem mckayWormaldDSwitching_class_ratio_sum_le_exp_uniform_correction
    {n d L D : ℕ}
    (idx : ℕ → mckayWormaldClassIndex n d)
    (hd : 2 ≤ d)
    (hdoublepred : ∀ j < D,
      mckayWormaldClassIndexDoublePred (idx (j + 1)) = idx j)
    (hdelta_pos : ∀ j < D, 0 < (idx (j + 1)).2.1.1)
    (hzero : ∀ j ≤ D, (idx j).2.2.1 = 0)
    (hcard : ∀ j ≤ D,
      0 < Fintype.card (mckayWormaldConfigurationClass (idx j)))
    (hrect : ∀ j ≤ D,
      (idx j).1.1 ≤ L ∧
        (idx j).2.1.1 ≤ D ∧
        mckayWormaldDSwitchingCollisionCoefficient d <
          mckayWormaldDSwitchingResidual (idx j) ∧
        n * d ≤ 2 * mckayWormaldDSwitchingResidual (idx j) ∧
        2 * mckayWormaldDSwitchingCollisionCoefficient d ≤
          mckayWormaldDSwitchingResidual (idx j))
    (hlower_factor : ∀ j < D,
      0 ≤ 1 -
        2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
          4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
          (((d : ℝ) - 1) *
            (mckayWormaldDSwitchingResidual (idx (j + 1)) : ℝ)))
    (hcoord : ∀ j ≤ D, (idx j).2.1.1 = j)
    (hRmin : 0 < n * d - 2 * L - 4 * D) :
    (∑ k ∈ Finset.range (D + 1),
      (Fintype.card (mckayWormaldConfigurationClass (idx k)) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ)) ≤
      Real.exp (((d : ℝ) - 1) ^ 2 / 4) *
        Real.exp ((D : ℝ) *
          (2 * (((6 * L + 12 * D +
            mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
            ((n * d - 2 * L - 4 * D : ℕ) : ℝ))) := by
  let q : ℕ → ℝ := fun j =>
    2 * (((6 * L + 12 * D +
      mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
      (mckayWormaldDSwitchingResidual (idx (j + 1)) : ℝ)
  let qmax : ℝ :=
    2 * (((6 * L + 12 * D +
      mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
      ((n * d - 2 * L - 4 * D : ℕ) : ℝ)
  have hq_le : ∀ j ∈ Finset.range D, q j ≤ qmax := by
    intro j hj
    have hjD : j < D := Finset.mem_range.mp hj
    have hRj := hrect (j + 1) (by omega)
    have hRmin_nat :
        n * d - 2 * L - 4 * D ≤
          mckayWormaldDSwitchingResidual (idx (j + 1)) := by
      rcases hRj with ⟨hloop, hdelta, hres, hN, hCcap⟩
      change n * d - 2 * L - 4 * D ≤
        n * d - 2 * (idx (j + 1)).1.1 - 4 * (idx (j + 1)).2.1.1
      omega
    have hRmin_real :
        (0 : ℝ) < (n * d - 2 * L - 4 * D : ℕ) := by
      exact_mod_cast hRmin
    have hRj_real :
        (0 : ℝ) <
          (mckayWormaldDSwitchingResidual (idx (j + 1)) : ℕ) := by
      exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hRj.2.2.1)
    have hden_order :
        ((n * d - 2 * L - 4 * D : ℕ) : ℝ) ≤
          (mckayWormaldDSwitchingResidual (idx (j + 1)) : ℕ) := by
      exact_mod_cast hRmin_nat
    dsimp [q, qmax]
    apply (div_le_div_iff₀ hRj_real hRmin_real).2
    exact mul_le_mul_of_nonneg_left hden_order (by positivity)
  have hsum :
      (∑ j ∈ Finset.range D, q j) ≤ (D : ℝ) * qmax := by
    calc
      (∑ j ∈ Finset.range D, q j) ≤
          ∑ _j ∈ Finset.range D, qmax := by
        apply Finset.sum_le_sum
        intro j hj
        exact hq_le j hj
      _ = (D : ℝ) * qmax := by
        simp
  have h_exp :
      Real.exp (∑ j ∈ Finset.range D, q j) ≤
        Real.exp ((D : ℝ) * qmax) :=
    (Real.exp_le_exp).2 hsum
  have hconcrete :=
    mckayWormaldDSwitching_class_ratio_sum_le_exp_correction
      idx hd hdoublepred hdelta_pos hzero hcard hrect hlower_factor hcoord
  have hmul :
      Real.exp (((d : ℝ) - 1) ^ 2 / 4) *
          Real.exp (∑ j ∈ Finset.range D, q j) ≤
        Real.exp (((d : ℝ) - 1) ^ 2 / 4) *
          Real.exp ((D : ℝ) * qmax) :=
    mul_le_mul_of_nonneg_left h_exp (Real.exp_pos _).le
  calc
    (∑ k ∈ Finset.range (D + 1),
        (Fintype.card (mckayWormaldConfigurationClass (idx k)) : ℝ) /
          (Fintype.card (mckayWormaldConfigurationClass (idx 0)) : ℝ)) ≤
        Real.exp (((d : ℝ) - 1) ^ 2 / 4) *
          Real.exp (∑ j ∈ Finset.range D, q j) := by
      simpa [q] using hconcrete
    _ ≤ Real.exp (((d : ℝ) - 1) ^ 2 / 4) *
        Real.exp ((D : ℝ) * qmax) := hmul
    _ = Real.exp (((d : ℝ) - 1) ^ 2 / 4) *
        Real.exp ((D : ℝ) *
          (2 * (((6 * L + 12 * D +
            mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
            ((n * d - 2 * L - 4 * D : ℕ) : ℝ))) := by
      rfl

set_option maxHeartbeats 4000000 in
/-- The two-dimensional sum: if for each `delta ≤ D` the loop sum starting at
`loopIdx delta 0 = doubleIdx delta` is bounded by the uniform loop bound, and the double-link sum
starting at `doubleIdx 0` by the uniform double-link bound, then the sum over the whole rectangle
of `|C_(loopIdx delta ell)| / |C_(doubleIdx 0)|` is at most the product of the two bounds. -/
theorem mckayWormald_class_ratio_rectangle_sum_le_exp_product
    {n d L D : ℕ}
    (loopIdx : ℕ → ℕ → mckayWormaldClassIndex n d)
    (doubleIdx : ℕ → mckayWormaldClassIndex n d)
    (hjoin : ∀ δ ≤ D, loopIdx δ 0 = doubleIdx δ)
    (hloop_card : ∀ δ ≤ D,
      0 < Fintype.card
        (mckayWormaldConfigurationClass (loopIdx δ 0)))
    (hdouble_card : 0 < Fintype.card
      (mckayWormaldConfigurationClass (doubleIdx 0)))
    (hloop_sum : ∀ δ ≤ D,
      (∑ ell ∈ Finset.range (L + 1),
        (Fintype.card (mckayWormaldConfigurationClass
          (loopIdx δ ell)) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass
          (loopIdx δ 0)) : ℝ))
      ≤
      Real.exp (((d : ℝ) - 1) / 2) *
        Real.exp ((L : ℝ) *
          (2 * (((2 * L + 4 * D +
            mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
            ((n * d - 2 * L - 4 * D : ℕ) : ℝ))))
    (hdouble_sum :
      (∑ δ ∈ Finset.range (D + 1),
        (Fintype.card (mckayWormaldConfigurationClass (doubleIdx δ)) : ℝ) /
        (Fintype.card (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ))
      ≤
      Real.exp (((d : ℝ) - 1) ^ 2 / 4) *
        Real.exp ((D : ℝ) *
          (2 * (((6 * L + 12 * D +
            mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
            ((n * d - 2 * L - 4 * D : ℕ) : ℝ)))) :
    (∑ δ ∈ Finset.range (D + 1),
      ∑ ell ∈ Finset.range (L + 1),
        (Fintype.card
          (mckayWormaldConfigurationClass (loopIdx δ ell)) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ))
      ≤
      (Real.exp (((d : ℝ) - 1) ^ 2 / 4) *
        Real.exp ((D : ℝ) *
          (2 * (((6 * L + 12 * D +
            mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
            ((n * d - 2 * L - 4 * D : ℕ) : ℝ)))) *
      (Real.exp (((d : ℝ) - 1) / 2) *
        Real.exp ((L : ℝ) *
          (2 * (((2 * L + 4 * D +
            mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
            ((n * d - 2 * L - 4 * D : ℕ) : ℝ)))) := by
  let loopBound : ℝ :=
    Real.exp (((d : ℝ) - 1) / 2) *
      Real.exp ((L : ℝ) *
        (2 * (((2 * L + 4 * D +
          mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
          ((n * d - 2 * L - 4 * D : ℕ) : ℝ)))
  let doubleBound : ℝ :=
    Real.exp (((d : ℝ) - 1) ^ 2 / 4) *
      Real.exp ((D : ℝ) *
        (2 * (((6 * L + 12 * D +
          mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
          ((n * d - 2 * L - 4 * D : ℕ) : ℝ)))
  have hbase : 0 <
      (Fintype.card
        (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ) := by
    exact_mod_cast hdouble_card
  have hdouble_bound :
      (∑ δ ∈ Finset.range (D + 1),
        (Fintype.card
          (mckayWormaldConfigurationClass (doubleIdx δ)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ)) ≤
        doubleBound := by
    change (∑ δ ∈ Finset.range (D + 1),
        (Fintype.card
          (mckayWormaldConfigurationClass (doubleIdx δ)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ)) ≤
      Real.exp (((d : ℝ) - 1) ^ 2 / 4) *
        Real.exp ((D : ℝ) *
          (2 * (((6 * L + 12 * D +
            mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
            ((n * d - 2 * L - 4 * D : ℕ) : ℝ)))
    exact hdouble_sum
  have hinner :
      ∀ δ ≤ D,
        (∑ ell ∈ Finset.range (L + 1),
          (Fintype.card
            (mckayWormaldConfigurationClass (loopIdx δ ell)) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ)) ≤
          loopBound *
            ((Fintype.card
              (mckayWormaldConfigurationClass (doubleIdx δ)) : ℝ) /
              (Fintype.card
                (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ)) := by
    intro δ hδ
    have hloop0 : 0 <
        (Fintype.card
          (mckayWormaldConfigurationClass (loopIdx δ 0)) : ℝ) := by
      exact_mod_cast hloop_card δ hδ
    have hjoin_card :
        (Fintype.card
          (mckayWormaldConfigurationClass (loopIdx δ 0)) : ℝ) =
          (Fintype.card
            (mckayWormaldConfigurationClass (doubleIdx δ)) : ℝ) := by
      exact congrArg
        (fun x : mckayWormaldClassIndex n d =>
          (Fintype.card (mckayWormaldConfigurationClass x) : ℝ))
        (hjoin δ hδ)
    have hterm :
        ∀ ell ≤ L,
          (Fintype.card
            (mckayWormaldConfigurationClass (loopIdx δ ell)) : ℝ) /
              (Fintype.card
                (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ) =
            ((Fintype.card
              (mckayWormaldConfigurationClass (loopIdx δ ell)) : ℝ) /
              (Fintype.card
                (mckayWormaldConfigurationClass (loopIdx δ 0)) : ℝ)) *
              ((Fintype.card
                (mckayWormaldConfigurationClass (doubleIdx δ)) : ℝ) /
                (Fintype.card
                  (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ)) := by
      intro ell hell
      rw [← hjoin_card]
      field_simp [ne_of_gt hloop0, ne_of_gt hbase]
    have hloop_bound :
        (∑ ell ∈ Finset.range (L + 1),
          (Fintype.card
            (mckayWormaldConfigurationClass (loopIdx δ ell)) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass (loopIdx δ 0)) : ℝ)) ≤
          loopBound := by
      change (∑ ell ∈ Finset.range (L + 1),
          (Fintype.card
            (mckayWormaldConfigurationClass (loopIdx δ ell)) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass (loopIdx δ 0)) : ℝ)) ≤
        Real.exp (((d : ℝ) - 1) / 2) *
          Real.exp ((L : ℝ) *
            (2 * (((2 * L + 4 * D +
              mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
              ((n * d - 2 * L - 4 * D : ℕ) : ℝ)))
      exact hloop_sum δ hδ
    have hratio_nonneg : 0 ≤
        (Fintype.card
          (mckayWormaldConfigurationClass (doubleIdx δ)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ) := by
      exact div_nonneg (Nat.cast_nonneg _) hbase.le
    calc
      (∑ ell ∈ Finset.range (L + 1),
          (Fintype.card
            (mckayWormaldConfigurationClass (loopIdx δ ell)) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ)) =
          ∑ ell ∈ Finset.range (L + 1),
            ((Fintype.card
              (mckayWormaldConfigurationClass (loopIdx δ ell)) : ℝ) /
              (Fintype.card
                (mckayWormaldConfigurationClass (loopIdx δ 0)) : ℝ)) *
              ((Fintype.card
                (mckayWormaldConfigurationClass (doubleIdx δ)) : ℝ) /
                (Fintype.card
                  (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ)) := by
            apply Finset.sum_congr rfl
            intro ell hell
            have hell' : ell < L + 1 := Finset.mem_range.mp hell
            exact hterm ell (by omega)
      _ = (∑ ell ∈ Finset.range (L + 1),
            (Fintype.card
              (mckayWormaldConfigurationClass (loopIdx δ ell)) : ℝ) /
              (Fintype.card
                (mckayWormaldConfigurationClass (loopIdx δ 0)) : ℝ)) *
            ((Fintype.card
              (mckayWormaldConfigurationClass (doubleIdx δ)) : ℝ) /
              (Fintype.card
                (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ)) := by
              rw [Finset.sum_mul]
      _ ≤ loopBound *
            ((Fintype.card
              (mckayWormaldConfigurationClass (doubleIdx δ)) : ℝ) /
              (Fintype.card
                (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ)) :=
        mul_le_mul_of_nonneg_right hloop_bound hratio_nonneg
  have houter :
      (∑ δ ∈ Finset.range (D + 1),
        ∑ ell ∈ Finset.range (L + 1),
          (Fintype.card
            (mckayWormaldConfigurationClass (loopIdx δ ell)) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ)) ≤
        ∑ δ ∈ Finset.range (D + 1),
          loopBound *
            ((Fintype.card
              (mckayWormaldConfigurationClass (doubleIdx δ)) : ℝ) /
              (Fintype.card
                (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ)) := by
    apply Finset.sum_le_sum
    intro δ hδ
    have hδ' : δ < D + 1 := Finset.mem_range.mp hδ
    exact hinner δ (by omega)
  have hloop_nonneg : 0 ≤ loopBound := by
    dsimp [loopBound]
    positivity
  calc
    (∑ δ ∈ Finset.range (D + 1),
        ∑ ell ∈ Finset.range (L + 1),
          (Fintype.card
            (mckayWormaldConfigurationClass (loopIdx δ ell)) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ)) ≤
        ∑ δ ∈ Finset.range (D + 1),
          loopBound *
            ((Fintype.card
              (mckayWormaldConfigurationClass (doubleIdx δ)) : ℝ) /
              (Fintype.card
                (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ)) := houter
    _ = loopBound *
        (∑ δ ∈ Finset.range (D + 1),
          (Fintype.card
            (mckayWormaldConfigurationClass (doubleIdx δ)) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass (doubleIdx 0)) : ℝ)) := by
      rw [Finset.mul_sum]
    _ ≤ loopBound * doubleBound :=
      mul_le_mul_of_nonneg_left hdouble_bound hloop_nonneg
    _ = doubleBound * loopBound := by ring
    _ = (Real.exp (((d : ℝ) - 1) ^ 2 / 4) *
        Real.exp ((D : ℝ) *
          (2 * (((6 * L + 12 * D +
            mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
            ((n * d - 2 * L - 4 * D : ℕ) : ℝ)))) *
      (Real.exp (((d : ℝ) - 1) / 2) *
        Real.exp ((L : ℝ) *
          (2 * (((2 * L + 4 * D +
            mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
            ((n * d - 2 * L - 4 * D : ℕ) : ℝ)))) := by
      rfl

/-- The class index `(ell, delta, 0)`, with no triple links.  The coordinates are capped by `min`
with `L` and `D` so that the index is well typed for all inputs; on the rectangle `ell ≤ L`,
`delta ≤ D` it is exactly `(ell, delta, 0)`. -/
def mckayWormaldCleanClassIndex {n d L D : ℕ}
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (ell delta : ℕ) : mckayWormaldClassIndex n d :=
  ⟨⟨min ell L, (Nat.min_le_right _ _).trans_lt hL⟩,
    ⟨⟨min delta D, (Nat.min_le_right _ _).trans_lt hD⟩,
      ⟨0, Nat.zero_lt_succ _⟩⟩⟩

set_option maxHeartbeats 4000000 in
/-- The two-dimensional bound of `mckayWormald_class_ratio_rectangle_sum_le_exp_product` for the
classes `mckayWormaldCleanClassIndex ell delta`: the sum over the rectangle of
`|C_(ell, delta, 0)| / |C_(0, 0, 0)|` is at most
`exp ((d - 1)² / 4 + c_double) · exp ((d - 1) / 2 + c_loop)`, where `c_double` and `c_loop` are
the uniform double-link and loop corrections. -/
theorem mckayWormald_cleanClass_rectangle_sum_le_exp_product
    {n d L D : ℕ}
    (hd : 2 ≤ d)
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hcard : ∀ δ ≤ D, ∀ ell ≤ L,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldCleanClassIndex hL hD ell δ)))
    (hrectL : ∀ δ ≤ D, ∀ ell ≤ L,
      (mckayWormaldCleanClassIndex hL hD ell δ).1.1 ≤ L ∧
        (mckayWormaldCleanClassIndex hL hD ell δ).2.1.1 ≤ D ∧
        mckayWormaldLSwitchingCollisionCoefficient d <
          mckayWormaldLSwitchingResidual
            (mckayWormaldCleanClassIndex hL hD ell δ) ∧
        n * d ≤ 2 * mckayWormaldLSwitchingResidual
          (mckayWormaldCleanClassIndex hL hD ell δ) ∧
        2 * mckayWormaldLSwitchingCollisionCoefficient d ≤
          mckayWormaldLSwitchingResidual
            (mckayWormaldCleanClassIndex hL hD ell δ))
    (hloop_lower : ∀ δ ≤ D, ∀ j < L,
      0 ≤ 1 -
        4 * (((d ^ 2 + 12 * L * d + 3 * d + 72 * D : ℕ) : ℝ)) /
          (mckayWormaldLSwitchingResidual
            (mckayWormaldCleanClassIndex hL hD (j + 1) δ) : ℝ))
    (hrectD : ∀ δ ≤ D, ∀ ell ≤ L,
      (mckayWormaldCleanClassIndex hL hD ell δ).1.1 ≤ L ∧
        (mckayWormaldCleanClassIndex hL hD ell δ).2.1.1 ≤ D ∧
        mckayWormaldDSwitchingCollisionCoefficient d <
          mckayWormaldDSwitchingResidual
            (mckayWormaldCleanClassIndex hL hD ell δ) ∧
        n * d ≤ 2 * mckayWormaldDSwitchingResidual
          (mckayWormaldCleanClassIndex hL hD ell δ) ∧
        2 * mckayWormaldDSwitchingCollisionCoefficient d ≤
          mckayWormaldDSwitchingResidual
            (mckayWormaldCleanClassIndex hL hD ell δ))
    (hdouble_lower : ∀ j < D,
      0 ≤ 1 -
        2 * (((d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
          4 * L * d * (d - 1) + 12 * L * d + 32 * D * d : ℕ) : ℝ)) /
          (((d : ℝ) - 1) *
            (mckayWormaldDSwitchingResidual
              (mckayWormaldCleanClassIndex hL hD 0 (j + 1)) : ℝ)))
    (hRmin : 0 < n * d - 2 * L - 4 * D) :
    (∑ δ ∈ Finset.range (D + 1),
      ∑ ell ∈ Finset.range (L + 1),
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldCleanClassIndex hL hD ell δ)) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldCleanClassIndex hL hD 0 0)) : ℝ))
      ≤
      (Real.exp (((d : ℝ) - 1) ^ 2 / 4) *
        Real.exp ((D : ℝ) *
          (2 * (((6 * L + 12 * D +
            mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
            ((n * d - 2 * L - 4 * D : ℕ) : ℝ)))) *
      (Real.exp (((d : ℝ) - 1) / 2) *
        Real.exp ((L : ℝ) *
          (2 * (((2 * L + 4 * D +
            mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
            ((n * d - 2 * L - 4 * D : ℕ) : ℝ)))) := by
  have hloop_sum :
      ∀ δ ≤ D,
        (∑ ell ∈ Finset.range (L + 1),
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldCleanClassIndex hL hD ell δ)) : ℝ) /
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldCleanClassIndex hL hD 0 δ)) : ℝ)) ≤
          Real.exp (((d : ℝ) - 1) / 2) *
            Real.exp ((L : ℝ) *
              (2 * (((2 * L + 4 * D +
                mckayWormaldLSwitchingCollisionCoefficient d + 4 : ℕ) : ℝ)) /
                ((n * d - 2 * L - 4 * D : ℕ) : ℝ))) := by
    intro δ hδ
    apply mckayWormaldLSwitching_class_ratio_sum_le_exp_uniform_correction
      (idx := fun ell => mckayWormaldCleanClassIndex hL hD ell δ) hd
    · intro j hj
      apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldClassIndexPred, mckayWormaldCleanClassIndex,
          Nat.min_eq_left (show j + 1 ≤ L by omega),
          Nat.min_eq_left (show j ≤ L by omega)]
      · apply Prod.ext
        · apply Fin.ext
          simp [mckayWormaldClassIndexPred, mckayWormaldCleanClassIndex,
            Nat.min_eq_left hδ]
        · apply Fin.ext
          simp [mckayWormaldClassIndexPred, mckayWormaldCleanClassIndex]
    · intro j hj
      simp [mckayWormaldCleanClassIndex,
        Nat.min_eq_left (show j + 1 ≤ L by omega)]
    · intro j hj
      rfl
    · intro j hj
      exact hcard δ hδ j (by omega)
    · intro j hj
      exact hrectL δ hδ j (by omega)
    · intro j hj
      exact hloop_lower δ hδ j hj
    · intro j hj
      simp [mckayWormaldCleanClassIndex, Nat.min_eq_left hj]
    · exact hRmin
  have hdouble_sum :
      (∑ δ ∈ Finset.range (D + 1),
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldCleanClassIndex hL hD 0 δ)) : ℝ) /
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldCleanClassIndex hL hD 0 0)) : ℝ)) ≤
        Real.exp (((d : ℝ) - 1) ^ 2 / 4) *
          Real.exp ((D : ℝ) *
            (2 * (((6 * L + 12 * D +
              mckayWormaldDSwitchingCollisionCoefficient d : ℕ) : ℝ)) /
              ((n * d - 2 * L - 4 * D : ℕ) : ℝ))) := by
    apply mckayWormaldDSwitching_class_ratio_sum_le_exp_uniform_correction
      (idx := fun δ => mckayWormaldCleanClassIndex hL hD 0 δ) hd
    · intro j hj
      apply Prod.ext
      · apply Fin.ext
        rfl
      · apply Prod.ext
        · apply Fin.ext
          simp [mckayWormaldClassIndexDoublePred,
            mckayWormaldCleanClassIndex,
            Nat.min_eq_left (show j + 1 ≤ D by omega),
            Nat.min_eq_left (show j ≤ D by omega)]
        · apply Fin.ext
          simp [mckayWormaldClassIndexDoublePred,
            mckayWormaldCleanClassIndex]
    · intro j hj
      simp [mckayWormaldCleanClassIndex,
        Nat.min_eq_left (show j + 1 ≤ D by omega)]
    · intro j hj
      rfl
    · intro j hj
      exact hcard j (by omega) 0 (by omega)
    · intro j hj
      exact hrectD j (by omega) 0 (by omega)
    · intro j hj
      exact hdouble_lower j hj
    · intro j hj
      simp [mckayWormaldCleanClassIndex, Nat.min_eq_left hj]
    · exact hRmin
  apply mckayWormald_class_ratio_rectangle_sum_le_exp_product
    (loopIdx := fun δ ell => mckayWormaldCleanClassIndex hL hD ell δ)
    (doubleIdx := fun δ => mckayWormaldCleanClassIndex hL hD 0 δ)
  · intro δ hδ
    rfl
  · intro δ hδ
    exact hcard δ hδ 0 (by omega)
  · exact hcard 0 (by omega) 0 (by omega)
  · exact hloop_sum
  · exact hdouble_sum

/-- The predicate that a class index without triple links lies in the rectangle: at most `L` loops
and at most `D` double links. -/
def mckayWormaldNoTripleRectangle {n d L D : ℕ}
    (i : mckayWormaldNoTripleClassIndex n d) : Prop :=
  i.1.1.1 ≤ L ∧ i.1.2.1.1 ≤ D

/-- The pairs `(delta, ell) ∈ [0, D] × [0, L]` are in bijection with the class indices without
triple links that lie in the rectangle. -/
noncomputable def mckayWormaldCleanRectangleEquiv {n d L D : ℕ}
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1) :
    (Fin (D + 1) × Fin (L + 1)) ≃
      {i : mckayWormaldNoTripleClassIndex n d //
        mckayWormaldNoTripleRectangle (L := L) (D := D) i} where
  toFun z :=
    have hzell : z.2.1 ≤ L := by omega
    have hzdelta : z.1.1 ≤ D := by omega
    ⟨⟨mckayWormaldCleanClassIndex hL hD z.2.1 z.1.1, rfl⟩, by
      constructor
      · change min z.2.1 L ≤ L
        exact Nat.min_le_right _ _
      · change min z.1.1 D ≤ D
        exact Nat.min_le_right _ _⟩
  invFun i := by
    have hi : i.1.1.1 ≤ L ∧ i.1.1.2.1.1 ≤ D := by
      simpa [mckayWormaldNoTripleRectangle] using i.2
    exact
      (⟨i.1.1.2.1.1, by omega⟩, ⟨i.1.1.1, by omega⟩)
  left_inv z := by
    have hzell : z.2.1 ≤ L := by omega
    have hzdelta : z.1.1 ≤ D := by omega
    dsimp
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldCleanClassIndex, Nat.min_eq_left hzdelta]
    · apply Fin.ext
      simp [mckayWormaldCleanClassIndex, Nat.min_eq_left hzell]
  right_inv i := by
    have hi : i.1.1.1 ≤ L ∧ i.1.1.2.1.1 ≤ D := by
      simpa [mckayWormaldNoTripleRectangle] using i.2
    dsimp
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldCleanClassIndex, Nat.min_eq_left hi.1]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldCleanClassIndex, Nat.min_eq_left hi.2]
      · apply Fin.ext
        simpa [mckayWormaldCleanClassIndex] using i.1.2.symm

/-- The sum over the rectangle of `|C_(ell, delta, 0)| / |pairings|` equals the sum of
`|C_i| / |pairings|` over the class indices `i` without triple links in the rectangle. -/
theorem mckayWormald_cleanClass_rectangle_sum_eq_filtered
    {n d L D : ℕ}
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1) :
    (∑ δ ∈ Finset.range (D + 1),
      ∑ ell ∈ Finset.range (L + 1),
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldCleanClassIndex hL hD ell δ)) : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) =
      ∑ i ∈ (Finset.univ.filter
        (fun i : mckayWormaldNoTripleClassIndex n d =>
          mckayWormaldNoTripleRectangle (L := L) (D := D) i)),
        (Fintype.card (mckayWormaldConfigurationClass i.1) : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
  let P : mckayWormaldNoTripleClassIndex n d → Prop :=
    mckayWormaldNoTripleRectangle (L := L) (D := D)
  let f : mckayWormaldNoTripleClassIndex n d → ℝ := fun i =>
    (Fintype.card (mckayWormaldConfigurationClass i.1) : ℝ) /
      (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)
  have hsub :
      (∑ i ∈ (Finset.univ.filter P), f i) =
        ∑ i : {i : mckayWormaldNoTripleClassIndex n d // P i}, f i.1 := by
    exact Finset.sum_subtype (Finset.univ.filter P)
      (by intro i; simp [P]) f
  have hequiv :
      (∑ z : Fin (D + 1) × Fin (L + 1),
        f ((mckayWormaldCleanRectangleEquiv hL hD) z).1) =
        ∑ i : {i : mckayWormaldNoTripleClassIndex n d // P i}, f i.1 := by
    apply Fintype.sum_equiv (mckayWormaldCleanRectangleEquiv hL hD)
      (fun z => f ((mckayWormaldCleanRectangleEquiv hL hD) z).1)
      (fun i => f i.1)
    intro z
    rfl
  calc
    (∑ δ ∈ Finset.range (D + 1),
      ∑ ell ∈ Finset.range (L + 1),
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldCleanClassIndex hL hD ell δ)) : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) =
        ∑ z : Fin (D + 1) × Fin (L + 1),
          f ((mckayWormaldCleanRectangleEquiv hL hD) z).1 := by
      rw [Finset.sum_range]
      simp only [Finset.sum_range]
      rw [← Finset.univ_product_univ, Finset.sum_product]
      rfl
    _ = ∑ i : {i : mckayWormaldNoTripleClassIndex n d // P i}, f i.1 := hequiv
    _ = ∑ i ∈ (Finset.univ.filter P), f i := hsub.symm
    _ = ∑ i ∈ (Finset.univ.filter
        (fun i : mckayWormaldNoTripleClassIndex n d =>
          mckayWormaldNoTripleRectangle (L := L) (D := D) i)),
        (Fintype.card (mckayWormaldConfigurationClass i.1) : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
      rfl

/-- The total mass of the classes without triple links splits as the sum over the rectangle plus
the sum over the classes outside it. -/
theorem mckayWormaldNoTripleClass_sum_eq_clean_rectangle_add_tail
    {n d L D : ℕ}
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1) :
    (∑ i : mckayWormaldNoTripleClassIndex n d,
      (Fintype.card (mckayWormaldConfigurationClass i.1) : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) =
      (∑ δ ∈ Finset.range (D + 1),
        ∑ ell ∈ Finset.range (L + 1),
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldCleanClassIndex hL hD ell δ)) : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) +
      ∑ i ∈ (Finset.univ.filter
        (fun i : mckayWormaldNoTripleClassIndex n d =>
          ¬ mckayWormaldNoTripleRectangle (L := L) (D := D) i)),
        (Fintype.card (mckayWormaldConfigurationClass i.1) : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
  let P : mckayWormaldNoTripleClassIndex n d → Prop :=
    mckayWormaldNoTripleRectangle (L := L) (D := D)
  let f : mckayWormaldNoTripleClassIndex n d → ℝ := fun i =>
    (Fintype.card (mckayWormaldConfigurationClass i.1) : ℝ) /
      (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)
  have hrect :
      (∑ δ ∈ Finset.range (D + 1),
        ∑ ell ∈ Finset.range (L + 1),
          f (⟨mckayWormaldCleanClassIndex hL hD ell δ, rfl⟩ :
            mckayWormaldNoTripleClassIndex n d)) =
        ∑ i ∈ (Finset.univ.filter P), f i := by
    exact mckayWormald_cleanClass_rectangle_sum_eq_filtered hL hD
  calc
    (∑ i : mckayWormaldNoTripleClassIndex n d, f i) =
        (∑ i ∈ (Finset.univ.filter P), f i) +
          ∑ i ∈ (Finset.univ.filter (fun i => ¬ P i)), f i := by
      symm
      exact Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (mckayWormaldNoTripleClassIndex n d)) P f
    _ = (∑ δ ∈ Finset.range (D + 1),
        ∑ ell ∈ Finset.range (L + 1),
          f (⟨mckayWormaldCleanClassIndex hL hD ell δ, rfl⟩ :
            mckayWormaldNoTripleClassIndex n d)) +
          ∑ i ∈ (Finset.univ.filter (fun i => ¬ P i)), f i := by
      rw [hrect]
    _ = (∑ δ ∈ Finset.range (D + 1),
        ∑ ell ∈ Finset.range (L + 1),
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldCleanClassIndex hL hD ell δ)) : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) +
          ∑ i ∈ (Finset.univ.filter
            (fun i : mckayWormaldNoTripleClassIndex n d =>
              ¬ mckayWormaldNoTripleRectangle (L := L) (D := D) i)),
            (Fintype.card (mckayWormaldConfigurationClass i.1) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
      rfl

/-- The event that a pairing without triple links lies outside the rectangle: it has more than `L`
loops or more than `D` double links. -/
def mckayWormaldNoTripleOutsideEvent {n d L D : ℕ}
    (p : mckayWormaldNoTripleCarrier n d) : Prop :=
  mckayWormaldLoopPairCount p.1.1 > L ∨
    mckayWormaldDoubleLinkCount p.1.1 > D

/-- The loop coordinate of the class index of a pairing is its number of loops. -/
lemma mckayWormaldNoTripleClassIndexOf_loopCount_eq {n d : ℕ}
    (p : mckayWormaldNoTripleCarrier n d) :
    (mckayWormaldNoTripleClassIndexOf p).1.1.1 =
        mckayWormaldLoopPairCount p.1.1 := by
  have h := mckayWormaldConfigurationClass_loopCount_eq
    (mckayWormaldClassIndexOf p.1)
    (⟨p.1, rfl⟩ :
      mckayWormaldConfigurationClass (mckayWormaldClassIndexOf p.1))
  simpa [mckayWormaldNoTripleClassIndexOf] using h.symm

lemma mckayWormaldNoTripleClassIndexOf_doubleLinkCount_eq {n d : ℕ}
    (p : mckayWormaldNoTripleCarrier n d) :
    (mckayWormaldNoTripleClassIndexOf p).1.2.1.1 =
        mckayWormaldDoubleLinkCount p.1.1 := by
  have h := mckayWormaldConfigurationClass_doubleLinkCount_eq
    (mckayWormaldClassIndexOf p.1)
    (⟨p.1, rfl⟩ :
      mckayWormaldConfigurationClass (mckayWormaldClassIndexOf p.1))
  simpa [mckayWormaldNoTripleClassIndexOf] using h.symm

/-- A pairing without triple links is in the outside event iff its class index is not in the
rectangle. -/
lemma mckayWormaldNoTripleOutsideEvent_iff_not_rectangle {n d L D : ℕ}
    (p : mckayWormaldNoTripleCarrier n d) :
    mckayWormaldNoTripleOutsideEvent (L := L) (D := D) p ↔
      ¬ mckayWormaldNoTripleRectangle (L := L) (D := D)
        (mckayWormaldNoTripleClassIndexOf p) := by
  constructor
  · intro hp hrect
    have hrect' :
        (mckayWormaldNoTripleClassIndexOf p).1.1.1 ≤ L ∧
          (mckayWormaldNoTripleClassIndexOf p).1.2.1.1 ≤ D := by
      simpa [mckayWormaldNoTripleRectangle] using hrect
    rcases hp with hloop | hdouble
    · have hidx := mckayWormaldNoTripleClassIndexOf_loopCount_eq p
      omega
    · have hidx := mckayWormaldNoTripleClassIndexOf_doubleLinkCount_eq p
      omega
  · intro hp
    by_cases hle : (mckayWormaldNoTripleClassIndexOf p).1.1.1 ≤ L
    · have hdelta :
          ¬ (mckayWormaldNoTripleClassIndexOf p).1.2.1.1 ≤ D := by
        intro hdelta
        apply hp
        exact (show mckayWormaldNoTripleRectangle (L := L) (D := D)
          (mckayWormaldNoTripleClassIndexOf p) from ⟨hle, hdelta⟩)
      right
      have hidx := mckayWormaldNoTripleClassIndexOf_doubleLinkCount_eq p
      omega
    · left
      have hidx := mckayWormaldNoTripleClassIndexOf_loopCount_eq p
      omega

/-- The pairings without triple links outside the rectangle are equivalent to the disjoint union
of the classes outside the rectangle. -/
noncomputable def mckayWormaldNoTripleOutsideEventEquiv {n d L D : ℕ} :
    {p : mckayWormaldNoTripleCarrier n d //
      mckayWormaldNoTripleOutsideEvent (L := L) (D := D) p} ≃
      Σ i : {i : mckayWormaldNoTripleClassIndex n d //
          ¬ mckayWormaldNoTripleRectangle (L := L) (D := D) i},
        mckayWormaldConfigurationClass i.1.1 := by
  let e0 :
      (Σ i : mckayWormaldNoTripleClassIndex n d,
        {p : mckayWormaldNoTripleCarrier n d //
          mckayWormaldNoTripleClassIndexOf p = i}) ≃
        mckayWormaldNoTripleCarrier n d :=
    Equiv.sigmaFiberEquiv
      (mckayWormaldNoTripleClassIndexOf (n := n) (d := d))
  let e1 :
      {x : (Σ i : mckayWormaldNoTripleClassIndex n d,
          {p : mckayWormaldNoTripleCarrier n d //
            mckayWormaldNoTripleClassIndexOf p = i}) //
        ¬ mckayWormaldNoTripleRectangle (L := L) (D := D) x.1} ≃
        {p : mckayWormaldNoTripleCarrier n d //
          mckayWormaldNoTripleOutsideEvent (L := L) (D := D) p} :=
    Equiv.subtypeEquiv e0
      (by
        intro x
        rw [show e0 x = x.2.1 by
          dsimp [e0]
          exact Equiv.sigmaFiberEquiv_apply _ x]
        simpa [x.2.2] using
          (mckayWormaldNoTripleOutsideEvent_iff_not_rectangle
            (L := L) (D := D) x.2.1).symm)
  let e2 :=
    Equiv.subtypeSigmaEquiv
      (fun i : mckayWormaldNoTripleClassIndex n d =>
        {p : mckayWormaldNoTripleCarrier n d //
          mckayWormaldNoTripleClassIndexOf p = i})
      (fun i => ¬ mckayWormaldNoTripleRectangle (L := L) (D := D) i)
  let e3 :
      (Σ i : {i : mckayWormaldNoTripleClassIndex n d //
          ¬ mckayWormaldNoTripleRectangle (L := L) (D := D) i},
        {p : mckayWormaldNoTripleCarrier n d //
          mckayWormaldNoTripleClassIndexOf p = i.1}) ≃
      Σ i : {i : mckayWormaldNoTripleClassIndex n d //
          ¬ mckayWormaldNoTripleRectangle (L := L) (D := D) i},
        mckayWormaldConfigurationClass i.1.1 :=
    Equiv.sigmaCongrRight (fun i =>
      mckayWormaldNoTripleFiberEquiv i.1)
  exact e1.symm.trans (e2.trans e3)

set_option maxHeartbeats 1200000 in
/-- The total mass of the classes outside the rectangle, relative to the number of pairings, is the
probability of the outside event. -/
theorem mckayWormaldNoTripleClass_outside_sum_eq_event_card_div_pairing_card
    {n d L D : ℕ} :
    (∑ i ∈ (Finset.univ.filter
        (fun i : mckayWormaldNoTripleClassIndex n d =>
          ¬ mckayWormaldNoTripleRectangle (L := L) (D := D) i)),
        (Fintype.card (mckayWormaldConfigurationClass i.1) : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) =
      (Fintype.card
        {p : mckayWormaldNoTripleCarrier n d //
          mckayWormaldNoTripleOutsideEvent (L := L) (D := D) p} : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
  let P : mckayWormaldNoTripleClassIndex n d → Prop :=
    fun i => ¬ mckayWormaldNoTripleRectangle (L := L) (D := D) i
  let f : mckayWormaldNoTripleClassIndex n d → ℝ := fun i =>
    (Fintype.card (mckayWormaldConfigurationClass i.1) : ℝ) /
      (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)
  have hsub :
      (∑ i ∈ (Finset.univ.filter P), f i) =
        ∑ i : {i : mckayWormaldNoTripleClassIndex n d // P i}, f i.1 := by
    exact Finset.sum_subtype (Finset.univ.filter P)
      (by intro i; simp [P]) f
  have hcard := Fintype.card_congr
    (mckayWormaldNoTripleOutsideEventEquiv
      (n := n) (d := d) (L := L) (D := D))
  rw [Fintype.card_sigma] at hcard
  have hcardR :
      (Fintype.card
          {p : mckayWormaldNoTripleCarrier n d //
            mckayWormaldNoTripleOutsideEvent (L := L) (D := D) p} : ℝ) =
        ∑ i : {i : mckayWormaldNoTripleClassIndex n d // P i},
          (Fintype.card (mckayWormaldConfigurationClass i.1.1) : ℝ) := by
    exact_mod_cast hcard
  calc
    (∑ i ∈ (Finset.univ.filter
        (fun i : mckayWormaldNoTripleClassIndex n d =>
          ¬ mckayWormaldNoTripleRectangle (L := L) (D := D) i)),
        (Fintype.card (mckayWormaldConfigurationClass i.1) : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) =
        ∑ i ∈ Finset.univ.filter P, f i := by
      rfl
    _ = ∑ i : {i : mckayWormaldNoTripleClassIndex n d // P i}, f i.1 := hsub
    _ = (∑ i : {i : mckayWormaldNoTripleClassIndex n d // P i},
        (Fintype.card (mckayWormaldConfigurationClass i.1.1) : ℝ)) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
      dsimp [f]
      rw [Finset.sum_div]
    _ = (Fintype.card
          {p : mckayWormaldNoTripleCarrier n d //
            mckayWormaldNoTripleOutsideEvent (L := L) (D := D) p} : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
      rw [hcardR]

/-- The loop tail event: the pairing has more than `L` loops. -/
def mckayWormaldNoTripleLoopTailEvent {n d L : ℕ}
    (p : mckayWormaldNoTripleCarrier n d) : Prop :=
  mckayWormaldLoopPairCount p.1.1 > L

/-- The double-link tail event: the pairing has more than `D` double links. -/
def mckayWormaldNoTripleDoubleLinkTailEvent {n d D : ℕ}
    (p : mckayWormaldNoTripleCarrier n d) : Prop :=
  mckayWormaldDoubleLinkCount p.1.1 > D

set_option maxHeartbeats 800000 in
/-- The probability of the outside event is at most the sum of the probabilities of the loop tail
and the double-link tail. -/
theorem mckayWormaldNoTripleOutsideProbability_le_loop_add_double
    {n d L D : ℕ} :
    (Fintype.card
        {p : mckayWormaldNoTripleCarrier n d //
          mckayWormaldNoTripleOutsideEvent (L := L) (D := D) p} : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)
      ≤
      (Fintype.card
          {p : mckayWormaldNoTripleCarrier n d //
            mckayWormaldNoTripleLoopTailEvent (L := L) p} : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) +
        (Fintype.card
          {p : mckayWormaldNoTripleCarrier n d //
            mckayWormaldNoTripleDoubleLinkTailEvent (D := D) p} : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
  let e :
      {p : mckayWormaldNoTripleCarrier n d //
        mckayWormaldNoTripleOutsideEvent (L := L) (D := D) p} ≃
      {p : mckayWormaldNoTripleCarrier n d //
        mckayWormaldLoopPairCount p.1.1 > L ∨
          mckayWormaldDoubleLinkCount p.1.1 > D} :=
    Equiv.subtypeEquiv (Equiv.refl _)
      (by
        intro p
        simp [mckayWormaldNoTripleOutsideEvent])
  have hcardEq :
      Fintype.card
          {p : mckayWormaldNoTripleCarrier n d //
            mckayWormaldNoTripleOutsideEvent (L := L) (D := D) p} =
        Fintype.card
          {p : mckayWormaldNoTripleCarrier n d //
            mckayWormaldLoopPairCount p.1.1 > L ∨
              mckayWormaldDoubleLinkCount p.1.1 > D} :=
    Fintype.card_congr e
  have hcard :
      Fintype.card
          {p : mckayWormaldNoTripleCarrier n d //
            mckayWormaldNoTripleOutsideEvent (L := L) (D := D) p} ≤
        Fintype.card {p : mckayWormaldNoTripleCarrier n d //
          mckayWormaldLoopPairCount p.1.1 > L} +
          Fintype.card {p : mckayWormaldNoTripleCarrier n d //
            mckayWormaldDoubleLinkCount p.1.1 > D} := by
    rw [hcardEq]
    exact Fintype.card_subtype_or _ _
  have hcardR :
      (Fintype.card
          {p : mckayWormaldNoTripleCarrier n d //
            mckayWormaldNoTripleOutsideEvent (L := L) (D := D) p} : ℝ) ≤
        (Fintype.card {p : mckayWormaldNoTripleCarrier n d //
          mckayWormaldLoopPairCount p.1.1 > L} : ℝ) +
          (Fintype.card {p : mckayWormaldNoTripleCarrier n d //
            mckayWormaldDoubleLinkCount p.1.1 > D} : ℝ) := by
    exact_mod_cast hcard
  calc
    (Fintype.card
          {p : mckayWormaldNoTripleCarrier n d //
            mckayWormaldNoTripleOutsideEvent (L := L) (D := D) p} : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)
      ≤
      ((Fintype.card {p : mckayWormaldNoTripleCarrier n d //
          mckayWormaldLoopPairCount p.1.1 > L} : ℝ) +
        (Fintype.card {p : mckayWormaldNoTripleCarrier n d //
          mckayWormaldDoubleLinkCount p.1.1 > D} : ℝ)) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) :=
      div_le_div_of_nonneg_right hcardR (Nat.cast_nonneg _)
    _ =
      (Fintype.card {p : mckayWormaldNoTripleCarrier n d //
          mckayWormaldNoTripleLoopTailEvent (L := L) p} : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) +
      (Fintype.card {p : mckayWormaldNoTripleCarrier n d //
          mckayWormaldNoTripleDoubleLinkTailEvent (D := D) p} : ℝ) /
      (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
      rw [add_div]
      have hloopCard :
          Fintype.card {p : mckayWormaldNoTripleCarrier n d //
            mckayWormaldLoopPairCount p.1.1 > L} =
            Fintype.card {p : mckayWormaldNoTripleCarrier n d //
              mckayWormaldNoTripleLoopTailEvent (L := L) p} :=
        Fintype.card_congr
          (Equiv.subtypeEquiv (Equiv.refl _)
            (by
              intro p
              simp [mckayWormaldNoTripleLoopTailEvent]))
      have hdoubleCard :
          Fintype.card {p : mckayWormaldNoTripleCarrier n d //
            mckayWormaldDoubleLinkCount p.1.1 > D} =
            Fintype.card {p : mckayWormaldNoTripleCarrier n d //
              mckayWormaldNoTripleDoubleLinkTailEvent (D := D) p} :=
        Fintype.card_congr
          (Equiv.subtypeEquiv (Equiv.refl _)
            (by
              intro p
              simp [mckayWormaldNoTripleDoubleLinkTailEvent]))
      rw [hloopCard, hdoubleCard]

/-- A pairing with more than `L` loops has a set of `L + 1` canonical loop pairs. -/
lemma mckayWormaldNoTripleLoopTail_exists_subset {n d L : ℕ}
    {p : mckayWormaldNoTripleCarrier n d}
    (hL : mckayWormaldLoopPairCount p.1.1 > L) :
    ∃ s : Finset (Fin n × Fin d),
      s ⊆ mckayWormaldLoopPairFinset p.1.1 ∧ s.card = L + 1 := by
  have hle : L + 1 ≤ (mckayWormaldLoopPairFinset p.1.1).card := by
    unfold mckayWormaldLoopPairCount at hL
    omega
  obtain ⟨s, hs, hcard⟩ :=
    Finset.exists_subset_card_eq hle
  exact ⟨s, hs, hcard⟩

/-- The partial pairing obtained by restricting a pairing `p` to the pairs `{x, p x}` with
`x ∈ s`. -/
def mckayWormaldPartialPairingOfFinset {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinitePairingOn α) (s : Finset α) : PartialPairing α where
  support := s ∪ s.image p.1
  mate := fun x => ⟨p.1 x.1, by
    rcases Finset.mem_union.mp x.2 with hx | hx
    · exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_image.mpr ⟨x.1, hx, rfl⟩))
    · rcases Finset.mem_image.mp hx with ⟨y, hy, hxy⟩
      apply Finset.mem_union.mpr
      left
      have hpx : p.1 x.1 = y := by
        rw [← hxy]
        exact p.property.1 y
      rw [hpx]
      exact hy⟩
  involutive := by
    intro x
    apply Subtype.ext
    change p.1 (p.1 x.1) = x.1
    exact p.property.1 x.1
  fixedFree := by
    intro x h
    apply p.property.2 x.1
    exact congrArg Subtype.val h

lemma mckayWormaldPartialPairingOfFinset_extends
    {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinitePairingOn α) (s : Finset α) :
    pairingExtends (mckayWormaldPartialPairingOfFinset p s) p := by
  intro x
  rfl

lemma mckayWormaldPartialPairingOfFinset_support_card
    {α : Type*} [Fintype α] [DecidableEq α]
    (p : FinitePairingOn α) (s : Finset α)
    (hdisj : Disjoint s (s.image p.1)) :
    (mckayWormaldPartialPairingOfFinset p s).support.card = 2 * s.card := by
  change (s ∪ s.image p.1).card = 2 * s.card
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun x y h => by
      calc
        x = p.1 (p.1 x) := (p.property.1 x).symm
        _ = p.1 (p.1 y) := congrArg p.1 h
        _ = y := p.property.1 y)]
  omega

lemma mckayWormaldNoTripleLoopTail_exists_partialPairing {n d L : ℕ}
    {p : mckayWormaldNoTripleCarrier n d}
    (hL : mckayWormaldLoopPairCount p.1.1 > L) :
    ∃ q : PartialPairing (Fin n × Fin d),
      q.support.card = 2 * (L + 1) ∧ pairingExtends q p.1.1 := by
  obtain ⟨s, hs, hscard⟩ :=
    mckayWormaldNoTripleLoopTail_exists_subset hL
  let p0 : FinitePairingOn (Fin n × Fin d) := p.1.1
  have hs0 : s ⊆ mckayWormaldLoopPairFinset p0 := by
    exact hs
  have hdisj : Disjoint s (s.image p0.1) := by
    apply Finset.disjoint_of_subset_left hs0
    apply Finset.disjoint_of_subset_right
      (Finset.image_subset_image hs0)
    exact mckayWormaldLoopPairFinset_disjoint_image p0
  let q := mckayWormaldPartialPairingOfFinset p0 s
  refine ⟨q, ?_, ?_⟩
  · simpa [q, hscard] using
      mckayWormaldPartialPairingOfFinset_support_card p0 s hdisj
  · simpa [q] using mckayWormaldPartialPairingOfFinset_extends p0 s

set_option maxHeartbeats 2400000 in
/-- The probability that a uniformly random pairing is truncated (at most one loop per vertex and at
most three links between two vertices, `mckayWormaldTruncated`) and has no triple links equals
`P(simple) · ∑_{ell ≤ L, delta ≤ D} |C_(ell, delta, 0)| / |C_(0,0,0)|` plus the probability of the
event outside the rectangle. -/
theorem mckayWormaldNoTripleCarrier_probability_eq_simplePairing_mul_clean_ratio_add_outside
    {n d L D : ℕ}
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hzero : 0 < Fintype.card
      (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d))) :
    (Fintype.card (mckayWormaldNoTripleCarrier n d) : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) =
      simplePairingProbability n d *
          (∑ δ ∈ Finset.range (D + 1),
            ∑ ell ∈ Finset.range (L + 1),
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldCleanClassIndex hL hD ell δ)) : ℝ) /
                (Fintype.card
                  (mckayWormaldConfigurationClass
                    (mckayWormaldCleanClassIndex hL hD 0 0)) : ℝ)) +
        (Fintype.card
          {p : mckayWormaldNoTripleCarrier n d //
            mckayWormaldNoTripleOutsideEvent (L := L) (D := D) p} : ℝ) /
          (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
  let pairingCard : ℝ := Fintype.card (FinitePairingOn (Fin n × Fin d))
  let zeroCard : ℝ := Fintype.card
    (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d))
  have hzero_real : (0 : ℝ) <
      (Fintype.card
        (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d)) : ℝ) := by
    exact_mod_cast hzero
  have hzero' : 0 < zeroCard := by
    simpa [zeroCard] using hzero_real
  have hclean :
      (∑ δ ∈ Finset.range (D + 1),
        ∑ ell ∈ Finset.range (L + 1),
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldCleanClassIndex hL hD ell δ)) : ℝ) /
            pairingCard) =
        (zeroCard / pairingCard) *
          (∑ δ ∈ Finset.range (D + 1),
            ∑ ell ∈ Finset.range (L + 1),
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldCleanClassIndex hL hD ell δ)) : ℝ) /
                zeroCard) := by
    have hterm : ∀ δ ≤ D, ∀ ell ≤ L,
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldCleanClassIndex hL hD ell δ)) : ℝ) /
            pairingCard =
          (zeroCard / pairingCard) *
            ((Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldCleanClassIndex hL hD ell δ)) : ℝ) /
              zeroCard) := by
      intro δ hδ ell hell
      by_cases hpairing : pairingCard = 0
      · simp only [hpairing, div_zero, zero_mul]
      · field_simp [hpairing, ne_of_gt hzero']
    calc
      (∑ δ ∈ Finset.range (D + 1),
          ∑ ell ∈ Finset.range (L + 1),
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldCleanClassIndex hL hD ell δ)) : ℝ) /
              pairingCard) =
          ∑ δ ∈ Finset.range (D + 1),
            ∑ ell ∈ Finset.range (L + 1),
              (zeroCard / pairingCard) *
                ((Fintype.card
                  (mckayWormaldConfigurationClass
                    (mckayWormaldCleanClassIndex hL hD ell δ)) : ℝ) /
                  zeroCard) := by
        apply Finset.sum_congr rfl
        intro δ hδ
        apply Finset.sum_congr rfl
        intro ell hell
        exact hterm δ (by
          have hδ' : δ < D + 1 := Finset.mem_range.mp hδ
          omega) ell (by
          have hell' : ell < L + 1 := Finset.mem_range.mp hell
          omega)
      _ = (zeroCard / pairingCard) *
          (∑ δ ∈ Finset.range (D + 1),
            ∑ ell ∈ Finset.range (L + 1),
              (Fintype.card
                (mckayWormaldConfigurationClass
                  (mckayWormaldCleanClassIndex hL hD ell δ)) : ℝ) /
                zeroCard) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro δ hδ
        rw [Finset.mul_sum]
  have hpartition :=
    mckayWormaldNoTripleCarrier_card_div_pairing_card_eq_sum_class_ratios n d
  have hsplit := mckayWormaldNoTripleClass_sum_eq_clean_rectangle_add_tail hL hD
  have houtside :=
    mckayWormaldNoTripleClass_outside_sum_eq_event_card_div_pairing_card
      (n := n) (d := d) (L := L) (D := D)
  calc
    (Fintype.card (mckayWormaldNoTripleCarrier n d) : ℝ) /
        (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) =
        ∑ i : mckayWormaldNoTripleClassIndex n d,
          (Fintype.card (mckayWormaldConfigurationClass i.1) : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := hpartition
    _ =
        (∑ δ ∈ Finset.range (D + 1),
          ∑ ell ∈ Finset.range (L + 1),
            (Fintype.card
              (mckayWormaldConfigurationClass
                (mckayWormaldCleanClassIndex hL hD ell δ)) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ)) +
          ∑ i ∈ (Finset.univ.filter
            (fun i : mckayWormaldNoTripleClassIndex n d =>
              ¬ mckayWormaldNoTripleRectangle (L := L) (D := D) i)),
            (Fintype.card (mckayWormaldConfigurationClass i.1) : ℝ) /
              (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := hsplit
    _ =
        simplePairingProbability n d *
            (∑ δ ∈ Finset.range (D + 1),
              ∑ ell ∈ Finset.range (L + 1),
                (Fintype.card
                  (mckayWormaldConfigurationClass
                    (mckayWormaldCleanClassIndex hL hD ell δ)) : ℝ) /
                  (Fintype.card
                    (mckayWormaldConfigurationClass
                      (mckayWormaldCleanClassIndex hL hD 0 0)) : ℝ)) +
          (Fintype.card
            {p : mckayWormaldNoTripleCarrier n d //
              mckayWormaldNoTripleOutsideEvent (L := L) (D := D) p} : ℝ) /
            (Fintype.card (FinitePairingOn (Fin n × Fin d)) : ℝ) := by
      rw [hclean, houtside]
      rw [simplePairingProbability_eq_mckayWormaldZeroClass_card_div_pairing_card n d]
      rfl

end
end
end Games.FeigeKilian
