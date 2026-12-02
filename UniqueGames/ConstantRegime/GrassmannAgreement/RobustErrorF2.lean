import UniqueGames.ConstantRegime.GrassmannAgreement.LiftDecodeF2

/-!
# Error recurrence for the binary high-consistency route

This file formalizes the robust-error recurrence arithmetic for the binary
high-consistency route.

The geometric descent and lift theorems prove one-step estimates.  Here we isolate the resulting
crude recurrence: after descent to planes, write

`E = 3^(r - 2) * ξ`.

The planar decoder gives miss at most `8E`, and each lift step has the form

`μ' ≤ 3 * (E + μ)`.

The coefficient recurrence below packages that calculation and proves that the final crude error
is absorbed by the public budget `robustGrassmannErrorF2 r ξ = 100 * 9^r * ξ`.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement

/--
Coefficient for the crude lift recurrence after the planar step.

`crudeLiftCoeffF2 0 = 8` is the planar `8ε₂` loss.  The successor clause is the lift estimate
`μ' ≤ 3 * (E + μ)` with all descent errors bounded by the common quantity `E`.
-/
def crudeLiftCoeffF2 : ℕ → ℝ
  | 0 => 8
  | t + 1 => 3 * (1 + crudeLiftCoeffF2 t)

lemma crudeLiftCoeffF2_nonneg (t : ℕ) :
    0 ≤ crudeLiftCoeffF2 t := by
  induction t with
  | zero =>
      norm_num [crudeLiftCoeffF2]
  | succ t ht =>
      simp [crudeLiftCoeffF2]
      nlinarith

lemma eight_le_crudeLiftCoeffF2 (t : ℕ) :
    (8 : ℝ) ≤ crudeLiftCoeffF2 t := by
  induction t with
  | zero =>
      norm_num [crudeLiftCoeffF2]
  | succ t ht =>
      simp [crudeLiftCoeffF2]
      nlinarith

/-- Closed-form upper bound for the crude lift recurrence. -/
lemma crudeLiftCoeffF2_le_closed (t : ℕ) :
    crudeLiftCoeffF2 t ≤ 10 * (3 : ℝ) ^ t - 3 / 2 := by
  induction t with
  | zero =>
      norm_num [crudeLiftCoeffF2]
  | succ t ht =>
      calc
        crudeLiftCoeffF2 (t + 1) = 3 * (1 + crudeLiftCoeffF2 t) := by
          simp [crudeLiftCoeffF2]
        _ ≤ 3 * (1 + (10 * (3 : ℝ) ^ t - 3 / 2)) := by
          nlinarith
        _ = 10 * (3 : ℝ) ^ (t + 1) - 3 / 2 := by
          ring

lemma crudeLiftCoeffF2_le_ten_mul_pow (t : ℕ) :
    crudeLiftCoeffF2 t ≤ 10 * (3 : ℝ) ^ t := by
  have h := crudeLiftCoeffF2_le_closed t
  nlinarith

/-- Crude full-chain miss budget before replacing it by the public generous budget. -/
def fullHighConsistencyErrorCrudeF2 (r : ℕ) (ξ : ℝ) : ℝ :=
  crudeLiftCoeffF2 (r - 2) * ((3 : ℝ) ^ (r - 2) * ξ)

lemma fullHighConsistencyErrorCrudeF2_nonneg {r : ℕ} {ξ : ℝ} (hξ0 : 0 ≤ ξ) :
    0 ≤ fullHighConsistencyErrorCrudeF2 r ξ := by
  unfold fullHighConsistencyErrorCrudeF2
  have hcoeff := crudeLiftCoeffF2_nonneg (r - 2)
  positivity

/--
The planar `8ε₂` loss is absorbed by the crude full-chain budget once
`ε₂ ≤ 3^(r - 2) ξ`.
-/
lemma planeError_le_fullHighConsistencyErrorCrudeF2
    {r : ℕ} {ξ ε₂ : ℝ}
    (hξ0 : 0 ≤ ξ)
    (hε₂ : ε₂ ≤ (3 : ℝ) ^ (r - 2) * ξ) :
    8 * ε₂ ≤ fullHighConsistencyErrorCrudeF2 r ξ := by
  let E : ℝ := (3 : ℝ) ^ (r - 2) * ξ
  have hE0 : 0 ≤ E := by
    unfold E
    positivity
  have hcoeff : (8 : ℝ) ≤ crudeLiftCoeffF2 (r - 2) :=
    eight_le_crudeLiftCoeffF2 (r - 2)
  unfold fullHighConsistencyErrorCrudeF2
  change 8 * ε₂ ≤ crudeLiftCoeffF2 (r - 2) * E
  have hleft : 8 * ε₂ ≤ 8 * E := by
    nlinarith
  have hright : 8 * E ≤ crudeLiftCoeffF2 (r - 2) * E :=
    mul_le_mul_of_nonneg_right hcoeff hE0
  exact le_trans hleft hright

/--
One crude lift step for the Section 6 recurrence.  If the current descent error is bounded by
`E` and the previous miss is bounded by `c_t E`, then the next miss is bounded by
`c_{t+1} E`.
-/
theorem highConsistencyLiftError_le_crudeLiftCoeffF2_succ
    {j t : ℕ} {E ε μ : ℝ}
    (hj : 2 ≤ j)
    (hε : ε ≤ E)
    (hμ : μ ≤ crudeLiftCoeffF2 t * E)
    (hadd_nonneg : 0 ≤ ε + μ) :
    highConsistencyLiftError (grassmannDiagonalMass 2 j) ε μ ≤
      crudeLiftCoeffF2 (t + 1) * E := by
  have hstep :
      highConsistencyLiftError (grassmannDiagonalMass 2 j) ε μ ≤ 3 * (ε + μ) :=
    highConsistencyLiftError_F2_le_three_mul_add hj hadd_nonneg
  have hsum : ε + μ ≤ E + crudeLiftCoeffF2 t * E := by
    nlinarith
  calc
    highConsistencyLiftError (grassmannDiagonalMass 2 j) ε μ ≤ 3 * (ε + μ) := hstep
    _ ≤ 3 * (E + crudeLiftCoeffF2 t * E) := by
      nlinarith
    _ = crudeLiftCoeffF2 (t + 1) * E := by
      simp [crudeLiftCoeffF2]
      ring

lemma pow_three_mul_self_le_pow_nine
    (n r : ℕ) (hnr : n ≤ r) :
    (3 : ℝ) ^ n * (3 : ℝ) ^ n ≤ (9 : ℝ) ^ r := by
  have hsum : n + n = 2 * n := by omega
  have hprod_eq : (3 : ℝ) ^ n * (3 : ℝ) ^ n = (9 : ℝ) ^ n := by
    calc
      (3 : ℝ) ^ n * (3 : ℝ) ^ n = (3 : ℝ) ^ (n + n) := by
        rw [← pow_add]
      _ = (3 : ℝ) ^ (2 * n) := by
        rw [hsum]
      _ = ((3 : ℝ) ^ 2) ^ n := by
        rw [pow_mul]
      _ = (9 : ℝ) ^ n := by
        norm_num
  rw [hprod_eq]
  exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 9) hnr

/--
The Section 6 crude full-chain error is absorbed by the generous public budget used by the
eventual vertexwise decoder.
-/
theorem fullHighConsistencyErrorCrudeF2_le_robustGrassmannErrorF2
    {r : ℕ} {ξ : ℝ}
    (hξ0 : 0 ≤ ξ) :
    fullHighConsistencyErrorCrudeF2 r ξ ≤ robustGrassmannErrorF2 r ξ := by
  let n : ℕ := r - 2
  have hn_le_r : n ≤ r := by
    unfold n
    exact Nat.sub_le r 2
  have hcoeff : crudeLiftCoeffF2 n ≤ 10 * (3 : ℝ) ^ n :=
    crudeLiftCoeffF2_le_ten_mul_pow n
  have hE0 : 0 ≤ (3 : ℝ) ^ n * ξ := by
    positivity
  have hfirst :
      crudeLiftCoeffF2 n * ((3 : ℝ) ^ n * ξ) ≤
        (10 * (3 : ℝ) ^ n) * ((3 : ℝ) ^ n * ξ) :=
    mul_le_mul_of_nonneg_right hcoeff hE0
  have hpow : (3 : ℝ) ^ n * (3 : ℝ) ^ n ≤ (9 : ℝ) ^ r :=
    pow_three_mul_self_le_pow_nine n r hn_le_r
  have hpow_scaled :
      ((3 : ℝ) ^ n * (3 : ℝ) ^ n) * ξ ≤ (9 : ℝ) ^ r * ξ :=
    mul_le_mul_of_nonneg_right hpow hξ0
  have hright_nonneg : 0 ≤ (9 : ℝ) ^ r * ξ := by
    positivity
  unfold fullHighConsistencyErrorCrudeF2 robustGrassmannErrorF2
  change crudeLiftCoeffF2 n * ((3 : ℝ) ^ n * ξ) ≤ 100 * (9 : ℝ) ^ r * ξ
  calc
    crudeLiftCoeffF2 n * ((3 : ℝ) ^ n * ξ)
        ≤ (10 * (3 : ℝ) ^ n) * ((3 : ℝ) ^ n * ξ) := hfirst
    _ = 10 * (((3 : ℝ) ^ n * (3 : ℝ) ^ n) * ξ) := by
      ring
    _ ≤ 10 * ((9 : ℝ) ^ r * ξ) := by
      nlinarith
    _ ≤ 100 * (9 : ℝ) ^ r * ξ := by
      nlinarith

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
