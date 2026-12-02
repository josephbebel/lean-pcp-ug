import UniqueGames.ConstantRegime.GrassmannAgreement.DescentChainF2

/-!
# Binary robust Grassmann error chains with a parameterized planar base constant

This file is the arithmetic hookup for the base-parameterized robust budget.
The existing binary robust route used the planar constant `8`.  The current concrete planar
decoder supplies `14`, so we keep the planar base constant as a parameter and absorb the same
descent/lift recurrence into a public linear budget.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace GrassmannAgreement
open UniqueGames.GrassmannAgreement

/-- Crude lift recurrence with a parameterized planar base coefficient. -/
def crudeLiftCoeffF2WithBase (B : ℝ) : ℕ → ℝ
  | 0 => B
  | t + 1 => 3 * (1 + crudeLiftCoeffF2WithBase B t)

lemma crudeLiftCoeffF2WithBase_nonneg {B : ℝ} (hB0 : 0 ≤ B) (t : ℕ) :
    0 ≤ crudeLiftCoeffF2WithBase B t := by
  induction t with
  | zero =>
      simpa [crudeLiftCoeffF2WithBase] using hB0
  | succ t ht =>
      simp [crudeLiftCoeffF2WithBase]
      nlinarith

lemma base_le_crudeLiftCoeffF2WithBase {B : ℝ} (hB_ge_two : 2 ≤ B) (t : ℕ) :
    B ≤ crudeLiftCoeffF2WithBase B t := by
  induction t with
  | zero =>
      rfl
  | succ t ht =>
      simp [crudeLiftCoeffF2WithBase]
      nlinarith

/-- Closed-form upper bound for the base-parameterized crude lift recurrence. -/
lemma crudeLiftCoeffF2WithBase_le_closed (B : ℝ) (t : ℕ) :
    crudeLiftCoeffF2WithBase B t ≤
      (B + 3 / 2) * (3 : ℝ) ^ t - 3 / 2 := by
  induction t with
  | zero =>
      norm_num [crudeLiftCoeffF2WithBase]
  | succ t ht =>
      calc
        crudeLiftCoeffF2WithBase B (t + 1)
            = 3 * (1 + crudeLiftCoeffF2WithBase B t) := by
          simp [crudeLiftCoeffF2WithBase]
        _ ≤ 3 * (1 + ((B + 3 / 2) * (3 : ℝ) ^ t - 3 / 2)) := by
          nlinarith
        _ = (B + 3 / 2) * (3 : ℝ) ^ (t + 1) - 3 / 2 := by
          ring

lemma crudeLiftCoeffF2WithBase_le_base_add_two_mul_pow (B : ℝ) (t : ℕ) :
    crudeLiftCoeffF2WithBase B t ≤ (B + 2) * (3 : ℝ) ^ t := by
  have hclosed := crudeLiftCoeffF2WithBase_le_closed B t
  have hpow : 0 ≤ (3 : ℝ) ^ t := by positivity
  nlinarith

/-- Crude full-chain miss budget with a parameterized planar base coefficient. -/
def fullHighConsistencyErrorCrudeF2WithBase (B : ℝ) (r : ℕ) (ξ : ℝ) : ℝ :=
  crudeLiftCoeffF2WithBase B (r - 2) * ((3 : ℝ) ^ (r - 2) * ξ)

lemma fullHighConsistencyErrorCrudeF2WithBase_nonneg
    {B : ℝ} (hB0 : 0 ≤ B) {r : ℕ} {ξ : ℝ} (hξ0 : 0 ≤ ξ) :
    0 ≤ fullHighConsistencyErrorCrudeF2WithBase B r ξ := by
  unfold fullHighConsistencyErrorCrudeF2WithBase
  have hcoeff := crudeLiftCoeffF2WithBase_nonneg hB0 (r - 2)
  positivity

/--
The planar `Bε₂` loss is absorbed by the base-parameterized crude full-chain budget once
`ε₂ ≤ 3^(r - 2) ξ`.
-/
lemma planeErrorWithBase_le_fullHighConsistencyErrorCrudeF2WithBase
    {B : ℝ} (hB_ge_two : 2 ≤ B) {r : ℕ} {ξ ε₂ : ℝ}
    (hξ0 : 0 ≤ ξ)
    (hε₂ : ε₂ ≤ (3 : ℝ) ^ (r - 2) * ξ) :
    B * ε₂ ≤ fullHighConsistencyErrorCrudeF2WithBase B r ξ := by
  let E : ℝ := (3 : ℝ) ^ (r - 2) * ξ
  have hE0 : 0 ≤ E := by
    unfold E
    positivity
  have hB0 : 0 ≤ B := by nlinarith
  have hcoeff : B ≤ crudeLiftCoeffF2WithBase B (r - 2) :=
    base_le_crudeLiftCoeffF2WithBase hB_ge_two (r - 2)
  unfold fullHighConsistencyErrorCrudeF2WithBase
  change B * ε₂ ≤ crudeLiftCoeffF2WithBase B (r - 2) * E
  have hleft : B * ε₂ ≤ B * E := by
    exact mul_le_mul_of_nonneg_left hε₂ hB0
  have hright : B * E ≤ crudeLiftCoeffF2WithBase B (r - 2) * E :=
    mul_le_mul_of_nonneg_right hcoeff hE0
  exact le_trans hleft hright

/--
One crude lift step with a parameterized recurrence coefficient.
-/
theorem highConsistencyLiftError_le_crudeLiftCoeffF2WithBase_succ
    {B : ℝ} {j t : ℕ} {E ε μ : ℝ}
    (hj : 2 ≤ j)
    (hε : ε ≤ E)
    (hμ : μ ≤ crudeLiftCoeffF2WithBase B t * E)
    (hadd_nonneg : 0 ≤ ε + μ) :
    highConsistencyLiftError (grassmannDiagonalMass 2 j) ε μ ≤
      crudeLiftCoeffF2WithBase B (t + 1) * E := by
  have hstep :
      highConsistencyLiftError (grassmannDiagonalMass 2 j) ε μ ≤ 3 * (ε + μ) :=
    highConsistencyLiftError_F2_le_three_mul_add hj hadd_nonneg
  have hsum : ε + μ ≤ E + crudeLiftCoeffF2WithBase B t * E := by
    nlinarith
  calc
    highConsistencyLiftError (grassmannDiagonalMass 2 j) ε μ ≤ 3 * (ε + μ) := hstep
    _ ≤ 3 * (E + crudeLiftCoeffF2WithBase B t * E) := by
      nlinarith
    _ = crudeLiftCoeffF2WithBase B (t + 1) * E := by
      simp [crudeLiftCoeffF2WithBase]
      ring

/-- Full lift-chain induction for the base-parameterized crude recurrence. -/
theorem liftErrorChain_le_crudeLiftCoeffF2WithBase
    {B : ℝ} {steps : ℕ} {E : ℝ}
    (μ ε : ℕ → ℝ) (j : ℕ → ℕ)
    (hbase : μ 0 ≤ B * E)
    (hj : ∀ t, t < steps → 2 ≤ j t)
    (hε : ∀ t, t < steps → ε t ≤ E)
    (hadd : ∀ t, t < steps → 0 ≤ ε t + μ t)
    (hstep :
      ∀ t, t < steps →
        μ (t + 1) ≤
          highConsistencyLiftError (grassmannDiagonalMass 2 (j t)) (ε t) (μ t)) :
    ∀ t, t ≤ steps → μ t ≤ crudeLiftCoeffF2WithBase B t * E := by
  intro t ht
  induction t with
  | zero =>
      simpa [crudeLiftCoeffF2WithBase] using hbase
  | succ t ih =>
      have ht_lt : t < steps := Nat.lt_of_succ_le ht
      have ih_t : μ t ≤ crudeLiftCoeffF2WithBase B t * E := ih (Nat.le_of_lt ht_lt)
      have hlift :
          highConsistencyLiftError (grassmannDiagonalMass 2 (j t)) (ε t) (μ t) ≤
            crudeLiftCoeffF2WithBase B (t + 1) * E :=
        highConsistencyLiftError_le_crudeLiftCoeffF2WithBase_succ
          (B := B) (hj t ht_lt) (hε t ht_lt) ih_t (hadd t ht_lt)
      exact le_trans (hstep t ht_lt) hlift

lemma crudeLiftCoeffF2WithBase_le_succ {B : ℝ} (hB_ge_two : 2 ≤ B) (t : ℕ) :
    crudeLiftCoeffF2WithBase B t ≤ crudeLiftCoeffF2WithBase B (t + 1) := by
  simp [crudeLiftCoeffF2WithBase]
  have ht_lower := base_le_crudeLiftCoeffF2WithBase hB_ge_two t
  nlinarith

lemma crudeLiftCoeffF2WithBase_mono {B : ℝ} (hB_ge_two : 2 ≤ B)
    {m n : ℕ} (hmn : m ≤ n) :
    crudeLiftCoeffF2WithBase B m ≤ crudeLiftCoeffF2WithBase B n := by
  induction hmn with
  | refl =>
      exact le_rfl
  | step hmn ih =>
      exact le_trans ih (crudeLiftCoeffF2WithBase_le_succ hB_ge_two _)

/--
Endpoint form of the base-parameterized crude lift-chain induction with
`E = 3^(r - 2) * ξ`.
-/
theorem liftErrorChain_endpoint_le_fullHighConsistencyErrorCrudeF2WithBase
    {B : ℝ} (hB_ge_two : 2 ≤ B)
    {r steps : ℕ} {ξ : ℝ}
    (μ ε : ℕ → ℝ) (j : ℕ → ℕ)
    (hξ0 : 0 ≤ ξ)
    (hbase : μ 0 ≤ B * ((3 : ℝ) ^ (r - 2) * ξ))
    (hj : ∀ t, t < steps → 2 ≤ j t)
    (hε : ∀ t, t < steps → ε t ≤ (3 : ℝ) ^ (r - 2) * ξ)
    (hadd : ∀ t, t < steps → 0 ≤ ε t + μ t)
    (hstep :
      ∀ t, t < steps →
        μ (t + 1) ≤
          highConsistencyLiftError (grassmannDiagonalMass 2 (j t)) (ε t) (μ t))
    (hsteps : steps ≤ r - 2) :
    μ steps ≤ fullHighConsistencyErrorCrudeF2WithBase B r ξ := by
  have hchain :=
    liftErrorChain_le_crudeLiftCoeffF2WithBase
      (B := B) (steps := steps) (E := (3 : ℝ) ^ (r - 2) * ξ)
      μ ε j hbase hj hε hadd hstep steps (le_rfl)
  unfold fullHighConsistencyErrorCrudeF2WithBase
  have hcoeff :
      crudeLiftCoeffF2WithBase B steps ≤ crudeLiftCoeffF2WithBase B (r - 2) :=
    crudeLiftCoeffF2WithBase_mono hB_ge_two hsteps
  have hE0 : 0 ≤ (3 : ℝ) ^ (r - 2) * ξ := by
    positivity
  have hmul :
      crudeLiftCoeffF2WithBase B steps * ((3 : ℝ) ^ (r - 2) * ξ) ≤
        crudeLiftCoeffF2WithBase B (r - 2) * ((3 : ℝ) ^ (r - 2) * ξ) :=
    mul_le_mul_of_nonneg_right hcoeff hE0
  exact le_trans hchain hmul

/-- Explicit linear coefficient for the base-parameterized public robust budget. -/
def robustGrassmannConstantF2WithBase (B : ℝ) (r : ℕ) : ℝ :=
  (B + 100) * (9 : ℝ) ^ r

/-- Base-parameterized public robust Grassmann error budget. -/
def robustGrassmannErrorF2WithBase (B : ℝ) (r : ℕ) (ξ : ℝ) : ℝ :=
  robustGrassmannConstantF2WithBase B r * ξ

theorem robustGrassmannErrorF2WithBase_eq_const_mul (B : ℝ) (r : ℕ) (ξ : ℝ) :
    robustGrassmannErrorF2WithBase B r ξ =
      robustGrassmannConstantF2WithBase B r * ξ := by
  rfl

theorem robustGrassmannErrorF2WithBase_le_const_mul
    {B : ℝ} (hB0 : 0 ≤ B) {r : ℕ} {ξ : ℝ} (hξ0 : 0 ≤ ξ) :
    robustGrassmannErrorF2WithBase B r ξ ≤
      robustGrassmannConstantF2WithBase B r * ξ := by
  have hconst : 0 ≤ robustGrassmannConstantF2WithBase B r := by
    unfold robustGrassmannConstantF2WithBase
    positivity
  have _hbudget : 0 ≤ robustGrassmannConstantF2WithBase B r * ξ :=
    mul_nonneg hconst hξ0
  rw [robustGrassmannErrorF2WithBase_eq_const_mul]

lemma robustGrassmannConstantF2WithBase_nonneg {B : ℝ} (hB0 : 0 ≤ B) (r : ℕ) :
    0 ≤ robustGrassmannConstantF2WithBase B r := by
  unfold robustGrassmannConstantF2WithBase
  positivity

lemma robustGrassmannErrorF2WithBase_nonneg
    {B : ℝ} (hB0 : 0 ≤ B) {r : ℕ} {ξ : ℝ} (hξ0 : 0 ≤ ξ) :
    0 ≤ robustGrassmannErrorF2WithBase B r ξ := by
  unfold robustGrassmannErrorF2WithBase
  exact mul_nonneg (robustGrassmannConstantF2WithBase_nonneg hB0 r) hξ0

/--
The base-parameterized crude full-chain error is absorbed by the public budget
`(B + 100) 9^r ξ`.
-/
theorem fullHighConsistencyErrorCrudeF2WithBase_le_robustGrassmannErrorF2WithBase
    {B : ℝ} (hB0 : 0 ≤ B) {r : ℕ} {ξ : ℝ}
    (hξ0 : 0 ≤ ξ) :
    fullHighConsistencyErrorCrudeF2WithBase B r ξ ≤
      robustGrassmannErrorF2WithBase B r ξ := by
  let n : ℕ := r - 2
  have hn_le_r : n ≤ r := by
    unfold n
    exact Nat.sub_le r 2
  have hcoeff : crudeLiftCoeffF2WithBase B n ≤ (B + 2) * (3 : ℝ) ^ n :=
    crudeLiftCoeffF2WithBase_le_base_add_two_mul_pow B n
  have hE0 : 0 ≤ (3 : ℝ) ^ n * ξ := by
    positivity
  have hfirst :
      crudeLiftCoeffF2WithBase B n * ((3 : ℝ) ^ n * ξ) ≤
        ((B + 2) * (3 : ℝ) ^ n) * ((3 : ℝ) ^ n * ξ) :=
    mul_le_mul_of_nonneg_right hcoeff hE0
  have hpow : (3 : ℝ) ^ n * (3 : ℝ) ^ n ≤ (9 : ℝ) ^ r :=
    pow_three_mul_self_le_pow_nine n r hn_le_r
  have hpow_scaled :
      ((3 : ℝ) ^ n * (3 : ℝ) ^ n) * ξ ≤ (9 : ℝ) ^ r * ξ :=
    mul_le_mul_of_nonneg_right hpow hξ0
  have hcoef : B + 2 ≤ B + 100 := by norm_num
  have htarget_nonneg : 0 ≤ (9 : ℝ) ^ r * ξ := by
    positivity
  unfold fullHighConsistencyErrorCrudeF2WithBase robustGrassmannErrorF2WithBase
    robustGrassmannConstantF2WithBase
  change
    crudeLiftCoeffF2WithBase B n * ((3 : ℝ) ^ n * ξ) ≤
      ((B + 100) * (9 : ℝ) ^ r) * ξ
  calc
    crudeLiftCoeffF2WithBase B n * ((3 : ℝ) ^ n * ξ)
        ≤ ((B + 2) * (3 : ℝ) ^ n) * ((3 : ℝ) ^ n * ξ) := hfirst
    _ = (B + 2) * (((3 : ℝ) ^ n * (3 : ℝ) ^ n) * ξ) := by
      ring
    _ ≤ (B + 2) * ((9 : ℝ) ^ r * ξ) := by
      nlinarith
    _ ≤ (B + 100) * ((9 : ℝ) ^ r * ξ) := by
      exact mul_le_mul_of_nonneg_right hcoef htarget_nonneg
    _ = ((B + 100) * (9 : ℝ) ^ r) * ξ := by
      ring

/--
Public-budget endpoint for a whole lift chain with parameterized planar base constant.
-/
theorem liftErrorChain_endpoint_le_robustGrassmannErrorF2WithBase
    {B : ℝ} (hB_ge_two : 2 ≤ B)
    {r steps : ℕ} {ξ : ℝ}
    (μ ε : ℕ → ℝ) (j : ℕ → ℕ)
    (hξ0 : 0 ≤ ξ)
    (hbase : μ 0 ≤ B * ((3 : ℝ) ^ (r - 2) * ξ))
    (hj : ∀ t, t < steps → 2 ≤ j t)
    (hε : ∀ t, t < steps → ε t ≤ (3 : ℝ) ^ (r - 2) * ξ)
    (hadd : ∀ t, t < steps → 0 ≤ ε t + μ t)
    (hstep :
      ∀ t, t < steps →
        μ (t + 1) ≤
          highConsistencyLiftError (grassmannDiagonalMass 2 (j t)) (ε t) (μ t))
    (hsteps : steps ≤ r - 2) :
    μ steps ≤ robustGrassmannErrorF2WithBase B r ξ := by
  have hB0 : 0 ≤ B := by nlinarith
  exact le_trans
    (liftErrorChain_endpoint_le_fullHighConsistencyErrorCrudeF2WithBase
      hB_ge_two μ ε j hξ0 hbase hj hε hadd hstep hsteps)
    (fullHighConsistencyErrorCrudeF2WithBase_le_robustGrassmannErrorF2WithBase
      hB0 hξ0)

/--
Composition of descent-chain and base-parameterized lift-chain arithmetic endpoints.
-/
theorem descent_and_lift_error_chains_endpoint_le_robustGrassmannErrorF2WithBase
    {B : ℝ} (hB_ge_two : 2 ≤ B)
    {r descentSteps liftSteps : ℕ} {ξ ε₂ : ℝ}
    (descentError : ℕ → ℝ) (descentDim : ℕ → ℕ)
    (miss liftError : ℕ → ℝ) (liftDim : ℕ → ℕ)
    (hξ0 : 0 ≤ ξ)
    (hdescent_base : descentError 0 ≤ ξ)
    (hdescent_nonneg : ∀ t, t ≤ descentSteps → 0 ≤ descentError t)
    (hdescent_dim : ∀ t, t < descentSteps → 2 ≤ descentDim t)
    (hdescent_step :
      ∀ t, t < descentSteps →
        descentError (t + 1) ≤
          highConsistencyDescentError
            (grassmannDiagonalMass 2 (descentDim t)) (descentError t))
    (hε₂ : ε₂ ≤ descentError descentSteps)
    (hmiss_base : miss 0 ≤ B * ε₂)
    (hlift_dim : ∀ t, t < liftSteps → 2 ≤ liftDim t)
    (hlift_error :
      ∀ t, t < liftSteps → liftError t ≤ (3 : ℝ) ^ (r - 2) * ξ)
    (hlift_add_nonneg : ∀ t, t < liftSteps → 0 ≤ liftError t + miss t)
    (hlift_step :
      ∀ t, t < liftSteps →
        miss (t + 1) ≤
          highConsistencyLiftError
            (grassmannDiagonalMass 2 (liftDim t)) (liftError t) (miss t))
    (hdescentSteps : descentSteps ≤ r - 2)
    (hliftSteps : liftSteps ≤ r - 2) :
    miss liftSteps ≤ robustGrassmannErrorF2WithBase B r ξ := by
  have hB0 : 0 ≤ B := by nlinarith
  have hε₂_bound :
      ε₂ ≤ (3 : ℝ) ^ (r - 2) * ξ :=
    le_trans hε₂
      (descentErrorChain_endpoint_le_planeError
        descentError descentDim hξ0 hdescent_base hdescent_nonneg hdescent_dim
        hdescent_step hdescentSteps)
  have hbase :
      miss 0 ≤ B * ((3 : ℝ) ^ (r - 2) * ξ) := by
    exact le_trans hmiss_base (mul_le_mul_of_nonneg_left hε₂_bound hB0)
  exact liftErrorChain_endpoint_le_robustGrassmannErrorF2WithBase
    hB_ge_two miss liftError liftDim hξ0 hbase hlift_dim hlift_error
    hlift_add_nonneg hlift_step hliftSteps

/--
The old public budget is absorbed by any nonnegative base-parameterized budget.
-/
theorem robustGrassmannErrorF2_le_robustGrassmannErrorF2WithBase
    {B : ℝ} (hB0 : 0 ≤ B) {r : ℕ} {ξ : ℝ} (hξ0 : 0 ≤ ξ) :
    robustGrassmannErrorF2 r ξ ≤ robustGrassmannErrorF2WithBase B r ξ := by
  unfold robustGrassmannErrorF2 robustGrassmannErrorF2WithBase
    robustGrassmannConstantF2WithBase
  have hpowξ : 0 ≤ (9 : ℝ) ^ r * ξ := by positivity
  have hcoef : (100 : ℝ) ≤ B + 100 := by nlinarith
  calc
    100 * (9 : ℝ) ^ r * ξ = 100 * ((9 : ℝ) ^ r * ξ) := by ring
    _ ≤ (B + 100) * ((9 : ℝ) ^ r * ξ) := by
      exact mul_le_mul_of_nonneg_right hcoef hpowξ
    _ = ((B + 100) * (9 : ℝ) ^ r) * ξ := by ring

end GrassmannAgreement

end

end UniqueGames.ConstantRegime
