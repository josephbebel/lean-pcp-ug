import PCP.Hastad.GlobalSoundness
import Mathlib.Analysis.Complex.Exponential

/-!
# Noise decay and soundness of Håstad's verifier for folded proofs

The soundness theorems of `PCP.Hastad.NoiseSoundness` and `PCP.Hastad.GlobalSoundness` take as a
hypothesis the scalar estimate `|(1 - 2ρ)^k| ≤ 2 / sqrt(ρ k)` for odd `k`.  This file proves the
estimate for `0 < ρ ≤ 1/2` and `k ≥ 1`, and removes the hypothesis from the global soundness
bound: for folded proofs, `ρ · (acceptance - 1/2)² ≤ G.value`, so a projection game of value at
most `ρ δ²` yields acceptance at most `1/2 + δ`.
-/

namespace PCP.Hastad

noncomputable section

section

open Games

/-- For `0 < ρ ≤ 1/2` and `k ≥ 1`, `|(1 - 2ρ)^k| ≤ (2 / √ρ) · (1 / √k)`.  For `ρ k ≤ 1` the
right side is at least `1`; otherwise `(1 - 2ρ)^k ≤ exp(-2ρk) ≤ 1/(2ρk) ≤ 2/√(ρk)`. -/
theorem scalarNoiseDecay_real
    (ρ : ℝ) (hρpos : 0 < ρ) (hρhalf : ρ ≤ 1 / 2)
    (k : ℕ) (hk : 0 < k) :
    |(1 - 2 * ρ) ^ k| ≤
      (2 / Real.sqrt ρ) * (1 / Real.sqrt (k : ℝ)) := by
  let s : ℝ := ρ * (k : ℝ)
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hspos : 0 < s := by
    dsimp [s]
    positivity
  have hsnonneg : 0 ≤ s := hspos.le
  have hbase_nonneg : 0 ≤ 1 - 2 * ρ := by nlinarith
  have hbase_le_one : 1 - 2 * ρ ≤ 1 := by nlinarith
  have habs : |(1 - 2 * ρ) ^ k| = (1 - 2 * ρ) ^ k := by
    rw [abs_of_nonneg (pow_nonneg hbase_nonneg k)]
  have hpow_le_one : (1 - 2 * ρ) ^ k ≤ 1 :=
    pow_le_one₀ hbase_nonneg hbase_le_one
  have htarget_eq :
      2 / Real.sqrt (ρ * (k : ℝ)) =
        (2 / Real.sqrt ρ) * (1 / Real.sqrt (k : ℝ)) := by
    have hsqrtρ : Real.sqrt ρ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hρpos)
    have hsqrtk : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hkpos)
    rw [Real.sqrt_mul hρpos.le (k : ℝ)]
    field_simp [hsqrtρ, hsqrtk]
  rw [← htarget_eq]
  by_cases hsle : s ≤ 1
  · have hsqrt_le_one : Real.sqrt s ≤ 1 := by
      rw [Real.sqrt_le_iff]
      constructor
      · norm_num
      · nlinarith
    have hone_le_rhs : (1 : ℝ) ≤ 2 / Real.sqrt s := by
      have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hspos
      rw [le_div_iff₀ hsqrt_pos]
      nlinarith
    calc
      |(1 - 2 * ρ) ^ k| = (1 - 2 * ρ) ^ k := habs
      _ ≤ 1 := hpow_le_one
      _ ≤ 2 / Real.sqrt s := hone_le_rhs
      _ = 2 / Real.sqrt (ρ * (k : ℝ)) := by rfl
  · have hsgt : 1 < s := lt_of_not_ge hsle
    have ht_le : 2 * s ≤ (k : ℝ) := by
      dsimp [s]
      nlinarith [hρhalf, hkpos]
    have hpow_exp0 := Real.one_sub_div_pow_le_exp_neg (n := k) (t := 2 * s) ht_le
    have hbase_eq : 1 - (2 * s) / (k : ℝ) = 1 - 2 * ρ := by
      dsimp [s]
      field_simp [ne_of_gt hkpos]
    have hpow_exp : (1 - 2 * ρ) ^ k ≤ Real.exp (-(2 * s)) := by
      simp [hbase_eq] at hpow_exp0 ⊢
      exact hpow_exp0
    have hexp_neg_one_le_one : Real.exp (-1) ≤ 1 := by
      have h := Real.exp_le_exp.mpr (show (-1 : ℝ) ≤ 0 by norm_num)
      rw [Real.exp_zero] at h
      exact h
    have hs2pos : 0 < 2 * s := by positivity
    have hmul_exp := Real.mul_exp_neg_le_exp_neg_one (2 * s)
    have hmul_le_one : (2 * s) * Real.exp (-(2 * s)) ≤ 1 :=
      hmul_exp.trans hexp_neg_one_le_one
    have hexp_le_inv : Real.exp (-(2 * s)) ≤ 1 / (2 * s) := by
      rw [le_div_iff₀ hs2pos]
      simpa [mul_comm, mul_left_comm, mul_assoc] using hmul_le_one
    have hsqrt_one : (1 : ℝ) ≤ Real.sqrt s := by
      rw [Real.one_le_sqrt]
      exact hsgt.le
    have hinv_le_rhs : 1 / (2 * s) ≤ 2 / Real.sqrt s := by
      rw [div_le_iff₀ hs2pos]
      have hsqrt_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hspos
      calc
        (1 : ℝ) ≤ 4 * Real.sqrt s := by nlinarith [hsqrt_one, Real.sqrt_nonneg s]
        _ = (2 / Real.sqrt s) * (2 * s) := by
          field_simp [ne_of_gt hsqrt_pos]
          rw [Real.sq_sqrt hsnonneg]
          ring
    calc
      |(1 - 2 * ρ) ^ k| = (1 - 2 * ρ) ^ k := habs
      _ ≤ Real.exp (-(2 * s)) := hpow_exp
      _ ≤ 1 / (2 * s) := hexp_le_inv
      _ ≤ 2 / Real.sqrt s := hinv_le_rhs
      _ = 2 / Real.sqrt (ρ * (k : ℝ)) := by rfl

/-- `scalarNoiseDecay_real` for `ρ : NNReal`. -/
theorem scalarNoiseDecay
    (ρ : NNReal) (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (k : ℕ) (hk : 0 < k) :
    |(1 - 2 * (ρ : ℝ)) ^ k| ≤
      (2 / Real.sqrt (ρ : ℝ)) * (1 / Real.sqrt (k : ℝ)) :=
  scalarNoiseDecay_real (ρ : ℝ) hρpos hρhalf k hk

/-- `scalarNoiseDecay` with `k = |S|` for a set `S` of odd size (hence nonempty); this is the form
of the noise hypothesis in `PCP.Hastad.GlobalSoundness`. -/
theorem scalarNoiseDecay_finset
    {B : Type*} (ρ : NNReal) (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (S : Finset B) (hS : Odd S.card) :
    |(1 - 2 * (ρ : ℝ)) ^ S.card| ≤
      (2 / Real.sqrt (ρ : ℝ)) * (1 / Real.sqrt (S.card : ℝ)) := by
  have hcard_pos : 0 < S.card := by
    have hcard_ne : S.card ≠ 0 := by
      intro hzero
      rw [hzero] at hS
      norm_num at hS
    exact Nat.pos_of_ne_zero hcard_ne
  exact scalarNoiseDecay ρ hρpos hρhalf S.card hcard_pos

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y]
variable [DecidableEq A] [DecidableEq B]

/-- Soundness of Håstad's verifier for folded proofs: if every left and right long code is folded
and `0 < ρ ≤ 1/2`, then `ρ · (verifierAcceptance - 1/2)² ≤ G.value`. -/
theorem rho_mul_verifierAdvantage_sq_le_value_of_folded
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (P : InnerProof G) (ρ : NNReal) (hρ : ρ ≤ 1)
    (hleft : ∀ u : X, BoolCube.Folded (P.left u))
    (hright : ∀ v : Y, BoolCube.Folded (P.right v))
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2) :
    (ρ : ℝ) * (verifierAcceptance G P ρ hρ - 1 / 2) ^ 2 ≤ G.value := by
  exact
    rho_mul_verifierAdvantage_sq_le_value_of_folded_of_noise
      G P ρ hρ hleft hright hρpos
      (fun S hS => scalarNoiseDecay_finset ρ hρpos hρhalf S hS)

/-- Equivalent soundness form: if the outer projection game has value at most `ρ * δ^2`, every
folded proof is accepted with probability at most `1/2 + δ`. -/
theorem verifierAcceptance_le_half_add_of_value_le_of_folded
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (P : InnerProof G) (ρ : NNReal) (hρ : ρ ≤ 1)
    (hleft : ∀ u : X, BoolCube.Folded (P.left u))
    (hright : ∀ v : Y, BoolCube.Folded (P.right v))
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (δ : ℝ) (hδ : 0 ≤ δ) (hval : G.value ≤ (ρ : ℝ) * δ ^ 2) :
    verifierAcceptance G P ρ hρ ≤ 1 / 2 + δ := by
  let adv : ℝ := verifierAcceptance G P ρ hρ - 1 / 2
  have hmain : (ρ : ℝ) * adv ^ 2 ≤ G.value := by
    simpa [adv] using
      rho_mul_verifierAdvantage_sq_le_value_of_folded
        G P ρ hρ hleft hright hρpos hρhalf
  have hscaled : (ρ : ℝ) * adv ^ 2 ≤ (ρ : ℝ) * δ ^ 2 :=
    hmain.trans hval
  have hsq : adv ^ 2 ≤ δ ^ 2 :=
    (mul_le_mul_iff_right₀ hρpos).mp hscaled
  have habs_sq : |adv| ^ 2 ≤ δ ^ 2 := by
    rw [sq_abs]
    exact hsq
  have habs_le : |adv| ≤ δ :=
    (sq_le_sq₀ (abs_nonneg adv) hδ).mp habs_sq
  have hadv_le : adv ≤ δ := (le_abs_self adv).trans habs_le
  dsimp [adv] at hadv_le
  linarith

end

end

end PCP.Hastad
