import Invariance.FKMW.Sigma.SideConditions
import Mathlib.Algebra.Order.GroupWithZero.Basic
open Finset

/-!
# A concrete constant `I_p` for the invariance theorem

The invariance theorem of Filmus–Kindler–Mossel–Wimmer (Theorem 5.8) holds "for some constants
`I_p, K`", and its proof uses several largeness conditions on `n` relative to `I_p^d`. This file
fixes a concrete (far from optimal) choice `IpPaper p` and shows that `n ≥ IpPaper(p)^d` implies
the two conditions used in the proof: `n ≥ d² / (p(1-p))` (`hn_large_of_n_ge_IpPaper_pow`) and
`cutoffMassConst p · d^(7/5) ≤ n^(23/60)` (`hnd_of_n_ge_IpPaper_pow`).
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

open CubeGaussian

/-! ### The constant `I_p` -/

/-- The constant `I_p = max(1, 4/(p(1-p)), A⁶⁰, B³)`, where `A = 2 K(p)^(1/5)` with
`K = CubeGaussian.replaceOnK` and `B = 4 max(1, cutoffMassConst p)`. -/
noncomputable def IpPaper (p : ℝ) : ℝ :=
  let A : ℝ := (2 : ℝ) * (CubeGaussian.replaceOnK p) ^ ((1 : ℝ) / 5)
  let B : ℝ := (4 : ℝ) * max 1 (cutoffMassConst p)
  max (1 : ℝ) (max (4 / (p * (1 - p))) (max (A ^ (60 : ℕ)) (B ^ (3 : ℕ))))

lemma one_le_IpPaper (p : ℝ) : (1 : ℝ) ≤ IpPaper p := by
  dsimp [IpPaper]
  exact le_max_left _ _

lemma IpPaper_nonneg (p : ℝ) : 0 ≤ IpPaper p := by
  have : (0 : ℝ) ≤ (1 : ℝ) := by norm_num
  exact le_trans this (one_le_IpPaper p)

lemma le_IpPaper_of_le_div (p : ℝ) : 4 / (p * (1 - p)) ≤ IpPaper p := by
  dsimp [IpPaper]
  exact le_trans (le_max_left _ _) (le_max_right _ _)

lemma le_IpPaper_of_le_A (p : ℝ) :
    let A : ℝ := (2 : ℝ) * (CubeGaussian.replaceOnK p) ^ ((1 : ℝ) / 5)
    A ^ (60 : ℕ) ≤ IpPaper p := by
  intro A
  dsimp [IpPaper, A]
  -- `A^60 ≤ max A^60 B^3 ≤ max (4/(...)) (max A^60 B^3) ≤ IpPaper`.
  exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)

lemma le_IpPaper_of_le_B (p : ℝ) :
    let B : ℝ := (4 : ℝ) * max 1 (cutoffMassConst p)
    B ^ (3 : ℕ) ≤ IpPaper p := by
  intro B
  dsimp [IpPaper, B]
  -- `B^3 ≤ max A^60 B^3 ≤ max (4/(...)) (max A^60 B^3) ≤ IpPaper`.
  exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)

lemma hIpPaper_big (p : ℝ) :
    (2 : ℝ) * (CubeGaussian.replaceOnK p) ^ ((1 : ℝ) / 5) ≤ (IpPaper p) ^ ((1 : ℝ) / 60) := by
  set A : ℝ := (2 : ℝ) * (CubeGaussian.replaceOnK p) ^ ((1 : ℝ) / 5)
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    refine mul_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)) ?_
    have hρ_nonneg : 0 ≤ CubeGaussian.replaceOnK p :=
      le_trans (by norm_num : (0 : ℝ) ≤ (1 : ℝ)) (one_le_replaceOnK (p0 := p))
    simpa using Real.rpow_nonneg hρ_nonneg ((1 : ℝ) / 5)
  -- `A^60 ≤ IpPaper` and monotonicity of `rpow`.
  have hA60_le : A ^ (60 : ℕ) ≤ IpPaper p := by simpa [A] using (le_IpPaper_of_le_A p)
  -- Work with `a = (60)⁻¹`, the simp-normal form of `1/60`.
  set a : ℝ := (60 : ℝ)⁻¹
  have ha_nonneg : 0 ≤ a := by
    have : (0 : ℝ) < (60 : ℝ) := by norm_num
    simp [a]
  have hmono :
      (A ^ (60 : ℕ)) ^ a ≤ (IpPaper p) ^ a :=
    Real.rpow_le_rpow (by positivity : 0 ≤ (A ^ (60 : ℕ))) hA60_le ha_nonneg
  have hsimp : (A ^ (60 : ℕ)) ^ a = A := by
    calc
      (A ^ (60 : ℕ)) ^ a = (A ^ (60 : ℝ)) ^ a := by
        simp
      _ = A ^ ((60 : ℝ) * a) := by
        simp [Real.rpow_mul hA_nonneg]
      _ = A ^ (1 : ℝ) := by
        have hmul : (60 : ℝ) * a = (1 : ℝ) := by
          have h60 : (60 : ℝ) ≠ 0 := by norm_num
          simp [a, h60]
        simp [hmul]
      _ = A := by simp
  have : A ≤ (IpPaper p) ^ a := by
    simpa [hsimp] using hmono
  simpa [A, a, one_div] using this

/-! ### Elementary growth facts -/

lemma nat_sq_le_four_pow (d : ℕ) : d ^ 2 ≤ 4 ^ d := by
  have hd_le : d ≤ 2 ^ d := (Nat.le_of_lt (Nat.lt_pow_self (n := d) (a := 2) (by decide)))
  have hsq : d ^ 2 ≤ (2 ^ d) ^ 2 := by
    simpa [pow_two] using (Nat.mul_le_mul hd_le hd_le)
  have hpow : (2 ^ d) ^ 2 = 4 ^ d := by
    calc
      (2 ^ d) ^ 2 = 2 ^ (d * 2) := by simp [pow_mul]
      _ = 2 ^ (2 * d) := by simp [Nat.mul_comm]
      _ = (2 ^ 2) ^ d := by simp [pow_mul]
      _ = 4 ^ d := by simp
  simpa [hpow] using hsq

lemma d_rpow_seven_fifths_le_four_pow {d : ℕ} (hd_pos : 0 < d) :
    (d : ℝ) ^ ((7 : ℝ) / 5) ≤ (4 : ℝ) ^ d := by
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.2 hd_pos)
  have h75_le_two : ((7 : ℝ) / 5) ≤ (2 : ℝ) := by norm_num
  have hpow_le : (d : ℝ) ^ ((7 : ℝ) / 5) ≤ (d : ℝ) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hd_ge_one h75_le_two
  have hsq_le : (d : ℝ) ^ (2 : ℝ) ≤ (4 : ℝ) ^ d := by
    have hn : (d ^ 2 : ℕ) ≤ 4 ^ d := nat_sq_le_four_pow d
    have hn' : ((d ^ 2 : ℕ) : ℝ) ≤ (4 : ℝ) ^ d := by exact_mod_cast hn
    simpa [pow_two, Nat.cast_pow] using hn'
  exact le_trans hpow_le hsq_le

lemma four_mul_max_one_cutoffMassConst_le_IpPaper_rpow (p : ℝ) :
    (4 : ℝ) * max 1 (cutoffMassConst p) ≤ (IpPaper p) ^ ((23 : ℝ) / 60) := by
  set B : ℝ := (4 : ℝ) * max 1 (cutoffMassConst p)
  have hB_ge_one : (1 : ℝ) ≤ B := by
    have hmax : (1 : ℝ) ≤ max 1 (cutoffMassConst p) := le_max_left _ _
    have htmp : (4 : ℝ) * 1 ≤ B := by
      calc
        (4 : ℝ) * 1 ≤ (4 : ℝ) * max 1 (cutoffMassConst p) :=
          mul_le_mul_of_nonneg_left hmax (by positivity : (0 : ℝ) ≤ (4 : ℝ))
        _ = B := by simp [B]
    have hfour_le_B : (4 : ℝ) ≤ B := by
      simpa using htmp
    exact le_trans (by norm_num) hfour_le_B
  have hB_nonneg : 0 ≤ B := le_trans (by norm_num : (0 : ℝ) ≤ 1) hB_ge_one
  have hB3_le : B ^ (3 : ℕ) ≤ IpPaper p := by
    simpa [B] using (le_IpPaper_of_le_B p)
  have hexp_nonneg : 0 ≤ ((23 : ℝ) / 60) := by norm_num
  have hmono :
      (B ^ (3 : ℕ)) ^ ((23 : ℝ) / 60) ≤ (IpPaper p) ^ ((23 : ℝ) / 60) :=
    Real.rpow_le_rpow (by positivity : 0 ≤ (B ^ (3 : ℕ))) hB3_le hexp_nonneg
  have hB_le_Bexp : B ≤ (B ^ (3 : ℕ)) ^ ((23 : ℝ) / 60) := by
    -- `B ≤ B^(23/20)` and `(B^3)^(23/60) = B^(23/20)`.
    have h1_le : (1 : ℝ) ≤ (23 : ℝ) / 20 := by norm_num
    have hB_le_pow : B ^ (1 : ℝ) ≤ B ^ ((23 : ℝ) / 20) :=
      Real.rpow_le_rpow_of_exponent_le hB_ge_one h1_le
    have hsimp :
        (B ^ (3 : ℕ)) ^ ((23 : ℝ) / 60) = B ^ ((23 : ℝ) / 20) := by
      -- `(B^3)^(23/60) = B^(3*(23/60)) = B^(23/20)`
      have hcast : (B ^ (3 : ℕ)) = (B ^ (3 : ℝ)) := by
        simp
      have hmul : (3 : ℝ) * ((23 : ℝ) / 60) = (23 : ℝ) / 20 := by
        ring
      calc
        (B ^ (3 : ℕ)) ^ ((23 : ℝ) / 60)
            = (B ^ (3 : ℝ)) ^ ((23 : ℝ) / 60) := by
                simp
        _ = B ^ ((3 : ℝ) * ((23 : ℝ) / 60)) := by
              simpa using
                (Real.rpow_mul (hx := hB_nonneg) (x := B) (y := (3 : ℝ)) (z := (23 : ℝ) / 60)).symm
        _ = B ^ ((23 : ℝ) / 20) := by simp [hmul]
    have hB_le_pow' : B ≤ B ^ ((23 : ℝ) / 20) := by
      simpa using (by
        simpa [Real.rpow_one] using hB_le_pow)
    simpa [hsimp.symm] using hB_le_pow'
  exact le_trans hB_le_Bexp hmono

/-! ### The condition `n ≥ d²/(p(1-p))` from `n ≥ IpPaper(p)^d` -/

/-- For `0 < p < 1` and `0 < d`, `n ≥ IpPaper(p)^d` implies `n ≥ d² / (p(1-p))`. -/
lemma hn_large_of_n_ge_IpPaper_pow
    {n d : ℕ} {p : ℝ}
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hd_pos : 0 < d)
    (hn_ge : (IpPaper p) ^ d ≤ (n : ℝ)) :
    (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)) := by
  have hp1_pos : 0 < (1 - p : ℝ) := sub_pos.2 hp_lt_one
  have hp_mul_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
  have hp_mul_nonneg : 0 ≤ p * (1 - p) := le_of_lt hp_mul_pos
  -- `p(1-p) ≤ 1/4 ≤ 1`.
  have hp_mul_le_quarter : p * (1 - p) ≤ (1 / 4 : ℝ) := by
    have hrepr : p * (1 - p) = (1 / 4 : ℝ) - (p - (1 / 2 : ℝ)) ^ 2 := by ring
    calc
      p * (1 - p) = (1 / 4 : ℝ) - (p - (1 / 2 : ℝ)) ^ 2 := hrepr
      _ ≤ (1 / 4 : ℝ) := sub_le_self _ (sq_nonneg (p - (1 / 2 : ℝ)))
  have hp_mul_le_one : p * (1 - p) ≤ (1 : ℝ) := by
    exact le_trans hp_mul_le_quarter (by norm_num)
  have hd_ne : d ≠ 0 := Nat.ne_of_gt hd_pos
  have hp_mul_pow_le : (p * (1 - p)) ^ d ≤ p * (1 - p) :=
    pow_le_of_le_one hp_mul_nonneg hp_mul_le_one hd_ne
  have hinv_le :
      (1 : ℝ) / (p * (1 - p)) ≤ (1 : ℝ) / ((p * (1 - p)) ^ d) := by
    have hpow_pos : 0 < (p * (1 - p)) ^ d := pow_pos hp_mul_pos d
    -- Since `(p(1-p))^d ≤ p(1-p)` and both are positive, we can invert.
    simpa [one_div] using (one_div_le_one_div_of_le hpow_pos hp_mul_pow_le)

  have hdiv_le_Ip : 4 / (p * (1 - p)) ≤ IpPaper p := le_IpPaper_of_le_div p
  have hdiv_pow_le : (4 / (p * (1 - p)) : ℝ) ^ d ≤ (IpPaper p) ^ d := by
    have hdiv_nonneg : 0 ≤ (4 / (p * (1 - p)) : ℝ) := by positivity
    exact pow_le_pow_left₀ hdiv_nonneg hdiv_le_Ip d

  have hdsq_le_four : (d ^ 2 : ℝ) ≤ (4 : ℝ) ^ d := by
    have hn : d ^ 2 ≤ 4 ^ d := nat_sq_le_four_pow d
    exact_mod_cast hn

  have hfirst :
      (d ^ 2 : ℝ) / (p * (1 - p)) ≤ (4 : ℝ) ^ d / (p * (1 - p)) := by
    have hinv_nonneg : 0 ≤ (1 / (p * (1 - p)) : ℝ) := by
      simpa [one_div] using (inv_nonneg.2 hp_mul_nonneg)
    simpa [div_eq_mul_inv, mul_assoc] using mul_le_mul_of_nonneg_right hdsq_le_four hinv_nonneg
  have hsecond :
      (4 : ℝ) ^ d / (p * (1 - p)) ≤ (4 : ℝ) ^ d / ((p * (1 - p)) ^ d) := by
    have h4d_nonneg : 0 ≤ (4 : ℝ) ^ d := by positivity
    -- Multiply the inequality `1/(p(1-p)) ≤ 1/(p(1-p))^d` by the nonnegative factor `4^d`.
    have :
        (4 : ℝ) ^ d * (1 / (p * (1 - p))) ≤ (4 : ℝ) ^ d * (1 / ((p * (1 - p)) ^ d)) :=
      mul_le_mul_of_nonneg_left hinv_le h4d_nonneg
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
  have hthird :
      (4 : ℝ) ^ d / ((p * (1 - p)) ^ d) = (4 / (p * (1 - p)) : ℝ) ^ d := by
    simp [div_pow]
  have hbound :
      (d ^ 2 : ℝ) / (p * (1 - p)) ≤ (IpPaper p) ^ d := by
    calc
      (d ^ 2 : ℝ) / (p * (1 - p)) ≤ (4 : ℝ) ^ d / (p * (1 - p)) := hfirst
      _ ≤ (4 : ℝ) ^ d / ((p * (1 - p)) ^ d) := hsecond
      _ = (4 / (p * (1 - p)) : ℝ) ^ d := hthird
      _ ≤ (IpPaper p) ^ d := hdiv_pow_le
  exact le_trans hbound hn_ge

/-! ### A helper: commuting Nat powers and `Real.rpow` for nonnegative bases -/

lemma pow_rpow_eq_rpow_pow {x : ℝ} (hx : 0 ≤ x) (d : ℕ) (a : ℝ) :
    ((x ^ d) ^ a) = (x ^ a) ^ d := by
  calc
    (x ^ d) ^ a = (x ^ (d : ℝ)) ^ a := by
      simp
    _ = x ^ ((d : ℝ) * a) := by
      simp [Real.rpow_mul hx]
    _ = x ^ (a * (d : ℝ)) := by ring_nf
    _ = (x ^ a) ^ (d : ℝ) := by
      simp [Real.rpow_mul hx]
    _ = (x ^ a) ^ d := by
      simp [Real.rpow_natCast]

/-! ### The condition `cutoffMassConst p · d^(7/5) ≤ n^(23/60)` from `n ≥ IpPaper(p)^d` -/

/-- For `0 < d`, `n ≥ IpPaper(p)^d` implies `cutoffMassConst p · d^(7/5) ≤ n^(23/60)`. -/
lemma hnd_of_n_ge_IpPaper_pow
    {n d : ℕ} {p : ℝ}
    (hd_pos : 0 < d)
    (hn_ge : (IpPaper p) ^ d ≤ (n : ℝ)) :
    cutoffMassConst p * (d : ℝ) ^ ((7 : ℝ) / 5) ≤ (n : ℝ) ^ ((23 : ℝ) / 60) := by
  have hIp_nonneg : 0 ≤ IpPaper p := IpPaper_nonneg p
  have hexp_nonneg : 0 ≤ ((23 : ℝ) / 60) := by norm_num
  have hmono :
      ((IpPaper p) ^ d) ^ ((23 : ℝ) / 60) ≤ (n : ℝ) ^ ((23 : ℝ) / 60) :=
    Real.rpow_le_rpow (by positivity) hn_ge hexp_nonneg

  -- Use `IpPaper` to dominate the cutoff-mass constant after taking `rpow (23/60)` and a Nat power.
  have hB :
      (4 : ℝ) * max 1 (cutoffMassConst p) ≤ (IpPaper p) ^ ((23 : ℝ) / 60) :=
    four_mul_max_one_cutoffMassConst_le_IpPaper_rpow (p := p)
  have hB_nonneg : 0 ≤ (4 : ℝ) * max 1 (cutoffMassConst p) := by positivity
  have hBpow :
      ((4 : ℝ) * max 1 (cutoffMassConst p)) ^ d ≤ ((IpPaper p) ^ ((23 : ℝ) / 60)) ^ d :=
    pow_le_pow_left₀ hB_nonneg hB d

  have hcut_le : cutoffMassConst p ≤ (max 1 (cutoffMassConst p)) ^ d := by
    have hmax_ge : cutoffMassConst p ≤ max 1 (cutoffMassConst p) := le_max_right _ _
    have hmax_ge_one : (1 : ℝ) ≤ max 1 (cutoffMassConst p) := le_max_left _ _
    have hd_ne : d ≠ 0 := Nat.ne_of_gt hd_pos
    have hmax_le_pow : max 1 (cutoffMassConst p) ≤ (max 1 (cutoffMassConst p)) ^ d :=
      le_self_pow₀ hmax_ge_one hd_ne
    exact le_trans hmax_ge hmax_le_pow

  have hd_rpow : (d : ℝ) ^ ((7 : ℝ) / 5) ≤ (4 : ℝ) ^ d :=
    d_rpow_seven_fifths_le_four_pow (d := d) hd_pos

  have hmain :
      cutoffMassConst p * (d : ℝ) ^ ((7 : ℝ) / 5) ≤ ((IpPaper p) ^ d) ^ ((23 : ℝ) / 60) := by
    -- With `C = cutoffMassConst p` and `M = max 1 C`:
    -- `C d^(7/5) ≤ C 4^d ≤ M^d 4^d = (4M)^d ≤ (IpPaper^(23/60))^d = (IpPaper^d)^(23/60)`.
    have hC_nonneg : 0 ≤ cutoffMassConst p := cutoffMassConst_nonneg p
    have hstep1 :
        cutoffMassConst p * (d : ℝ) ^ ((7 : ℝ) / 5) ≤ cutoffMassConst p * (4 : ℝ) ^ d :=
      mul_le_mul_of_nonneg_left hd_rpow hC_nonneg
    have h4d_nonneg : 0 ≤ (4 : ℝ) ^ d := by positivity
    have hstep2 :
        cutoffMassConst p * (4 : ℝ) ^ d ≤ (max 1 (cutoffMassConst p)) ^ d * (4 : ℝ) ^ d :=
      mul_le_mul_of_nonneg_right hcut_le h4d_nonneg
    have hmulpow :
        (max 1 (cutoffMassConst p)) ^ d * (4 : ℝ) ^ d =
          ((4 : ℝ) * max 1 (cutoffMassConst p)) ^ d := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (mul_pow (4 : ℝ) (max 1 (cutoffMassConst p)) d).symm
    have hpowrpow :
        ((IpPaper p) ^ ((23 : ℝ) / 60)) ^ d = ((IpPaper p) ^ d) ^ ((23 : ℝ) / 60) := by
      -- `(x^a)^d = (x^d)^a` for `x ≥ 0`.
      simpa using (pow_rpow_eq_rpow_pow (x := IpPaper p) hIp_nonneg d ((23 : ℝ) / 60)).symm
    calc
      cutoffMassConst p * (d : ℝ) ^ ((7 : ℝ) / 5)
          ≤ cutoffMassConst p * (4 : ℝ) ^ d := hstep1
      _ ≤ (max 1 (cutoffMassConst p)) ^ d * (4 : ℝ) ^ d := hstep2
      _ = ((4 : ℝ) * max 1 (cutoffMassConst p)) ^ d := hmulpow
      _ ≤ ((IpPaper p) ^ ((23 : ℝ) / 60)) ^ d := hBpow
      _ = ((IpPaper p) ^ d) ^ ((23 : ℝ) / 60) := by simp [hpowrpow]

  exact le_trans hmain hmono

end

end

end

end Invariance.FKMW
