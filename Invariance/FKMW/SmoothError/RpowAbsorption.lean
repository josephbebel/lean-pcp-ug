import Invariance.FKMW.Helpers.ExponentArith
import Invariance.FKMW.Regime.Constants

/-!
# Absorbing powers of `2`, `d` and `replaceOnK p` into powers of `Ip`

Elementary exponent inequalities used in the `δ`-regime estimates: if `2 ≤ Ip^(1/60)` then
`2^(c·d) ≤ Ip^((c/60)·d)`; `d^a ≤ 4^d` for `a ≤ 2` and `d^a ≤ 8^d` for `a ≤ 3`; and
polynomial factors `d^a` and powers of `replaceOnK p` are absorbed by negative powers of `Ip`
or of `replaceOnK p`.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section
section

open CubeGaussian

lemma two_pow_mul_le_Ip_rpow_mul_div_sixty_of_two_le
    {Ip : ℝ} {c d : ℕ}
    (hIp_nonneg : 0 ≤ Ip)
    (hIp_rpow_ge_two : (2 : ℝ) ≤ Ip ^ ((1 : ℝ) / 60)) :
    (2 : ℝ) ^ (c * d) ≤ Ip ^ (((c : ℝ) / 60) * (d : ℝ)) := by
  have hpow :=
    pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ (2 : ℝ)) hIp_rpow_ge_two (c * d)
  have hIpNat :
      (Ip ^ ((1 : ℝ) / 60)) ^ (c * d) = Ip ^ (((c : ℝ) / 60) * (d : ℝ)) := by
    have hnat :
        (Ip ^ ((1 : ℝ) / 60)) ^ (c * d) =
          (Ip ^ ((1 : ℝ) / 60)) ^ ((c * d : ℕ) : ℝ) := by
      simpa using (Real.rpow_natCast (Ip ^ ((1 : ℝ) / 60)) (c * d)).symm
    have h :=
      (Real.rpow_mul (hx := hIp_nonneg) (x := Ip) (y := ((1 : ℝ) / 60))
        (z := ((c * d : ℕ) : ℝ))).symm
    have hexp : ((1 : ℝ) / 60) * ((c * d : ℕ) : ℝ) = ((c : ℝ) / 60) * (d : ℝ) := by
      simp [Nat.cast_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    calc
      (Ip ^ ((1 : ℝ) / 60)) ^ (c * d)
          = (Ip ^ ((1 : ℝ) / 60)) ^ ((c * d : ℕ) : ℝ) := hnat
      _ = Ip ^ (((1 : ℝ) / 60) * ((c * d : ℕ) : ℝ)) := by simpa using h
      _ = Ip ^ (((c : ℝ) / 60) * (d : ℝ)) := by rw [hexp]
  have hIpNat' :
      (Ip ^ ((60 : ℝ)⁻¹)) ^ (c * d) = Ip ^ (((c : ℝ) / 60) * (d : ℝ)) := by
    simpa [one_div] using hIpNat
  simpa [hIpNat'] using hpow

lemma four_pow_le_two_pow_mul {c d : ℕ} (hc : 2 ≤ c) :
    (4 : ℝ) ^ d ≤ (2 : ℝ) ^ (c * d) := by
  have hpow : (2 : ℝ) ^ (2 * d) ≤ (2 : ℝ) ^ (c * d) := by
    have hle : 2 * d ≤ c * d := Nat.mul_le_mul_right d hc
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ (2 : ℝ)) hle
  have h4 : (4 : ℝ) ^ d = (2 : ℝ) ^ (2 * d) := by
    calc
      (4 : ℝ) ^ d = ((2 : ℝ) ^ (2 : ℕ)) ^ d := by norm_num
      _ = (2 : ℝ) ^ (2 * d) := by simp [pow_mul]
  simpa [h4] using hpow

lemma eight_pow_le_two_pow_mul {c d : ℕ} (hc : 3 ≤ c) :
    (8 : ℝ) ^ d ≤ (2 : ℝ) ^ (c * d) := by
  have hpow : (2 : ℝ) ^ (3 * d) ≤ (2 : ℝ) ^ (c * d) := by
    have hle : 3 * d ≤ c * d := Nat.mul_le_mul_right d hc
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ (2 : ℝ)) hle
  have h8 : (8 : ℝ) ^ d = (2 : ℝ) ^ (3 * d) := by
    calc
      (8 : ℝ) ^ d = ((2 : ℝ) ^ (3 : ℕ)) ^ d := by norm_num
      _ = (2 : ℝ) ^ (3 * d) := by simp [pow_mul]
  simpa [h8] using hpow

lemma d_rpow_le_four_pow_of_exponent_le_two
    {d : ℕ} {a : ℝ}
    (hd_pos : 0 < d) (ha_le_two : a ≤ 2) :
    (d : ℝ) ^ a ≤ (4 : ℝ) ^ d := by
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.2 hd_pos)
  have hle : (d : ℝ) ^ a ≤ (d : ℝ) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hd_ge_one ha_le_two
  have hsq_le : (d : ℝ) ^ (2 : ℝ) ≤ (4 : ℝ) ^ d := by
    have hn : d ^ 2 ≤ 4 ^ d := nat_sq_le_four_pow d
    have hn' : ((d ^ 2 : ℕ) : ℝ) ≤ (4 : ℝ) ^ d := by exact_mod_cast hn
    simpa [pow_two, Nat.cast_pow] using hn'
  exact le_trans hle hsq_le

lemma d_rpow_le_eight_pow_of_exponent_le_three
    {d : ℕ} {a : ℝ}
    (hd_pos : 0 < d) (ha_le_three : a ≤ 3) :
    (d : ℝ) ^ a ≤ (8 : ℝ) ^ d := by
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.2 hd_pos)
  have hle : (d : ℝ) ^ a ≤ (d : ℝ) ^ (3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hd_ge_one ha_le_three
  have hd_le : d ≤ 2 ^ d :=
    Nat.le_of_lt (Nat.lt_pow_self (n := d) (a := 2) (by decide))
  have hcube_nat : d ^ 3 ≤ 8 ^ d := by
    have hcube : d ^ 3 ≤ (2 ^ d) ^ 3 := by
      simpa [pow_succ, pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        Nat.mul_le_mul (Nat.mul_le_mul hd_le hd_le) hd_le
    have hpow : (2 ^ d) ^ 3 = 8 ^ d := by
      calc
        (2 ^ d) ^ 3 = 2 ^ (d * 3) := by simp [pow_mul]
        _ = 2 ^ (3 * d) := by simp [Nat.mul_comm]
        _ = (2 ^ 3) ^ d := by simp [pow_mul]
        _ = 8 ^ d := by simp
    simpa [hpow] using hcube
  have hcube : (d : ℝ) ^ (3 : ℝ) ≤ (8 : ℝ) ^ d := by
    have hcast : ((d ^ 3 : ℕ) : ℝ) ≤ ((8 ^ d : ℕ) : ℝ) := by exact_mod_cast hcube_nat
    have h3 : (d : ℝ) ^ (3 : ℝ) = (d : ℝ) ^ (3 : ℕ) := by simp
    simpa [h3, Nat.cast_pow] using hcast
  exact le_trans hle hcube

lemma d_rpow_mul_Ip_rpow_neg_mul_div_sixty_le_one
    {Ip a : ℝ} {d c : ℕ}
    (hIp_nonneg : 0 ≤ Ip)
    (hd_pow_le_two : (d : ℝ) ^ a ≤ (2 : ℝ) ^ (c * d))
    (hIp_pow : (2 : ℝ) ^ (c * d) ≤ Ip ^ (((c : ℝ) / 60) * (d : ℝ))) :
    (d : ℝ) ^ a * Ip ^ (-(((c : ℝ) / 60) * (d : ℝ))) ≤ (1 : ℝ) := by
  have h2pos : 0 < (2 : ℝ) ^ (c * d) := by positivity
  have hinv :
      (Ip ^ (((c : ℝ) / 60) * (d : ℝ)))⁻¹ =
        Ip ^ (-(((c : ℝ) / 60) * (d : ℝ))) := by
    simpa using (Real.rpow_neg (x := Ip) (hx := hIp_nonneg) (((c : ℝ) / 60) * (d : ℝ))).symm
  have hIp_inv_le :
      Ip ^ (-(((c : ℝ) / 60) * (d : ℝ))) ≤ (1 : ℝ) / (2 : ℝ) ^ (c * d) := by
    have hinv' : (1 : ℝ) / (2 : ℝ) ^ (c * d) = ((2 : ℝ) ^ (c * d))⁻¹ := by
      simp [one_div]
    have h := one_div_le_one_div_of_le h2pos hIp_pow
    simpa [hinv, hinv', one_div] using h
  have hmul := mul_le_mul hd_pow_le_two hIp_inv_le (by positivity) (by positivity)
  have hdiv :
      (2 : ℝ) ^ (c * d) * ((1 : ℝ) / (2 : ℝ) ^ (c * d)) ≤ (1 : ℝ) := by
    have hle : (2 : ℝ) ^ (c * d) / (2 : ℝ) ^ (c * d) ≤ 1 := by
      exact (div_le_one h2pos).2 le_rfl
    have hrew :
        (2 : ℝ) ^ (c * d) * ((1 : ℝ) / (2 : ℝ) ^ (c * d)) =
          (2 : ℝ) ^ (c * d) / (2 : ℝ) ^ (c * d) := by
      ring
    rw [hrew]
    exact hle
  exact le_trans (by simpa [mul_assoc, mul_left_comm, mul_comm] using hmul) hdiv

lemma replaceOnK_rpow_mul_inv_pow_le_one
    {p : ℝ} {d m : ℕ} {a b : ℝ}
    (hd_nonneg : 0 ≤ (d : ℝ))
    (hcoeff_nonpos : a - (m : ℝ) * b ≤ 0)
    (hρ_ge_one : (1 : ℝ) ≤ replaceOnK p)
    (hρ_nonneg : 0 ≤ replaceOnK p) :
    (replaceOnK p) ^ ((d : ℝ) * a) *
        (((replaceOnK p) ^ ((d : ℝ) * b))⁻¹) ^ m ≤ (1 : ℝ) := by
  have hρpos : 0 < replaceOnK p := lt_of_lt_of_le (by norm_num) hρ_ge_one
  have hinv :
      ((replaceOnK p) ^ ((d : ℝ) * b))⁻¹ =
        (replaceOnK p) ^ (-((d : ℝ) * b)) := by
    simpa using
      (Real.rpow_neg (x := replaceOnK p) (hx := hρ_nonneg) ((d : ℝ) * b)).symm
  have hpow :
      (((replaceOnK p) ^ ((d : ℝ) * b))⁻¹) ^ m =
        (replaceOnK p) ^ (-((d : ℝ) * ((m : ℝ) * b))) := by
    calc
      (((replaceOnK p) ^ ((d : ℝ) * b))⁻¹) ^ m
          = ((replaceOnK p) ^ (-((d : ℝ) * b))) ^ m := by simp [hinv]
      _ = ((replaceOnK p) ^ (-((d : ℝ) * b))) ^ (m : ℝ) := by simp
      _ = (replaceOnK p) ^ ((-((d : ℝ) * b)) * (m : ℝ)) := by
            simpa using
              (Real.rpow_mul (hx := hρ_nonneg) (x := replaceOnK p)
                (y := (-((d : ℝ) * b))) (z := (m : ℝ))).symm
      _ = (replaceOnK p) ^ (-((d : ℝ) * ((m : ℝ) * b))) := by ring_nf
  have hmul :
      (replaceOnK p) ^ ((d : ℝ) * a) *
          (replaceOnK p) ^ (-((d : ℝ) * ((m : ℝ) * b))) =
        (replaceOnK p) ^ ((d : ℝ) * (a - (m : ℝ) * b)) := by
    have :=
      (Real.rpow_add hρpos ((d : ℝ) * a) (-((d : ℝ) * ((m : ℝ) * b)))).symm
    have hexp :
        (d : ℝ) * a + (-((d : ℝ) * ((m : ℝ) * b))) =
          (d : ℝ) * (a - (m : ℝ) * b) := by
      ring
    simpa [hexp, mul_assoc] using this
  have hexp_nonpos : (d : ℝ) * (a - (m : ℝ) * b) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hd_nonneg hcoeff_nonpos
  calc
    (replaceOnK p) ^ ((d : ℝ) * a) *
        (((replaceOnK p) ^ ((d : ℝ) * b))⁻¹) ^ m
        = (replaceOnK p) ^ ((d : ℝ) * a) *
            (replaceOnK p) ^ (-((d : ℝ) * ((m : ℝ) * b))) := by rw [hpow]
    _ = (replaceOnK p) ^ ((d : ℝ) * (a - (m : ℝ) * b)) := hmul
    _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hρ_ge_one hexp_nonpos

end
end

end

end Invariance.FKMW
