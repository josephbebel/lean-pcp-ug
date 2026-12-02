import Invariance.FKMW.Helpers.LinearArith
import Invariance.FKMW.Helpers.ExponentArith

/-!
# Powers of `n` and `τ` under the regime hypotheses

The invariance theorem on the slice (Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the
slice*, Theorem 5.8) assumes `τ ≤ Ip^{-d} δ^K` and `n ≥ Ip^d / δ^K`, with `Ip ≥ 1`. This file
derives `1/n ≤ δ^K / Ip^d`, `n^{-a} ≤ (δ^K / Ip^d)^a` and `τ^a ≤ Ip^{-da} δ^{Ka}` for `a ≥ 0`.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section
section

lemma paperRegime_nat_inv_le
    {n d : ℕ} {δ K Ip : ℝ}
    (hδ_pos : 0 < δ)
    (hIp_ge_one : (1 : ℝ) ≤ Ip)
    (hn_paper : Ip ^ (d : ℝ) / δ ^ K ≤ (n : ℝ)) :
    (n : ℝ)⁻¹ ≤ δ ^ K / (Ip ^ (d : ℝ)) := by
  have hIp_pos : 0 < Ip := lt_of_lt_of_le (by norm_num) hIp_ge_one
  have hbound_pos : 0 < Ip ^ (d : ℝ) / δ ^ K := by
    exact div_pos (Real.rpow_pos_of_pos hIp_pos _) (Real.rpow_pos_of_pos hδ_pos _)
  have h0 : (1 : ℝ) / (n : ℝ) ≤ (1 : ℝ) / (Ip ^ (d : ℝ) / δ ^ K) :=
    one_div_le_one_div_of_le hbound_pos hn_paper
  simpa [one_div, inv_div, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h0

lemma paperRegime_div_rpow_eq
    {d : ℕ} {δ K Ip a : ℝ}
    (hδ_pos : 0 < δ)
    (hIp_ge_one : (1 : ℝ) ≤ Ip) :
    ((δ ^ K) / (Ip ^ (d : ℝ))) ^ a =
      δ ^ (K * a) * Ip ^ (-((d : ℝ) * a)) := by
  have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
  have hIp_nonneg : 0 ≤ Ip := le_trans (by norm_num : (0 : ℝ) ≤ 1) hIp_ge_one
  have hδK_nonneg : 0 ≤ δ ^ K := Real.rpow_nonneg hδ_nonneg _
  have hIpPow_nonneg : 0 ≤ Ip ^ (d : ℝ) := Real.rpow_nonneg hIp_nonneg _
  calc
    ((δ ^ K) / (Ip ^ (d : ℝ))) ^ a
        = (δ ^ K) ^ a * ((Ip ^ (d : ℝ))⁻¹) ^ a := by
            rw [div_eq_mul_inv]
            simpa [mul_assoc, mul_left_comm, mul_comm] using
              (Real.mul_rpow (x := δ ^ K) (y := (Ip ^ (d : ℝ))⁻¹) (z := a)
                hδK_nonneg (inv_nonneg.2 hIpPow_nonneg))
    _ = δ ^ (K * a) * ((Ip ^ (d : ℝ))⁻¹) ^ a := by
          congr 1
          simpa [mul_assoc] using
            (Real.rpow_mul (hx := hδ_nonneg) (x := δ) (y := K) (z := a)).symm
    _ = δ ^ (K * a) * Ip ^ (-((d : ℝ) * a)) := by
          congr 1
          calc
            ((Ip ^ (d : ℝ))⁻¹) ^ a = (Ip ^ (d : ℝ)) ^ (-a) := by
              simp [Real.rpow_neg_eq_inv_rpow]
            _ = Ip ^ ((d : ℝ) * (-a)) := by
                  simpa using
                    (Real.rpow_mul (hx := hIp_nonneg) (x := Ip) (y := (d : ℝ)) (z := -a)).symm
            _ = Ip ^ (-((d : ℝ) * a)) := by congr 1; ring

lemma paperRegime_nat_rpow_neg_le
    {n d : ℕ} {δ K Ip a : ℝ}
    (ha_nonneg : 0 ≤ a)
    (hδ_pos : 0 < δ)
    (hIp_ge_one : (1 : ℝ) ≤ Ip)
    (hn_paper : Ip ^ (d : ℝ) / δ ^ K ≤ (n : ℝ)) :
    (n : ℝ) ^ (-a) ≤ δ ^ (K * a) * Ip ^ (-((d : ℝ) * a)) := by
  have hn_nonneg : 0 ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
  have hInv : (n : ℝ)⁻¹ ≤ δ ^ K / (Ip ^ (d : ℝ)) :=
    paperRegime_nat_inv_le (d := d) (δ := δ) (K := K) (Ip := Ip) hδ_pos hIp_ge_one hn_paper
  have hInv_nonneg : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.2 hn_nonneg
  have hpow := Real.rpow_le_rpow hInv_nonneg hInv ha_nonneg
  have hL : (n : ℝ) ^ (-a) = (n : ℝ)⁻¹ ^ a := by
    simpa using (Real.rpow_neg_eq_inv_rpow (n : ℝ) a)
  have hR : (δ ^ K / (Ip ^ (d : ℝ))) ^ a = δ ^ (K * a) * Ip ^ (-((d : ℝ) * a)) :=
    paperRegime_div_rpow_eq (d := d) (δ := δ) (K := K) (Ip := Ip) (a := a) hδ_pos hIp_ge_one
  have hpow' : (n : ℝ) ^ (-a) ≤ (δ ^ K / (Ip ^ (d : ℝ))) ^ a := by
    simpa [hL] using hpow
  exact le_trans hpow' (le_of_eq hR)

lemma paperRegime_tau_rhs_nonneg
    {d : ℕ} {δ K Ip : ℝ}
    (hδ_nonneg : 0 ≤ δ)
    (hIp_nonneg : 0 ≤ Ip) :
    0 ≤ Ip ^ (-(d : ℝ)) * δ ^ K := by
  exact mul_nonneg (Real.rpow_nonneg hIp_nonneg _) (Real.rpow_nonneg hδ_nonneg _)

lemma paperRegimeTauRpowLe
    {d : ℕ} {τ δ K Ip a : ℝ}
    (ha_nonneg : 0 ≤ a)
    (hδ_pos : 0 < δ)
    (hIp_ge_one : (1 : ℝ) ≤ Ip)
    (hτ_nonneg : 0 ≤ τ)
    (hτ_paper : τ ≤ Ip ^ (-(d : ℝ)) * δ ^ K) :
    τ ^ a ≤ Ip ^ (-(d : ℝ) * a) * δ ^ (K * a) := by
  have hIp_nonneg : 0 ≤ Ip := le_trans (by norm_num : (0 : ℝ) ≤ 1) hIp_ge_one
  have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
  have hτ_rpow :
      τ ^ a ≤ (Ip ^ (-(d : ℝ)) * δ ^ K) ^ a :=
    Real.rpow_le_rpow hτ_nonneg hτ_paper ha_nonneg
  have hsplit :
      (Ip ^ (-(d : ℝ)) * δ ^ K) ^ a =
        Ip ^ (-(d : ℝ) * a) * δ ^ (K * a) := by
    have h1 : 0 ≤ Ip ^ (-(d : ℝ)) := Real.rpow_nonneg hIp_nonneg _
    have h2 : 0 ≤ δ ^ K := Real.rpow_nonneg hδ_nonneg _
    calc
      (Ip ^ (-(d : ℝ)) * δ ^ K) ^ a
          = (Ip ^ (-(d : ℝ))) ^ a * (δ ^ K) ^ a := by
              simpa [mul_assoc, mul_left_comm, mul_comm] using
                (Real.mul_rpow (x := Ip ^ (-(d : ℝ))) (y := δ ^ K) (z := a) h1 h2)
      _ = Ip ^ ((-(d : ℝ)) * a) * δ ^ (K * a) := by
            congr 1
            · simpa [mul_assoc] using
                (Real.rpow_mul (hx := hIp_nonneg) (x := Ip) (y := (-(d : ℝ))) (z := a)).symm
            · simpa [mul_assoc] using
                (Real.rpow_mul (hx := hδ_nonneg) (x := δ) (y := K) (z := a)).symm
  exact le_trans hτ_rpow (le_of_eq hsplit)

lemma paperRegimeDivRpowEq
    {d : ℕ} {δ K Ip a : ℝ}
    (hδ_pos : 0 < δ)
    (hIp_ge_one : (1 : ℝ) ≤ Ip) :
    ((δ ^ K) / (Ip ^ (d : ℝ))) ^ a =
      δ ^ (K * a) * Ip ^ (-((d : ℝ) * a)) :=
  paperRegime_div_rpow_eq (d := d) (δ := δ) (K := K) (Ip := Ip) (a := a) hδ_pos hIp_ge_one

/-- Under `n ≥ Ip^d / δ^K` with `δ > 0` and `Ip ≥ 1`: `n^{-a} ≤ δ^{Ka} Ip^{-da}` for `a ≥ 0`. -/
lemma paperRegimeNRpowNegLe
    {n d : ℕ} {δ K Ip a : ℝ}
    (ha_nonneg : 0 ≤ a)
    (hδ_pos : 0 < δ)
    (hIp_ge_one : (1 : ℝ) ≤ Ip)
    (hn_paper : Ip ^ (d : ℝ) / δ ^ K ≤ (n : ℝ)) :
    (n : ℝ) ^ (-a) ≤ δ ^ (K * a) * Ip ^ (-((d : ℝ) * a)) :=
  paperRegime_nat_rpow_neg_le (n := n) (d := d) (δ := δ) (K := K) (Ip := Ip) (a := a)
    ha_nonneg hδ_pos hIp_ge_one hn_paper

end
end

end

end Invariance.FKMW
