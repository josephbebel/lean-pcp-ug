import Invariance.FKMW.Regime.DeltaPowers

/-!
# Powers of `n` and `δ` at `K = 120`

Under the assumption `Ip^d / δ^120 ≤ n` of the invariance theorem, this file bounds `n^{-a}` by
`δ^{120 a} · Ip^{-a d}` for the exponents `a ∈ {2/15, 1/6, 3/20}` that occur in the error terms,
and proves `δ^a ≤ δ` for `0 < δ ≤ 1` and `a ≥ 1`.
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section
section

lemma paperRegimeNRpowNegLe_two_fifteenths_K120
    {n d : ℕ} {δ Ip : ℝ}
    (hδ_pos : 0 < δ)
    (hIp_ge_one : (1 : ℝ) ≤ Ip)
    (hn_paper : Ip ^ (d : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ)) :
    (n : ℝ) ^ (-(2 : ℝ) / 15) ≤ δ ^ (16 : ℝ) * Ip ^ (-((d : ℝ) * ((2 : ℝ) / 15))) := by
  have hbase :
      (n : ℝ) ^ (-((2 : ℝ) / 15)) ≤
        δ ^ ((120 : ℝ) * ((2 : ℝ) / 15)) * Ip ^ (-((d : ℝ) * ((2 : ℝ) / 15))) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (paperRegimeNRpowNegLe (n := n) (d := d) (δ := δ) (K := (120 : ℝ)) (Ip := Ip)
        (a := (2 : ℝ) / 15) (by positivity : 0 ≤ (2 : ℝ) / 15) hδ_pos hIp_ge_one hn_paper)
  have hδ16 : δ ^ ((120 : ℝ) * ((2 : ℝ) / 15)) = δ ^ (16 : ℝ) := by
    congr 1
    norm_num
  rw [hδ16] at hbase
  convert hbase using 1
  all_goals ring_nf

lemma paperRegimeNRpowNegLe_one_sixth_K120
    {n d : ℕ} {δ Ip : ℝ}
    (hδ_pos : 0 < δ)
    (hIp_ge_one : (1 : ℝ) ≤ Ip)
    (hn_paper : Ip ^ (d : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ)) :
    (n : ℝ) ^ (-(1 : ℝ) / 6) ≤ δ ^ (20 : ℝ) * Ip ^ (-(d : ℝ) / 6) := by
  have hbase :
      (n : ℝ) ^ (-((1 : ℝ) / 6)) ≤
        δ ^ ((120 : ℝ) * ((1 : ℝ) / 6)) * Ip ^ (-((d : ℝ) * ((1 : ℝ) / 6))) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (paperRegimeNRpowNegLe (n := n) (d := d) (δ := δ) (K := (120 : ℝ)) (Ip := Ip)
        (a := (1 : ℝ) / 6) (by positivity : 0 ≤ (1 : ℝ) / 6) hδ_pos hIp_ge_one hn_paper)
  have hδ20 : δ ^ ((120 : ℝ) * ((1 : ℝ) / 6)) = δ ^ (20 : ℝ) := by
    congr 1
    norm_num
  rw [hδ20] at hbase
  convert hbase using 1
  all_goals ring_nf

lemma paperRegimeNRpowNegLe_three_twentieths_K120
    {n d : ℕ} {δ Ip : ℝ}
    (hδ_pos : 0 < δ)
    (hIp_ge_one : (1 : ℝ) ≤ Ip)
    (hn_paper : Ip ^ (d : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ)) :
    (n : ℝ) ^ (-(3 : ℝ) / 20) ≤ δ ^ (18 : ℝ) * Ip ^ (-((d : ℝ) * ((3 : ℝ) / 20))) := by
  have hbase :
      (n : ℝ) ^ (-((3 : ℝ) / 20)) ≤
        δ ^ ((120 : ℝ) * ((3 : ℝ) / 20)) * Ip ^ (-((d : ℝ) * ((3 : ℝ) / 20))) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (paperRegimeNRpowNegLe (n := n) (d := d) (δ := δ) (K := (120 : ℝ)) (Ip := Ip)
        (a := (3 : ℝ) / 20) (by positivity : 0 ≤ (3 : ℝ) / 20) hδ_pos hIp_ge_one hn_paper)
  have hδ18 : δ ^ ((120 : ℝ) * ((3 : ℝ) / 20)) = δ ^ (18 : ℝ) := by
    congr 1
    norm_num
  rw [hδ18] at hbase
  convert hbase using 1
  all_goals ring_nf

lemma delta_rpow_ge_one_le_self
    {δ a : ℝ} (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1) (ha_ge_one : 1 ≤ a) :
    δ ^ a ≤ δ := by
  simpa [Real.rpow_one] using
    (Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le_one ha_ge_one)

lemma delta_rpow_sixteen_le_self
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1) :
    δ ^ (16 : ℝ) ≤ δ := by
  exact delta_rpow_ge_one_le_self hδ_pos hδ_le_one (by norm_num)

lemma delta_rpow_eighteen_le_self
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1) :
    δ ^ (18 : ℝ) ≤ δ := by
  exact delta_rpow_ge_one_le_self hδ_pos hδ_le_one (by norm_num)

lemma delta_rpow_twenty_le_self
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1) :
    δ ^ (20 : ℝ) ≤ δ := by
  exact delta_rpow_ge_one_le_self hδ_pos hδ_le_one (by norm_num)

end
end

end

end Invariance.FKMW
