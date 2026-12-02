import Slice.SymmetricGroup.AnalyticContraction
import Slice.SymmetricGroup.AnalyticGlobal

/-!
# A fourth-moment bound for normalized representations on the symmetric group

This sharpens the constant in Corollary 6.12 of Filmus, Kindler, Lifshitz, and Minzer's
*Hypercontractivity on the symmetric group*. The input is an analytically global layered
representation.
-/

open Finset
open scoped BigOperators
namespace Slice.SymmetricGroup.AnalyticContraction
open UniqueGames.RichGames
open Slice.SymmetricGroup
noncomputable section

/-- For `k ≤ d` and `d ≥ 1`, the constant `(d+1)³ (4k)^(4k) 2^(16k²+1) (128/125) 256^k` from the
fourth-moment bound for a degree-`k` layer is at most `2^(24 d² + 11 d + 2)`. -/
theorem analytic_layer_constant_budget_tight {d k : ℕ} (hd : 1 ≤ d) (hk : k ≤ d) :
    ((d+1:ℕ):ℝ)^3 * ((4*k:ℕ):ℝ)^(4*k) *
      2^(16*k^2+1) * (128/125:ℝ) * 256^k ≤ 2^(24*d^2+11*d+2) := by
  have hcard : d+1 ≤ 2^d := Nat.lt_two_pow_self
  have hbase : 4*k ≤ 2^(2*d) := by
    have hmul := Nat.mul_le_pow (by norm_num : 2 ≠ 1) d
    have hdexp : d+1 ≤ 2*d := by omega
    calc
      4*k ≤ 2*(2*d) := by omega
      _ ≤ 2*2^d := Nat.mul_le_mul_left 2 hmul
      _ = 2^(d+1) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hdexp
  have hpref : ((d+1:ℕ):ℝ)^3 ≤ (2:ℝ)^(3*d) := by
    have h := Nat.pow_le_pow_left hcard 3
    rw [← pow_mul] at h
    have he : d*3 = 3*d := by omega
    rw [he] at h
    exact_mod_cast h
  have hpat : ((4*k:ℕ):ℝ)^(4*k) ≤ (2:ℝ)^(8*d^2) := by
    have hb : ((4*k:ℕ):ℝ) ≤ (2:ℝ)^(2*d) := by exact_mod_cast hbase
    calc
      _ ≤ ((2:ℝ)^(2*d))^(4*k) := pow_le_pow_left₀ (by positivity) hb _
      _ = 2^((2*d)*(4*k)) := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have hg : (2:ℝ)^(16*k^2+1) ≤ 2^(16*d^2+1) :=
    pow_le_pow_right₀ (by norm_num) (by nlinarith [Nat.pow_le_pow_left hk 2])
  have hc : (256:ℝ)^k ≤ 2^(8*d) := by
    calc
      _ = (2:ℝ)^(8*k) := by norm_num [pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ (2:ℝ)^(3*d) * 2^(8*d^2) * 2^(16*d^2+1) * 2 * 2^(8*d) := by
      gcongr
      norm_num
    _ = (2:ℝ)^(24*d^2+11*d+2) := by
      conv_lhs => arg 1; arg 2; rw [show (2:ℝ) = 2^1 by norm_num]
      simp only [← pow_add]
      congr 1
      ring

/-- For `d ≥ 1` and `n ≥ 32 d²`, a function `F` with an `E`-analytically-global layered normalized
representation of degree `d` satisfies `E[F⁴] ≤ 2^(24 d² + 11 d + 2) E²`. -/
theorem layered_permFourthMoment_le_large_tight {n d : ℕ} (hd : 1 ≤ d)
    (hn : 32*d^2 ≤ n) (F : Equiv.Perm (Fin n) → ℝ)
    (a : ∀ k, CoefficientArray k n) (hrep : IsLayeredNormalizedRepresentation d F a)
    {E : ℝ} (hglobal : IsAnalyticallyGlobal d E a) :
    (∑ π : Equiv.Perm (Fin n), F π^4) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ 2^(24*d^2+11*d+2)*E^2 := by
  classical
  have hn2 : 2 ≤ n := by nlinarith
  let M : ℕ → ℝ := fun k => ((Nat.factorial k : ℝ)^2/(n:ℝ)^k) * ∑ S, ∑ T, a k S T^2
  have hM (k : ℕ) : 0 ≤ M k := by dsimp [M]; positivity
  have hmass : (∑ k ∈ range (d+1), M k) ≤ E := sum_layer_full_mass_le hn2 a hglobal
  have hE : 0 ≤ E := (sum_nonneg (fun k hk => hM k)).trans hmass
  have hMk {k : ℕ} (hk : k ≤ d) : M k ≤ E :=
    (single_le_sum (fun j hj => hM j) (mem_range.mpr (by omega))).trans hmass
  let B : ℝ := ((d+1:ℕ):ℝ)^3
  let C : ℝ := 2^(24*d^2+11*d+2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpoint (k : Fin (d+1)) :
      B * ((∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a k) π^4) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) ≤ C*E*M k := by
    rcases k with ⟨k,hk⟩
    have hkd : k ≤ d := by omega
    cases k with
    | zero =>
      have hm0 : (∑ S, ∑ T, a 0 S T^2) = M 0 := by simp [M]
      rw [degree_zero_permFourthMoment_eq,hm0]
      have hbudget := analytic_layer_constant_budget_tight hd (Nat.zero_le d)
      norm_num at hbudget
      have hBC : B ≤ C := by
        dsimp [B,C]
        push_cast
        nlinarith [show (0:ℝ) ≤ ((d:ℝ)+1)^3 by positivity]
      have hm := mul_le_mul_of_nonneg_right (hMk (Nat.zero_le d)) (hM 0)
      change B*(M 0)^2 ≤ C*E*M 0
      calc
        _ ≤ C*(M 0)^2 := mul_le_mul_of_nonneg_right hBC (sq_nonneg _)
        _ ≤ C*E*M 0 := by nlinarith [mul_le_mul_of_nonneg_left hm hC]
    | succ k =>
      have hnK : 32*(k+1)^2 ≤ n := by nlinarith [Nat.pow_le_pow_left hkd 2]
      have hglob : ∀ j (hj : j ≤ k+1) (R V : OrderedTuple j n),
          permAnalyticInfluenceLayer hj (a (k+1)) R V ≤ E :=
        fun j hj R V => permAnalyticInfluenceLayer_le_of_isAnalyticallyGlobal hglobal hj hkd R V
      have hraw := homogeneous_permFourthMoment_le_of_global hnK (a (k+1)) (hrep.1 (k+1)) E hE hglob
      have hbudget := analytic_layer_constant_budget_tight hd hkd
      have hscaled := mul_le_mul_of_nonneg_right hbudget (mul_nonneg hE (hM (k+1)))
      have h := mul_le_mul_of_nonneg_left hraw hB
      change B * _ ≤ C*E*M (k+1)
      apply h.trans
      convert hscaled using 1 <;> dsimp [B,C,M] <;> ring
  have hF (π : Equiv.Perm (Fin n)) :
      F π = ∑ k : Fin (d+1), coefficientRepresentation (a k) π := by
    have h := congrFun hrep.2 π
    simp only [Finset.sum_apply] at h
    rw [Fin.sum_univ_eq_sum_range (fun k => coefficientRepresentation (a k) π)]
    exact h
  have hholder (π : Equiv.Perm (Fin n)) :
      F π^4 ≤ B * ∑ k : Fin (d+1), coefficientRepresentation (a k) π^4 := by
    rw [hF]
    have h := sum_fourth_power_le_card_cube (fun k : Fin (d+1) => coefficientRepresentation (a k) π)
    simp only [Fintype.card_fin] at h
    exact h
  have hmassFin : (∑ k : Fin (d+1), M k) ≤ E := by
    rw [Fin.sum_univ_eq_sum_range]
    exact hmass
  calc
    _ ≤ (∑ π : Equiv.Perm (Fin n), B *
        ∑ k : Fin (d+1), coefficientRepresentation (a k) π^4) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum (fun π hπ => hholder π)) (by positivity)
    _ = ∑ k : Fin (d+1), B *
        ((∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a k) π^4) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
      rw [← mul_sum, sum_comm]
      simp only [sum_div,mul_sum,mul_div_assoc]
    _ ≤ ∑ k : Fin (d+1), C*E*M k := sum_le_sum (fun k hk => hpoint k)
    _ = C*E*(∑ k : Fin (d+1), M k) := by rw [mul_sum]
    _ ≤ C*E*E := mul_le_mul_of_nonneg_left hmassFin (mul_nonneg hC hE)
    _ = _ := by dsimp [C]; ring

end
end Slice.SymmetricGroup.AnalyticContraction
