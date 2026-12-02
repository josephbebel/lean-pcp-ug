import Slice.SymmetricGroup.DegreeTwo.Conditional
import Slice.SymmetricGroup.PermutationFiniteRange

/-!
# Theorem 2.9 of Braverman–Khot–Minzer in degree two

Hypercontractivity on `S_n` for functions of degree at most two: for `n ≥ 4`, an
`ε`-pseudo-random `F` satisfies `E[F⁴] ≤ 2^(40·2²) ε²`
(`hypercontractivity_symmetricGroup_degree_two`). This is the degree-two case of Theorem 2.9 of
Braverman–Khot–Minzer, *On Rich 2-to-1 Games* (ECCC TR19-141). For `n ≤ 128` it follows from
`hypercontractivity_symmetricGroup_finite_dimensional`. For larger `n`, pseudo-randomness gives
analytic globalness with loss `18` (`analyticallyGlobal_degree_two_of_pseudoRandom`), and
`degreeTwo_analytic_fourth_moment_large` bounds the fourth moment of an analytically global
function.
-/

open Finset UniqueGames.RichGames Slice.SymmetricGroup
open scoped BigOperators
namespace Slice.SymmetricGroup.DegreeTwo
open Slice.SymmetricGroup.AnalyticContraction
noncomputable section
/-- For `n ≥ 128`, a function of degree at most two on `S_n` with an `E`-analytically global
layered normalized representation has `E[F⁴] ≤ 2^128 E²`. The proof bounds `F⁴` by
`3³ ∑_k F_k⁴` over the three layers, computes the constant layer directly, and applies the
homogeneous fourth-moment bound `homogeneous_permFourthMoment_le_of_global` to the layers of
degree one and two. -/
theorem degreeTwo_analytic_fourth_moment_large {n : ℕ}
    (hn : 32*2^2 ≤ n) (F : Equiv.Perm (Fin n) → ℝ)
    (a : ∀ k, CoefficientArray k n) (hrep : IsLayeredNormalizedRepresentation 2 F a)
    {E : ℝ} (hglobal : IsAnalyticallyGlobal 2 E a) :
    (∑ π : Equiv.Perm (Fin n), F π^4) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ 2^(128)*E^2 := by
  classical
  have hn2 : 2 ≤ n := by omega
  have hbudgetAll (k : ℕ) (hk : k ≤ 2) :
      ((2+1:ℕ):ℝ)^3 * ((4*k:ℕ):ℝ)^(4*k) *
        2^(16*k^2+1) * (128/125:ℝ) * 256^k ≤ (2:ℝ)^128 := by
    interval_cases k <;> norm_num
  let M : ℕ → ℝ := fun k => ((Nat.factorial k : ℝ)^2/(n:ℝ)^k) * ∑ S, ∑ T, a k S T^2
  have hM (k : ℕ) : 0 ≤ M k := by dsimp [M]; positivity
  have hmass : (∑ k ∈ range (2+1), M k) ≤ E := sum_layer_full_mass_le hn2 a hglobal
  have hE : 0 ≤ E := (sum_nonneg (fun k hk => hM k)).trans hmass
  have hMk {k : ℕ} (hk : k ≤ 2) : M k ≤ E :=
    (single_le_sum (fun j hj => hM j) (mem_range.mpr (by omega))).trans hmass
  let B : ℝ := ((2+1:ℕ):ℝ)^3
  let C : ℝ := 2^(128)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hpoint (k : Fin (2+1)) :
      B * ((∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a k) π^4) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) ≤ C*E*M k := by
    rcases k with ⟨k,hk⟩
    have hkd : k ≤ 2 := by omega
    cases k with
    | zero =>
      have hm0 : (∑ S, ∑ T, a 0 S T^2) = M 0 := by simp [M]
      rw [degree_zero_permFourthMoment_eq,hm0]
      have hBC : B ≤ C := by
        norm_num [B,C]
      have hm := mul_le_mul_of_nonneg_right (hMk (Nat.zero_le 2)) (hM 0)
      change B*(M 0)^2 ≤ C*E*M 0
      calc
        _ ≤ C*(M 0)^2 := mul_le_mul_of_nonneg_right hBC (sq_nonneg _)
        _ ≤ C*(E*M 0) := mul_le_mul_of_nonneg_left (by simpa only [pow_two] using hm) hC
        _ = C*E*M 0 := (mul_assoc _ _ _).symm
    | succ k =>
      have hpow : (k+1)^2 ≤ 2^2 := Nat.pow_le_pow_left hkd 2
      have hnK : 32*(k+1)^2 ≤ n := (Nat.mul_le_mul_left 32 hpow).trans hn
      have hglob : ∀ j (hj : j ≤ k+1) (R V : OrderedTuple j n),
          permAnalyticInfluenceLayer hj (a (k+1)) R V ≤ E :=
        fun j hj R V => permAnalyticInfluenceLayer_le_of_isAnalyticallyGlobal hglobal hj hkd R V
      have hraw := homogeneous_permFourthMoment_le_of_global hnK (a (k+1)) (hrep.1 (k+1)) E hE hglob
      have hbudget := hbudgetAll (k+1) hkd
      have hscaled := mul_le_mul_of_nonneg_right hbudget (mul_nonneg hE (hM (k+1)))
      have h := mul_le_mul_of_nonneg_left hraw hB
      change B * _ ≤ C*E*M (k+1)
      apply h.trans
      convert hscaled using 1 <;> dsimp [B,C,M] <;> ring
  have hF (π : Equiv.Perm (Fin n)) :
      F π = ∑ k : Fin (2+1), coefficientRepresentation (a k) π := by
    have h := congrFun hrep.2 π
    simp only [Finset.sum_apply] at h
    rw [Fin.sum_univ_eq_sum_range (fun k => coefficientRepresentation (a k) π)]
    exact h
  have hholder (π : Equiv.Perm (Fin n)) :
      F π^4 ≤ B * ∑ k : Fin (2+1), coefficientRepresentation (a k) π^4 := by
    rw [hF]
    have h := sum_fourth_power_le_card_cube (fun k : Fin (2+1) => coefficientRepresentation (a k) π)
    simp only [Fintype.card_fin] at h
    exact h
  have hmassFin : (∑ k : Fin (2+1), M k) ≤ E := by
    rw [Fin.sum_univ_eq_sum_range]
    exact hmass
  calc
    _ ≤ (∑ π : Equiv.Perm (Fin n), B *
        ∑ k : Fin (2+1), coefficientRepresentation (a k) π^4) /
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum (fun π hπ => hholder π)) (by positivity)
    _ = ∑ k : Fin (2+1), B *
        ((∑ π : Equiv.Perm (Fin n), coefficientRepresentation (a k) π^4) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) := by
      rw [← mul_sum, sum_comm]
      simp only [sum_div,mul_sum,mul_div_assoc]
    _ ≤ ∑ k : Fin (2+1), C*E*M k := sum_le_sum (fun k hk => hpoint k)
    _ = C*E*(∑ k : Fin (2+1), M k) := by rw [mul_sum]
    _ ≤ C*E*E := mul_le_mul_of_nonneg_left hmassFin (mul_nonneg hC hE)
    _ = _ := by dsimp [C]; ring

/-- Theorem 2.9 of Braverman–Khot–Minzer (ECCC TR19-141) in degree two: for `n ≥ 4`, an
`ε`-pseudo-random `F` of degree at most two on `S_n` has `E[F⁴] ≤ 2^(40·2²) ε²`. -/
theorem hypercontractivity_symmetricGroup_degree_two {n : ℕ} (hn : 4 ≤ n)
    (F : Equiv.Perm (Fin n) → ℝ) (hdeg : F ∈ permDegreeLE n 2)
    {epsilon : ℝ} (hpr : IsPseudoRandomPerm 2 epsilon F) :
    (∑ π : Equiv.Perm (Fin n), F π^4)/
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≤ 2^(40*2^2)*epsilon^2 := by
  by_cases hsmall : n ≤ 128
  · exact hypercontractivity_symmetricGroup_finite_dimensional (by omega)
      (by decide : 0 < 2) (by omega) (by norm_num; omega) F hdeg hpr
  obtain ⟨a,hrep⟩ := exists_isLayeredNormalizedRepresentation 2 F hdeg
  have hglobal := analyticallyGlobal_degree_two_of_pseudoRandom hn F a hrep hpr
  have h := degreeTwo_analytic_fourth_moment_large (by omega) F a hrep hglobal
  have hbudget : (2:ℝ)^128*18^2 ≤ 2^(40*2^2) := by norm_num
  calc
    _ ≤ (2:ℝ)^128*(18*epsilon)^2 := h
    _ = ((2:ℝ)^128*18^2)*epsilon^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbudget (sq_nonneg epsilon)

end
end Slice.SymmetricGroup.DegreeTwo

