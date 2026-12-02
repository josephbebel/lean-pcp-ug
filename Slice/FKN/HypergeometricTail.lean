import Slice.FKN.Hypergeometric
import Slice.Probability

/-!
# The two-hit hypergeometric tail in Filmus's slice FKN theorem

This file proves Lemma 4.10 of Filmus, *Friedgut–Kalai–Naor theorem for slices of the Boolean
cube*, with an explicit constant: for a uniform `k`-subset `T` of `Fin n` with `2 ≤ k ≤ n/2`,
`p = k/n`, `2 ≤ |S| ≤ n/2` and `|S| ≤ 3/(2p)`, `Pr[|T ∩ S| ≥ 2] ≥ (p|S|)²/24128`.
The paper's proof bounds the tail by a pair-minus-triple inclusion–exclusion expression, which is
not a valid lower bound (`ERRATA.md` E220). The proof here bounds the probability of exactly two
hits instead, as the probability of hitting two given marked points times the conditional
probability that the rest of the sample avoids the other marked points, and bounds the latter by
a universal constant.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace Slice.FKN

/-- `Pr[|T ∩ S| ≥ 2]` for a uniformly random `k`-subset `T` of `Fin n`. -/
def hypergeomAtLeastTwoMass {n k : ℕ} (S : Finset (Fin n)) : ℝ :=
  Probability.avg (fun T : Slice n k => if 2 ≤ (T.val ∩ S).card then 1 else 0)

/-- Under the mean bound `kt/n ≤ 3/2`, every adjacent hypergeometric ratio is at most twelve. -/
theorem hypergeomRatio_le_twelve_of_small_mean {n k t s : ℕ}
    (hk : k ≤ n / 2) (ht : t ≤ n / 2) (hmean : 2 * (k * t) ≤ 3 * n)
    (hst : s < t) (hsk : s < k) : hypergeomRatio n k t s ≤ 12 := by
  by_cases hsmall : k ≤ 3 ∨ t ≤ 3
  · exact (hypergeomRatio_le_nine_of_small_parameter hk ht hst hsk hsmall).trans (by norm_num)
  · have hk4 : 4 ≤ k := by omega
    have ht4 : 4 ≤ t := by omega
    have htk : t + k ≤ n := by omega
    have h8t : 8 * t ≤ 3 * n := by
      have hfour := Nat.mul_le_mul_right t hk4
      nlinarith
    have h8k : 8 * k ≤ 4 * n := by omega
    have hdenBase : n ≤ 8 * (n - t - k + 1) := by omega
    have hbase : k * t ≤ 12 * (n - t - k + 1) := by nlinarith
    have hden :
        0 < (((s + 1) * (n - t - (k - s) + 1) : ℕ) : ℝ) := by
      positivity
    unfold hypergeomRatio
    rw [div_le_iff₀ hden]
    norm_cast
    calc
      (t - s) * (k - s) ≤ t * k :=
        Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      _ = k * t := by ring
      _ ≤ 12 * (n - t - k + 1) := hbase
      _ ≤ 12 * ((s + 1) * (n - t - (k - s) + 1)) := by
        gcongr
        calc
          n - t - k + 1 ≤ n - t - (k - s) + 1 := by omega
          _ = 1 * (n - t - (k - s) + 1) := by simp
          _ ≤ (s + 1) * (n - t - (k - s) + 1) :=
            Nat.mul_le_mul_right _ (by omega)

/-- The expected intersection size of a uniform `k`-slice point with `S` is `k|S|/n`. -/
theorem avg_slice_inter_card {n k : ℕ} (S : Finset (Fin n)) (hkPos : 0 < k) (hkn : k ≤ n) :
    Probability.avg (fun T : Slice n k => ((T.val ∩ S).card : ℝ)) =
      (S.card : ℝ) * ((k : ℝ) / (n : ℝ)) := by
  classical
  have hpoint (T : Slice n k) :
      ((T.val ∩ S).card : ℝ) =
        ∑ i : Fin n, if i ∈ S then if i ∈ T.val then 1 else 0 else 0 := by
    rw [show T.val ∩ S = Finset.univ.filter (fun i => i ∈ S ∧ i ∈ T.val) by
      ext i
      simp [and_comm]]
    rw [Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T.val <;> simp [hiS, hiT]
  rw [show (fun T : Slice n k => ((T.val ∩ S).card : ℝ)) =
      fun T => ∑ i : Fin n, if i ∈ S then if i ∈ T.val then 1 else 0 else 0 by
    funext T
    exact hpoint T]
  rw [Probability.avg_sum_comm]
  calc
    (∑ i : Fin n, Probability.avg (fun T : Slice n k =>
        if i ∈ S then if i ∈ T.val then 1 else 0 else 0)) =
        ∑ i ∈ S, Probability.avg (fun T : Slice n k => if i ∈ T.val then 1 else 0) := by
      calc
        _ = ∑ i : Fin n, if i ∈ S then
              Probability.avg (fun T : Slice n k => if i ∈ T.val then 1 else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : i ∈ S <;> simp [hi, Probability.avg]
        _ = _ := by
          rw [Finset.sum_ite]
          simp
    _ = ∑ _i ∈ S, (k : ℝ) / (n : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      exact prob_coord_present hkPos hkn i
    _ = (S.card : ℝ) * ((k : ℝ) / (n : ℝ)) := by simp

/-- If `0 < k ≤ n/2`, `|S| ≤ n/2` and the mean `k|S|/n` is at most `3/2`, then
`Pr[|T ∩ S| = 0] ≥ 1/3016`. -/
theorem one_div_3016_le_hypergeomMass_zero_of_small_mean {n k : ℕ}
    (S : Finset (Fin n)) (hkPos : 0 < k) (hk : k ≤ n / 2) (hS : S.card ≤ n / 2)
    (hmean : 2 * (k * S.card) ≤ 3 * n) :
    (1 / 3016 : ℝ) ≤ hypergeomMass (k := k) S 0 := by
  have hkn : k ≤ n := by omega
  have htk : S.card + k ≤ n := by omega
  let : Nonempty (Slice n k) := Fintype.card_pos_iff.mp (by
    rw [Slice.card]
    exact Nat.choose_pos hkn)
  have hlowPoint (T : Slice n k) :
      (1 : ℝ) ≤ (if (T.val ∩ S).card ≤ 3 then 1 else 0) +
        (1 / 4 : ℝ) * ((T.val ∩ S).card : ℝ) := by
    by_cases hlow : (T.val ∩ S).card ≤ 3
    · rw [ite_eq_left hlow]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (by positivity))
    · rw [ite_eq_right hlow]
      have hcardR : (4 : ℝ) ≤ ((T.val ∩ S).card : ℝ) := by
        exact_mod_cast (show 4 ≤ (T.val ∩ S).card by omega)
      nlinarith
  have hlowAvg := Probability.avg_le_avg hlowPoint
  rw [Probability.avg_const, Probability.avg_add, Probability.avg_mul_left,
    avg_slice_inter_card S hkPos hkn] at hlowAvg
  have hnPos : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hnPos
  have hmeanR :
      (S.card : ℝ) * ((k : ℝ) / (n : ℝ)) ≤ 3 / 2 := by
    rw [show (S.card : ℝ) * ((k : ℝ) / (n : ℝ)) =
      ((k : ℝ) * (S.card : ℝ)) / (n : ℝ) by ring]
    apply (div_le_iff₀ hnR).2
    have hmeanCast : 2 * ((k : ℝ) * (S.card : ℝ)) ≤ 3 * (n : ℝ) := by
      exact_mod_cast hmean
    nlinarith
  have hlowMass :
      (5 / 8 : ℝ) ≤ Probability.avg (fun T : Slice n k =>
        if (T.val ∩ S).card ≤ 3 then 1 else 0) := by
    nlinarith
  have hlowEq :
      Probability.avg (fun T : Slice n k => if (T.val ∩ S).card ≤ 3 then 1 else 0) =
        hypergeomMass (k := k) S 0 + hypergeomMass (k := k) S 1 +
          hypergeomMass (k := k) S 2 + hypergeomMass (k := k) S 3 := by
    unfold hypergeomMass
    rw [← Probability.avg_add, ← Probability.avg_add, ← Probability.avg_add]
    apply congrArg Probability.avg
    funext T
    by_cases hzero : (T.val ∩ S).card = 0 <;>
      by_cases hone : (T.val ∩ S).card = 1 <;>
      by_cases htwo : (T.val ∩ S).card = 2 <;>
      by_cases hthree : (T.val ∩ S).card = 3 <;> simp [hzero, hone, htwo, hthree] ; omega
  rw [hlowEq] at hlowMass
  have hzero := hypergeomMass_nonneg S 0 hkn
  have hone : hypergeomMass (k := k) S 1 ≤ 12 * hypergeomMass (k := k) S 0 := by
    by_cases hsupp : 1 ≤ min k S.card
    · have hmass := hypergeomMass_succ_eq_mul_ratio S 0 hkn (by omega) (by omega)
          (by omega)
      have hratio := hypergeomRatio_le_twelve_of_small_mean (s := 0) hk hS hmean
        (by omega) (by omega)
      rw [show 1 = 0 + 1 by omega, hmass]
      nlinarith [mul_le_mul_of_nonneg_left hratio hzero]
    · by_cases hkOne : 1 ≤ k
      · rw [hypergeomMass_eq_zero_of_card_lt S 1 (by omega)]
        exact mul_nonneg (by norm_num) hzero
      · rw [hypergeomMass_eq_zero_of_k_lt S 1 (by omega)]
        exact mul_nonneg (by norm_num) hzero
  have htwo : hypergeomMass (k := k) S 2 ≤ 144 * hypergeomMass (k := k) S 0 := by
    by_cases hsupp : 2 ≤ min k S.card
    · have hmass := hypergeomMass_succ_eq_mul_ratio S 1 hkn (by omega) (by omega)
          (by omega)
      have hratio := hypergeomRatio_le_twelve_of_small_mean (s := 1) hk hS hmean
        (by omega) (by omega)
      have honeNonneg := hypergeomMass_nonneg S 1 hkn
      rw [show 2 = 1 + 1 by omega, hmass]
      have hstep := mul_le_mul_of_nonneg_left hratio honeNonneg
      nlinarith [mul_le_mul_of_nonneg_right hone (by norm_num : (0 : ℝ) ≤ 12)]
    · by_cases hkTwo : 2 ≤ k
      · rw [hypergeomMass_eq_zero_of_card_lt S 2 (by omega)]
        exact mul_nonneg (by norm_num) hzero
      · rw [hypergeomMass_eq_zero_of_k_lt S 2 (by omega)]
        exact mul_nonneg (by norm_num) hzero
  have hthree : hypergeomMass (k := k) S 3 ≤ 1728 * hypergeomMass (k := k) S 0 := by
    by_cases hsupp : 3 ≤ min k S.card
    · have hmass := hypergeomMass_succ_eq_mul_ratio S 2 hkn (by omega) (by omega)
          (by omega)
      have hratio := hypergeomRatio_le_twelve_of_small_mean (s := 2) hk hS hmean
        (by omega) (by omega)
      have htwoNonneg := hypergeomMass_nonneg S 2 hkn
      rw [show 3 = 2 + 1 by omega, hmass]
      have hstep := mul_le_mul_of_nonneg_left hratio htwoNonneg
      nlinarith [mul_le_mul_of_nonneg_right htwo (by norm_num : (0 : ℝ) ≤ 12)]
    · by_cases hkThree : 3 ≤ k
      · rw [hypergeomMass_eq_zero_of_card_lt S 3 (by omega)]
        exact mul_nonneg (by norm_num) hzero
      · rw [hypergeomMass_eq_zero_of_k_lt S 3 (by omega)]
        exact mul_nonneg (by norm_num) hzero
  nlinarith

/-- The first `t` coordinates of `Fin n`, used to realize numerical hypergeometric parameters. -/
def finInitialSegment (n t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.val < t

theorem card_finInitialSegment {n t : ℕ} (ht : t ≤ n) : (finInitialSegment n t).card = t := by
  unfold finInitialSegment
  rw [Fin.card_filter_val_lt, min_eq_right ht]

/-- If `k ≤ n/2`, `t ≤ n/2` and `kt/n ≤ 3/2`, then `C(n - t, k) / C(n, k) ≥ 1/3016`. -/
theorem one_div_3016_le_choose_avoidance_ratio {n k t : ℕ}
    (hk : k ≤ n / 2) (ht : t ≤ n / 2) (hmean : 2 * (k * t) ≤ 3 * n) :
    (1 / 3016 : ℝ) ≤ (Nat.choose (n - t) k : ℝ) / Nat.choose n k := by
  by_cases hkZero : k = 0
  · subst k
    simp
    norm_num
  · have hkPos : 0 < k := Nat.pos_of_ne_zero hkZero
    let S := finInitialSegment n t
    have hScard : S.card = t := card_finInitialSegment (by omega)
    have hzero := one_div_3016_le_hypergeomMass_zero_of_small_mean S hkPos hk
      (by simpa only [hScard] using ht) (by simpa only [hScard] using hmean)
    rw [hypergeomMass_eq_choose_mul_choose S 0 (by omega)] at hzero
    simpa only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, hScard] using hzero

/-- For `2 ≤ k ≤ n`, `C(n - 2, k - 2) / C(n, k) = k(k - 1) / (n(n - 1))`, the probability that a
uniform `k`-subset contains two given points. -/
theorem choose_sub_two_div_choose_eq {n k : ℕ} (hkTwo : 2 ≤ k) (hkn : k ≤ n) :
    (Nat.choose (n - 2) (k - 2) : ℝ) / Nat.choose n k =
      ((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hnTwo : 2 ≤ n := hkTwo.trans hkn
  have hchooseNat := Nat.choose_mul (n := n) (k := k) (s := 2) hkTwo
  have hchoose :
      (Nat.choose n k : ℝ) * Nat.choose k 2 =
        (Nat.choose n 2 : ℝ) * Nat.choose (n - 2) (k - 2) := by
    exact_mod_cast hchooseNat
  rw [Nat.cast_choose_two, Nat.cast_choose_two] at hchoose
  have hC : (Nat.choose n k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hkn).ne'
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hnOneR : (n : ℝ) - 1 ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  field_simp [hC, hnR, hnOneR]
  nlinarith

/-- For `t ≥ 2`, `choose(t,2)` is at least `t²/4`. -/
theorem card_sq_div_four_le_choose_two {t : ℕ} (ht : 2 ≤ t) :
    ((t : ℝ) ^ 2) / 4 ≤ (Nat.choose t 2 : ℝ) := by
  rw [Nat.cast_choose_two]
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
  nlinarith

/-- For `2 ≤ k ≤ n`, `C(n - 2, k - 2) / C(n, k) ≥ (k/n)²/2`: a uniform `k`-subset contains two
given points with probability at least half the independent value `(k/n)²`. -/
theorem half_density_sq_le_choose_sub_two_ratio {n k : ℕ}
    (hkTwo : 2 ≤ k) (hkn : k ≤ n) :
    ((k : ℝ) / (n : ℝ)) ^ 2 / 2 ≤
      (Nat.choose (n - 2) (k - 2) : ℝ) / Nat.choose n k := by
  rw [choose_sub_two_div_choose_eq hkTwo hkn]
  have hnTwo : 2 ≤ n := hkTwo.trans hkn
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hkTwo
  have hknR : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hnTwoR : (2 : ℝ) ≤ n := by exact_mod_cast hnTwo
  have hnR : 0 < (n : ℝ) := by positivity
  have hnOneR : 0 < (n : ℝ) - 1 := by linarith
  field_simp
  nlinarith

/-- **Filmus Lemma 4.10**, with an explicit constant. If `2 ≤ k ≤ n/2`, `2 ≤ |S| ≤ n/2` and
`|S| ≤ 3/(2p)` with `p = k/n`, then `Pr[|T ∩ S| ≥ 2] ≥ (p|S|)²/24128`. The paper asserts
`Ω((p|S|)²)`; see `ERRATA.md` E220 for the gap in its proof. -/
theorem filmus_hypergeom_atLeastTwo_lower {n k : ℕ} (S : Finset (Fin n))
    (hkTwo : 2 ≤ k) (hk : k ≤ n / 2) (hSTwo : 2 ≤ S.card) (hS : S.card ≤ n / 2)
    (hcard : (S.card : ℝ) ≤ (3 / 2 : ℝ) / ((k : ℝ) / (n : ℝ))) :
    (((k : ℝ) / (n : ℝ) * (S.card : ℝ)) ^ 2) / 24128 ≤
      hypergeomAtLeastTwoMass (k := k) S := by
  have hkn : k ≤ n := by omega
  have hnTwo : 2 ≤ n := hkTwo.trans hkn
  have hnR : 0 < (n : ℝ) := by positivity
  have hkR : 0 < (k : ℝ) := by positivity
  have hp : 0 < (k : ℝ) / (n : ℝ) := div_pos hkR hnR
  have hmul : (S.card : ℝ) * ((k : ℝ) / (n : ℝ)) ≤ 3 / 2 :=
    (le_div_iff₀ hp).mp hcard
  have hmeanR : 2 * ((k : ℝ) * (S.card : ℝ)) ≤ 3 * (n : ℝ) := by
    have hdiv : ((k : ℝ) * (S.card : ℝ)) / (n : ℝ) ≤ 3 / 2 := by
      rw [show ((k : ℝ) * (S.card : ℝ)) / (n : ℝ) =
        (S.card : ℝ) * ((k : ℝ) / (n : ℝ)) by ring]
      exact hmul
    have hprod := (div_le_iff₀ hnR).mp hdiv
    nlinarith
  have hmean : 2 * (k * S.card) ≤ 3 * n := by exact_mod_cast hmeanR
  have hkCond : k - 2 ≤ (n - 2) / 2 := by omega
  have hSCond : S.card - 2 ≤ (n - 2) / 2 := by omega
  have hmeanCond : 2 * ((k - 2) * (S.card - 2)) ≤ 3 * (n - 2) := by
    have hkTwoR : (2 : ℝ) ≤ k := by exact_mod_cast hkTwo
    have hSTwoR : (2 : ℝ) ≤ S.card := by exact_mod_cast hSTwo
    have hnTwoR : (2 : ℝ) ≤ n := by exact_mod_cast hnTwo
    have hcondR :
        2 * (((k - 2 : ℕ) : ℝ) * ((S.card - 2 : ℕ) : ℝ)) ≤
          3 * ((n - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hkTwo, Nat.cast_sub hSTwo, Nat.cast_sub hnTwo]
      norm_num
      nlinarith
    exact_mod_cast hcondR
  have havoid := one_div_3016_le_choose_avoidance_ratio hkCond hSCond hmeanCond
  have hnSub : n - 2 - (S.card - 2) = n - S.card := by omega
  rw [hnSub] at havoid
  have hpair := half_density_sq_le_choose_sub_two_ratio hkTwo hkn
  have hchooseTwo := card_sq_div_four_le_choose_two hSTwo
  have hC : (Nat.choose n k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hkn).ne'
  have hD : (Nat.choose (n - 2) (k - 2) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k - 2 ≤ n - 2)).ne'
  have hmassFactor :
      hypergeomMass (k := k) S 2 =
        (Nat.choose S.card 2 : ℝ) *
          ((Nat.choose (n - 2) (k - 2) : ℝ) / Nat.choose n k) *
          ((Nat.choose (n - S.card) (k - 2) : ℝ) /
            Nat.choose (n - 2) (k - 2)) := by
    rw [hypergeomMass_eq_choose_mul_choose S 2 hkTwo]
    field_simp [hC, hD]
  have hmassTwoTail : hypergeomMass (k := k) S 2 ≤ hypergeomAtLeastTwoMass (k := k) S := by
    unfold hypergeomMass hypergeomAtLeastTwoMass
    apply Probability.avg_le_avg
    intro T
    by_cases htwo : (T.val ∩ S).card = 2
    · simp [htwo]
    · by_cases htail : 2 ≤ (T.val ∩ S).card <;> simp [htwo, htail]
  rw [hmassFactor] at hmassTwoTail
  calc
    (((k : ℝ) / (n : ℝ) * (S.card : ℝ)) ^ 2) / 24128 =
        (((S.card : ℝ) ^ 2) / 4) *
          ((((k : ℝ) / (n : ℝ)) ^ 2) / 2) * (1 / 3016 : ℝ) := by ring
    _ ≤ (Nat.choose S.card 2 : ℝ) *
        ((Nat.choose (n - 2) (k - 2) : ℝ) / Nat.choose n k) *
        ((Nat.choose (n - S.card) (k - 2) : ℝ) /
          Nat.choose (n - 2) (k - 2)) := by
      gcongr
    _ ≤ hypergeomAtLeastTwoMass (k := k) S := hmassTwoTail

end Slice.FKN
