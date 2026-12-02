import Probability.Average.Lemmas
import Slice.Harmonic.CharacterNorm.Hypergeometric

/-!
# Hypergeometric estimates for Filmus's slice FKN theorem

This file formalizes the exact intersection-size distribution and the anti-concentration argument
of Lemma 4.7 in Filmus, *Friedgut–Kalai–Naor theorem for slices of the Boolean cube*. The random
variable is `X(T) = |T ∩ S|` for a uniformly random `k`-subset `T` of `Fin n`. The main result,
`filmus_hypergeom_two_point`, says that if `X` is concentrated on two consecutive values, then
`X = 0` with probability at least `1/820` and `|S| ≤ 3/(2p)` with `p = k/n`.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace Slice.FKN

/-- `Pr[|T ∩ S| = s]` for a uniformly random `k`-subset `T` of `Fin n`. -/
def hypergeomMass {n k : ℕ} (S : Finset (Fin n)) (s : ℕ) : ℝ :=
  Probability.avg (fun T : Slice n k => if (T.val ∩ S).card = s then 1 else 0)

/-- `Pr[|T ∩ S| ∈ {m, m + 1}]` for an integer `m`. The integer index is the form produced by
nearest-integer rounding in Filmus Lemma 4.8. -/
def hypergeomIntPairMass {n k : ℕ} (S : Finset (Fin n)) (m : ℤ) : ℝ :=
  Probability.avg (fun T : Slice n k =>
    if ((T.val ∩ S).card : ℤ) = m ∨ ((T.val ∩ S).card : ℤ) = m + 1 then 1 else 0)

/-- The exact hypergeometric mass formula
`Pr[|T ∩ S| = s] = C(|S|,s) C(n-|S|,k-s) / C(n,k)`. -/
theorem hypergeomMass_eq_choose_mul_choose {n k : ℕ} (S : Finset (Fin n))
    (s : ℕ) (hs : s ≤ k) :
    hypergeomMass (k := k) S s =
      (Nat.choose S.card s : ℝ) * Nat.choose (n - S.card) (k - s) /
        Nat.choose n k := by
  classical
  unfold hypergeomMass Probability.avg
  have hsum :
      (∑ T : Slice n k, if (T.val ∩ S).card = s then (1 : ℝ) else 0) =
        (((Finset.univ : Finset (Slice n k)).filter
          (fun T => (T.val ∩ S).card = s)).card : ℝ) := by
    simp
  rw [hsum, Slice.card,
    Slice.card_filter_slice_inter_eq_choose_mul_choose S hs, Nat.cast_mul]

/-- Exact adjacent-mass identity for the hypergeometric distribution. It is the division-free
form of Filmus's ratio
`P[X=s+1]/P[X=s] = (t-s)(k-s)/((s+1)(n-t-k+s+1))`. -/
theorem hypergeomMass_succ_mul {n k : ℕ} (S : Finset (Fin n)) (s : ℕ)
    (hk : k ≤ n) (_hst : s < S.card) (hsk : s < k)
    (hout : k - s ≤ n - S.card) :
    hypergeomMass (k := k) S (s + 1) *
        (((s + 1) * (n - S.card - (k - s) + 1) : ℕ) : ℝ) =
      hypergeomMass (k := k) S s *
        (((S.card - s) * (k - s) : ℕ) : ℝ) := by
  have hsSucc : s + 1 ≤ k := by omega
  rw [hypergeomMass_eq_choose_mul_choose S (s + 1) hsSucc,
    hypergeomMass_eq_choose_mul_choose S s hsk.le]
  have hchoose : (Nat.choose n k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hk).ne'
  have hleft := Nat.choose_succ_right_eq S.card s
  let r := k - s
  let N := n - S.card
  have hr : 0 < r := by simp [r]; omega
  have hrN : r ≤ N := by simpa [r, N] using hout
  have hright := Nat.choose_succ_right_eq N (r - 1)
  have hrPred : r - 1 + 1 = r := by omega
  have hNPred : N - (r - 1) = N - r + 1 := by omega
  rw [hrPred, hNPred] at hright
  have hkSuccSub : k - (s + 1) = r - 1 := by simp [r]; omega
  rw [hkSuccSub]
  dsimp [r, N] at hright
  have hnat :
      Nat.choose S.card (s + 1) * Nat.choose (n - S.card) (k - s - 1) *
          ((s + 1) * (n - S.card - (k - s) + 1)) =
        Nat.choose S.card s * Nat.choose (n - S.card) (k - s) *
          ((S.card - s) * (k - s)) := by
    calc
      _ = (Nat.choose S.card (s + 1) * (s + 1)) *
          (Nat.choose (n - S.card) (k - s - 1) *
            (n - S.card - (k - s) + 1)) := by ring
      _ = (Nat.choose S.card s * (S.card - s)) *
          (Nat.choose (n - S.card) (k - s) * (k - s)) := by
        rw [hleft, ← hright]
      _ = _ := by ring
  dsimp [r, N] at ⊢
  field_simp [hchoose]
  exact_mod_cast hnat

/-- The adjacent mass ratio `(t - s)(k - s) / ((s + 1)(n - t - (k - s) + 1))`: for `t = |S|`,
`P[X = s + 1] = P[X = s] · hypergeomRatio n k t s` (`hypergeomMass_succ_eq_mul_ratio`). -/
def hypergeomRatio (n k t s : ℕ) : ℝ :=
  (((t - s) * (k - s) : ℕ) : ℝ) /
    (((s + 1) * (n - t - (k - s) + 1) : ℕ) : ℝ)

/-- Algebraic balance underlying the location of the hypergeometric mode. -/
theorem hypergeom_ratio_balance_nat {n k t s : ℕ}
    (hst : s ≤ t) (hsk : s ≤ k) (htk : t + k ≤ n) :
    (t - s) * (k - s) + (s + 1) * (n + 2) =
      (s + 1) * (n - t - (k - s) + 1) + (k + 1) * (t + 1) := by
  have hout : k - s ≤ n - t := by omega
  apply Nat.cast_injective (R := ℤ)
  push_cast [Nat.cast_sub hst, Nat.cast_sub hsk, Nat.cast_sub hout]
  rw [Nat.cast_sub (by omega : t ≤ n)]
  ring

/-- The adjacent ratio is at least one exactly up to the hypergeometric mode threshold. -/
theorem one_le_hypergeomRatio_iff {n k t s : ℕ}
    (hst : s < t) (hsk : s < k) (htk : t + k ≤ n) :
    1 ≤ hypergeomRatio n k t s ↔ (s + 1) * (n + 2) ≤ (k + 1) * (t + 1) := by
  have hden : 0 < (((s + 1) * (n - t - (k - s) + 1) : ℕ) : ℝ) := by positivity
  unfold hypergeomRatio
  rw [one_le_div₀ hden]
  norm_cast
  have hbalance := hypergeom_ratio_balance_nat hst.le hsk.le htk
  omega

/-- The reverse mode criterion for the adjacent ratio. -/
theorem hypergeomRatio_le_one_iff {n k t s : ℕ}
    (hst : s < t) (hsk : s < k) (htk : t + k ≤ n) :
    hypergeomRatio n k t s ≤ 1 ↔ (k + 1) * (t + 1) ≤ (s + 1) * (n + 2) := by
  have hden : 0 < (((s + 1) * (n - t - (k - s) + 1) : ℕ) : ℝ) := by positivity
  unfold hypergeomRatio
  rw [div_le_one₀ hden]
  norm_cast
  have hbalance := hypergeom_ratio_balance_nat hst.le hsk.le htk
  omega

/-- Every hypergeometric point mass on a nonempty slice is nonnegative. -/
theorem hypergeomMass_nonneg {n k : ℕ} (S : Finset (Fin n)) (s : ℕ) (hk : k ≤ n) :
    0 ≤ hypergeomMass (k := k) S s := by
  let : Nonempty (Slice n k) := Fintype.card_pos_iff.mp (by
    rw [Slice.card]
    exact Nat.choose_pos hk)
  unfold hypergeomMass
  apply Probability.avg_nonneg
  intro T
  split <;> norm_num

theorem hypergeomMass_eq_zero_of_k_lt {n k : ℕ} (S : Finset (Fin n)) (s : ℕ)
    (hs : k < s) : hypergeomMass (k := k) S s = 0 := by
  unfold hypergeomMass
  have hfun : (fun T : Slice n k =>
      if (T.val ∩ S).card = s then (1 : ℝ) else 0) = fun _ => 0 := by
    funext T
    rw [ite_eq_right]
    intro hcard
    have hinter : (T.val ∩ S).card ≤ T.val.card :=
      Finset.card_le_card Finset.inter_subset_left
    omega
  rw [hfun]
  unfold Probability.avg
  simp

theorem hypergeomMass_eq_zero_of_card_lt {n k : ℕ} (S : Finset (Fin n)) (s : ℕ)
    (hs : S.card < s) : hypergeomMass (k := k) S s = 0 := by
  unfold hypergeomMass
  have hfun : (fun T : Slice n k =>
      if (T.val ∩ S).card = s then (1 : ℝ) else 0) = fun _ => 0 := by
    funext T
    rw [ite_eq_right]
    intro hcard
    have hinter : (T.val ∩ S).card ≤ S.card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  rw [hfun]
  unfold Probability.avg
  simp

/-- Successive hypergeometric masses differ by `hypergeomRatio`. -/
theorem hypergeomMass_succ_eq_mul_ratio {n k : ℕ} (S : Finset (Fin n)) (s : ℕ)
    (hk : k ≤ n) (hst : s < S.card) (hsk : s < k)
    (hout : k - s ≤ n - S.card) :
    hypergeomMass (k := k) S (s + 1) =
      hypergeomMass (k := k) S s * hypergeomRatio n k S.card s := by
  have hdenNat : 0 < (s + 1) * (n - S.card - (k - s) + 1) := by positivity
  have hden :
      ((((s + 1) * (n - S.card - (k - s) + 1) : ℕ) : ℝ)) ≠ 0 := by
    exact_mod_cast hdenNat.ne'
  rw [hypergeomRatio, ← mul_div_assoc]
  apply (eq_div_iff hden).2
  exact hypergeomMass_succ_mul S s hk hst hsk hout

/-- Hypergeometric masses increase before the mode threshold. -/
theorem hypergeomMass_le_succ_of_threshold {n k : ℕ} (S : Finset (Fin n)) (s : ℕ)
    (hk : k ≤ n) (hst : s < S.card) (hsk : s < k) (htk : S.card + k ≤ n)
    (hthreshold : (s + 1) * (n + 2) ≤ (k + 1) * (S.card + 1)) :
    hypergeomMass (k := k) S s ≤ hypergeomMass (k := k) S (s + 1) := by
  rw [hypergeomMass_succ_eq_mul_ratio S s hk hst hsk (by omega)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    ((one_le_hypergeomRatio_iff hst hsk htk).2 hthreshold)
    (hypergeomMass_nonneg S s hk)

/-- Hypergeometric masses decrease after the mode threshold. -/
theorem hypergeomMass_succ_le_of_threshold {n k : ℕ} (S : Finset (Fin n)) (s : ℕ)
    (hk : k ≤ n) (hst : s < S.card) (hsk : s < k) (htk : S.card + k ≤ n)
    (hthreshold : (k + 1) * (S.card + 1) ≤ (s + 1) * (n + 2)) :
    hypergeomMass (k := k) S (s + 1) ≤ hypergeomMass (k := k) S s := by
  rw [hypergeomMass_succ_eq_mul_ratio S s hk hst hsk (by omega)]
  exact mul_le_of_le_one_right (hypergeomMass_nonneg S s hk)
    ((hypergeomRatio_le_one_iff hst hsk htk).2 hthreshold)

/-- The standard hypergeometric mode `floor((k+1)(t+1)/(n+2))`, expressed by natural
division. -/
def hypergeomMode (n k t : ℕ) : ℕ := (k + 1) * (t + 1) / (n + 2)

theorem hypergeomMode_mul_le (n k t : ℕ) :
    hypergeomMode n k t * (n + 2) ≤ (k + 1) * (t + 1) := by
  exact Nat.div_mul_le_self _ _

theorem hypergeomMode_lt_succ_mul (n k t : ℕ) :
    (k + 1) * (t + 1) < (hypergeomMode n k t + 1) * (n + 2) := by
  have h := @Nat.lt_div_mul_add ((k + 1) * (t + 1)) (n + 2) (by omega)
  change (k + 1) * (t + 1) <
    ((k + 1) * (t + 1) / (n + 2) + 1) * (n + 2)
  calc
    _ < (k + 1) * (t + 1) / (n + 2) * (n + 2) + (n + 2) := h
    _ = _ := by ring

/-- Under the half-slice hypotheses, the mode lies in the full hypergeometric support. -/
theorem hypergeomMode_le_min {n k t : ℕ} (hk : k ≤ n / 2) (ht : t ≤ n / 2) :
    hypergeomMode n k t ≤ min k t := by
  have hden : 0 < n + 2 := by omega
  have hmodeK : hypergeomMode n k t < k + 1 := by
    rw [hypergeomMode, Nat.div_lt_iff_lt_mul hden]
    exact Nat.mul_lt_mul_of_pos_left (by omega : t + 1 < n + 2) (by omega)
  have hmodeT : hypergeomMode n k t < t + 1 := by
    rw [hypergeomMode, Nat.div_lt_iff_lt_mul hden]
    calc
      (k + 1) * (t + 1) = (t + 1) * (k + 1) := Nat.mul_comm _ _
      _ < (t + 1) * (n + 2) :=
        Nat.mul_lt_mul_of_pos_left (by omega : k + 1 < n + 2) (by omega)
  exact le_min (by omega) (by omega)

/-- If both hypergeometric parameters are at least four, a positive mode lies at least two places
below both ends of the support. -/
theorem hypergeomMode_add_two_le {n k t : ℕ} (hk4 : 4 ≤ k) (ht4 : 4 ≤ t)
    (hk : k ≤ n / 2) (ht : t ≤ n / 2) :
    hypergeomMode n k t + 2 ≤ min k t := by
  have hden : 0 < n + 2 := by omega
  have hmodeLower := hypergeomMode_mul_le n k t
  have hmodeK : hypergeomMode n k t + 2 ≤ k := by
    by_contra h
    have hkPred : k - 1 ≤ hypergeomMode n k t := by omega
    have hfirst : (k - 1) * (n + 2) ≤ (k + 1) * (t + 1) := by
      exact (Nat.mul_le_mul_right _ hkPred).trans hmodeLower
    have htHalf : 2 * (t + 1) ≤ n + 2 := by omega
    have hsecond : 2 * ((k + 1) * (t + 1)) ≤ (k + 1) * (n + 2) := by
      calc
        2 * ((k + 1) * (t + 1)) = (k + 1) * (2 * (t + 1)) := by ring
        _ ≤ (k + 1) * (n + 2) := Nat.mul_le_mul_left _ htHalf
    have hcancel : 2 * (k - 1) ≤ k + 1 := by
      exact Nat.le_of_mul_le_mul_right (by
        calc
          2 * (k - 1) * (n + 2) = 2 * ((k - 1) * (n + 2)) := by ring
          _ ≤ 2 * ((k + 1) * (t + 1)) := Nat.mul_le_mul_left _ hfirst
          _ ≤ (k + 1) * (n + 2) := hsecond) hden
    omega
  have hmodeT : hypergeomMode n k t + 2 ≤ t := by
    by_contra h
    have htPred : t - 1 ≤ hypergeomMode n k t := by omega
    have hfirst : (t - 1) * (n + 2) ≤ (k + 1) * (t + 1) := by
      exact (Nat.mul_le_mul_right _ htPred).trans hmodeLower
    have hkHalf : 2 * (k + 1) ≤ n + 2 := by omega
    have hsecond : 2 * ((k + 1) * (t + 1)) ≤ (t + 1) * (n + 2) := by
      calc
        2 * ((k + 1) * (t + 1)) = (t + 1) * (2 * (k + 1)) := by ring
        _ ≤ (t + 1) * (n + 2) := Nat.mul_le_mul_left _ hkHalf
    have hcancel : 2 * (t - 1) ≤ t + 1 := by
      exact Nat.le_of_mul_le_mul_right (by
        calc
          2 * (t - 1) * (n + 2) = 2 * ((t - 1) * (n + 2)) := by ring
          _ ≤ 2 * ((k + 1) * (t + 1)) := Nat.mul_le_mul_left _ hfirst
          _ ≤ (t + 1) * (n + 2) := hsecond) hden
    omega
  exact le_min hmodeK hmodeT

/-- The mass at the standard mode dominates every mass in the feasible support. -/
theorem hypergeomMass_le_mode {n k : ℕ} (S : Finset (Fin n)) (s : ℕ)
    (hk : k ≤ n / 2) (hS : S.card ≤ n / 2) (hsk : s ≤ k) (hsS : s ≤ S.card) :
    hypergeomMass (k := k) S s ≤
      hypergeomMass (k := k) S (hypergeomMode n k S.card) := by
  have hkn : k ≤ n := by omega
  have htk : S.card + k ≤ n := by omega
  have hmode := hypergeomMode_le_min hk hS
  have hmodeK : hypergeomMode n k S.card ≤ k := hmode.trans (min_le_left _ _)
  have hmodeS : hypergeomMode n k S.card ≤ S.card := hmode.trans (min_le_right _ _)
  by_cases hsm : s ≤ hypergeomMode n k S.card
  · have hchain : ∀ q : ℕ, s ≤ q → q ≤ hypergeomMode n k S.card →
        hypergeomMass (k := k) S s ≤ hypergeomMass (k := k) S q := by
      intro q hsq hqmode
      induction q, hsq using Nat.le_induction with
      | base => exact le_rfl
      | succ q hsq ih =>
          have hqLtMode : q < hypergeomMode n k S.card := by omega
          have hqS : q < S.card := lt_of_lt_of_le hqLtMode hmodeS
          have hqK : q < k := lt_of_lt_of_le hqLtMode hmodeK
          have hthreshold :
              (q + 1) * (n + 2) ≤ (k + 1) * (S.card + 1) := by
            calc
              (q + 1) * (n + 2) ≤ hypergeomMode n k S.card * (n + 2) := by
                exact Nat.mul_le_mul_right _ (by omega)
              _ ≤ (k + 1) * (S.card + 1) := hypergeomMode_mul_le _ _ _
          exact (ih (by omega)).trans
            (hypergeomMass_le_succ_of_threshold S q hkn hqS hqK htk hthreshold)
    exact hchain _ hsm le_rfl
  · have hms : hypergeomMode n k S.card ≤ s := by omega
    clear hsm
    induction s, hms using Nat.le_induction with
    | base => exact le_rfl
    | succ q hmq ih =>
        have hqS : q < S.card := by omega
        have hqK : q < k := by omega
        have hthreshold :
            (k + 1) * (S.card + 1) ≤ (q + 1) * (n + 2) := by
          have hlower := hypergeomMode_lt_succ_mul n k S.card
          have hmodeSucc : hypergeomMode n k S.card + 1 ≤ q + 1 := by omega
          exact (Nat.le_of_lt hlower).trans
            (Nat.mul_le_mul_right _ hmodeSucc)
        exact (hypergeomMass_succ_le_of_threshold S q hkn hqS hqK htk hthreshold).trans
          (ih (by omega) (by omega))

/-- The modal mass dominates every point mass, including values outside the feasible support. -/
theorem hypergeomMass_le_mode_all {n k : ℕ} (S : Finset (Fin n)) (s : ℕ)
    (hk : k ≤ n / 2) (hS : S.card ≤ n / 2) :
    hypergeomMass (k := k) S s ≤
      hypergeomMass (k := k) S (hypergeomMode n k S.card) := by
  by_cases hsk : s ≤ k
  · by_cases hsS : s ≤ S.card
    · exact hypergeomMass_le_mode S s hk hS hsk hsS
    · rw [hypergeomMass_eq_zero_of_card_lt S s (by omega)]
      exact hypergeomMass_nonneg S _ (by omega)
  · rw [hypergeomMass_eq_zero_of_k_lt S s (by omega)]
    exact hypergeomMass_nonneg S _ (by omega)

/-- Three distinct point masses of the intersection-size distribution have total mass at most
one. -/
theorem hypergeomMass_add_add_le_one {n k : ℕ} (S : Finset (Fin n))
    (a b c : ℕ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hk : k ≤ n) :
    hypergeomMass (k := k) S a + hypergeomMass (k := k) S b +
      hypergeomMass (k := k) S c ≤ 1 := by
  let : Nonempty (Slice n k) := Fintype.card_pos_iff.mp (by
    rw [Slice.card]
    exact Nat.choose_pos hk)
  have hpoint (T : Slice n k) :
      (if (T.val ∩ S).card = a then (1 : ℝ) else 0) +
          (if (T.val ∩ S).card = b then 1 else 0) +
          (if (T.val ∩ S).card = c then 1 else 0) ≤ 1 := by
    split_ifs <;> norm_num at * <;> omega
  have havg := Probability.avg_le_avg hpoint
  rw [Probability.avg_add, Probability.avg_add, Probability.avg_const] at havg
  exact havg

/-- Consecutive adjacent-mass ratios decrease by at most a factor of `16` in the interior of the
hypergeometric support. This is the four-factor estimate in Filmus Lemma 4.7. -/
theorem hypergeomRatio_le_sixteen_mul_succ {n k t s : ℕ}
    (hst : s + 2 ≤ t) (hsk : s + 2 ≤ k) (htk : t + k ≤ n) :
    hypergeomRatio n k t s ≤ 16 * hypergeomRatio n k t (s + 1) := by
  have hden : 0 < (((s + 1) * (n - t - (k - s) + 1) : ℕ) : ℝ) := by positivity
  have hdenSucc :
      0 < ((((s + 1 + 1) * (n - t - (k - (s + 1)) + 1) : ℕ) : ℝ)) := by
    positivity
  have htFactor : ((t - s : ℕ) : ℝ) ≤ 2 * ((t - (s + 1) : ℕ) : ℝ) := by
    norm_cast
    omega
  have hkFactor : ((k - s : ℕ) : ℝ) ≤ 2 * ((k - (s + 1) : ℕ) : ℝ) := by
    norm_cast
    omega
  have hsFactor : ((s + 2 : ℕ) : ℝ) ≤ 2 * ((s + 1 : ℕ) : ℝ) := by
    norm_cast
    omega
  have hcompFactor :
      ((n - t - (k - (s + 1)) + 1 : ℕ) : ℝ) ≤
        2 * ((n - t - (k - s) + 1 : ℕ) : ℝ) := by
    norm_cast
    omega
  have hmain :
      (((t - s) * (k - s) : ℕ) : ℝ) *
          (((s + 2) * (n - t - (k - (s + 1)) + 1) : ℕ) : ℝ) ≤
        16 * (((t - (s + 1)) * (k - (s + 1)) : ℕ) : ℝ) *
          (((s + 1) * (n - t - (k - s) + 1) : ℕ) : ℝ) := by
    norm_num only [Nat.cast_mul]
    calc
      ((t - s : ℕ) : ℝ) * ((k - s : ℕ) : ℝ) *
          (((s + 2 : ℕ) : ℝ) * ((n - t - (k - (s + 1)) + 1 : ℕ) : ℝ)) ≤
        (2 * ((t - (s + 1) : ℕ) : ℝ)) * (2 * ((k - (s + 1) : ℕ) : ℝ)) *
          ((2 * ((s + 1 : ℕ) : ℝ)) *
            (2 * ((n - t - (k - s) + 1 : ℕ) : ℝ))) := by
        gcongr
      _ = 16 * (((t - (s + 1) : ℕ) : ℝ) * ((k - (s + 1) : ℕ) : ℝ)) *
          (((s + 1 : ℕ) : ℝ) * ((n - t - (k - s) + 1 : ℕ) : ℝ)) := by ring
  unfold hypergeomRatio
  calc
    (((t - s) * (k - s) : ℕ) : ℝ) /
        (((s + 1) * (n - t - (k - s) + 1) : ℕ) : ℝ) ≤
      (16 * (((t - (s + 1)) * (k - (s + 1)) : ℕ) : ℝ)) /
        (((s + 1 + 1) * (n - t - (k - (s + 1)) + 1) : ℕ) : ℝ) :=
      (div_le_div_iff₀ hden hdenSucc).2 hmain
    _ = 16 *
        ((((t - (s + 1)) * (k - (s + 1)) : ℕ) : ℝ) /
          (((s + 1 + 1) * (n - t - (k - (s + 1)) + 1) : ℕ) : ℝ)) := by ring

/-- When one side of the hypergeometric experiment has size at most three, every adjacent
mass ratio is bounded by the universal constant nine. This is the finite edge case in Filmus
Lemma 4.7. -/
theorem hypergeomRatio_le_nine_of_small_parameter {n k t s : ℕ}
    (hk : k ≤ n / 2) (ht : t ≤ n / 2) (hst : s < t) (hsk : s < k)
    (hsmall : k ≤ 3 ∨ t ≤ 3) : hypergeomRatio n k t s ≤ 9 := by
  have hden :
      0 < (((s + 1) * (n - t - (k - s) + 1) : ℕ) : ℝ) := by
    positivity
  unfold hypergeomRatio
  rw [div_le_iff₀ hden]
  norm_cast
  rcases hsmall with hk3 | ht3
  · interval_cases k <;> interval_cases s <;> omega
  · interval_cases t <;> interval_cases s <;> omega

/-- The hypergeometric point masses over their complete support sum to one. -/
theorem sum_hypergeomMass_range_eq_one {n k : ℕ} (S : Finset (Fin n)) (hk : k ≤ n) :
    ∑ s ∈ Finset.range (min k S.card + 1), hypergeomMass (k := k) S s = 1 := by
  classical
  let : Nonempty (Slice n k) := Fintype.card_pos_iff.mp (by
    rw [Slice.card]
    exact Nat.choose_pos hk)
  unfold hypergeomMass Probability.avg
  rw [← Finset.sum_div]
  have hsum :
      (∑ s ∈ Finset.range (min k S.card + 1),
          ∑ T : Slice n k, if (T.val ∩ S).card = s then (1 : ℝ) else 0) =
        (Fintype.card (Slice n k) : ℝ) := by
    rw [Finset.sum_comm]
    simp [show ∀ T : Slice n k, (T.val ∩ S).card < min k S.card + 1 by
      intro T
      have hkCard : (T.val ∩ S).card ≤ k := by
        calc
          (T.val ∩ S).card ≤ T.val.card := Finset.card_le_card Finset.inter_subset_left
          _ = k := T.property
      have hSCard : (T.val ∩ S).card ≤ S.card :=
        Finset.card_le_card Finset.inter_subset_right
      omega]
  rw [hsum]
  exact div_self (by positivity)

/-- If either sample size or marked-set size is at most three, the probability of avoiding
the marked set is bounded below by a universal constant. This supplies the finite edge case in
Filmus Lemma 4.7. -/
theorem one_div_820_le_hypergeomMass_zero_of_small_parameter {n k : ℕ}
    (S : Finset (Fin n)) (hk : k ≤ n / 2) (hS : S.card ≤ n / 2)
    (hsmall : k ≤ 3 ∨ S.card ≤ 3) :
    (1 / 820 : ℝ) ≤ hypergeomMass (k := k) S 0 := by
  have hkn : k ≤ n := by omega
  have htk : S.card + k ≤ n := by omega
  have hzero := hypergeomMass_nonneg S 0 hkn
  have hone : hypergeomMass (k := k) S 1 ≤ 9 * hypergeomMass (k := k) S 0 := by
    by_cases hsupp : 1 ≤ min k S.card
    · have hmass := hypergeomMass_succ_eq_mul_ratio S 0 hkn (by omega) (by omega)
          (by omega)
      have hratio := hypergeomRatio_le_nine_of_small_parameter (s := 0) hk hS
        (by omega) (by omega) hsmall
      rw [show 1 = 0 + 1 by omega, hmass]
      nlinarith [mul_le_mul_of_nonneg_left hratio hzero]
    · by_cases hkOne : 1 ≤ k
      · rw [hypergeomMass_eq_zero_of_card_lt S 1 (by omega)]
        exact mul_nonneg (by norm_num) hzero
      · rw [hypergeomMass_eq_zero_of_k_lt S 1 (by omega)]
        exact mul_nonneg (by norm_num) hzero
  have htwo : hypergeomMass (k := k) S 2 ≤ 81 * hypergeomMass (k := k) S 0 := by
    by_cases hsupp : 2 ≤ min k S.card
    · have hmass := hypergeomMass_succ_eq_mul_ratio S 1 hkn (by omega) (by omega)
          (by omega)
      have hratio := hypergeomRatio_le_nine_of_small_parameter (s := 1) hk hS
        (by omega) (by omega) hsmall
      have honeNonneg := hypergeomMass_nonneg S 1 hkn
      rw [show 2 = 1 + 1 by omega, hmass]
      have hstep := mul_le_mul_of_nonneg_left hratio honeNonneg
      nlinarith [mul_le_mul_of_nonneg_right hone (by norm_num : (0 : ℝ) ≤ 9)]
    · by_cases hkTwo : 2 ≤ k
      · rw [hypergeomMass_eq_zero_of_card_lt S 2 (by omega)]
        exact mul_nonneg (by norm_num) hzero
      · rw [hypergeomMass_eq_zero_of_k_lt S 2 (by omega)]
        exact mul_nonneg (by norm_num) hzero
  have hthree : hypergeomMass (k := k) S 3 ≤ 729 * hypergeomMass (k := k) S 0 := by
    by_cases hsupp : 3 ≤ min k S.card
    · have hmass := hypergeomMass_succ_eq_mul_ratio S 2 hkn (by omega) (by omega)
          (by omega)
      have hratio := hypergeomRatio_le_nine_of_small_parameter (s := 2) hk hS
        (by omega) (by omega) hsmall
      have htwoNonneg := hypergeomMass_nonneg S 2 hkn
      rw [show 3 = 2 + 1 by omega, hmass]
      have hstep := mul_le_mul_of_nonneg_left hratio htwoNonneg
      nlinarith [mul_le_mul_of_nonneg_right htwo (by norm_num : (0 : ℝ) ≤ 9)]
    · by_cases hkThree : 3 ≤ k
      · rw [hypergeomMass_eq_zero_of_card_lt S 3 (by omega)]
        exact mul_nonneg (by norm_num) hzero
      · rw [hypergeomMass_eq_zero_of_k_lt S 3 (by omega)]
        exact mul_nonneg (by norm_num) hzero
  let r := min k S.card
  have hr : r ≤ 3 := by simp only [r]; omega
  have htotal := sum_hypergeomMass_range_eq_one S hkn
  change ∑ s ∈ Finset.range (r + 1), hypergeomMass (k := k) S s = 1 at htotal
  interval_cases r <;> norm_num [Finset.sum_range_succ] at htotal ⊢ <;> nlinarith

/-- The size conclusion in Filmus Lemma 4.7 is automatic when either hypergeometric parameter
is at most three. -/
theorem card_le_three_halves_div_density_of_small_parameter {n k : ℕ}
    (S : Finset (Fin n)) (hkPos : 0 < k) (hk : k ≤ n / 2) (hS : S.card ≤ n / 2)
    (hsmall : k ≤ 3 ∨ S.card ≤ 3) :
    (S.card : ℝ) ≤ (3 / 2 : ℝ) / ((k : ℝ) / (n : ℝ)) := by
  have hnPos : 0 < n := by omega
  have hkTwo : 2 * k ≤ n := by omega
  have hSTwo : 2 * S.card ≤ n := by omega
  have hprodNat : 2 * (S.card * k) ≤ 3 * n := by
    rcases hsmall with hk3 | hS3
    · calc
        2 * (S.card * k) = (2 * S.card) * k := by ring
        _ ≤ n * k := Nat.mul_le_mul_right k hSTwo
        _ ≤ n * 3 := Nat.mul_le_mul_left n hk3
        _ = 3 * n := by ring
    · calc
        2 * (S.card * k) = S.card * (2 * k) := by ring
        _ ≤ S.card * n := Nat.mul_le_mul_left S.card hkTwo
        _ ≤ 3 * n := Nat.mul_le_mul_right n hS3
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hnPos
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hkPos
  have hp : 0 < (k : ℝ) / (n : ℝ) := div_pos hkR hnR
  apply (le_div_iff₀ hp).2
  have hprodR :
      2 * ((S.card : ℝ) * (k : ℝ)) ≤ 3 * (n : ℝ) := by
    exact_mod_cast hprodNat
  rw [show (S.card : ℝ) * ((k : ℝ) / (n : ℝ)) =
      ((S.card : ℝ) * (k : ℝ)) / (n : ℝ) by ring]
  apply (div_le_iff₀ hnR).2
  nlinarith

/-- Filmus Lemma 4.7 in the interior case `k, |S| ≥ 4`: under the hypotheses of
`filmus_hypergeom_two_point`, `Pr[X = 0] > 1/3` and `|S| ≤ 3/(2p)`. -/
theorem filmus_hypergeom_two_point_large_parameters {n k : ℕ} (S : Finset (Fin n))
    (hk4 : 4 ≤ k) (hS4 : 4 ≤ S.card) (hk : k ≤ n / 2) (hS : S.card ≤ n / 2)
    (m : ℕ)
    (hconcentrated :
      1 - (1 / 50000 : ℝ) ≤
        hypergeomMass (k := k) S m + hypergeomMass (k := k) S (m + 1)) :
    (1 / 3 : ℝ) < hypergeomMass (k := k) S 0 ∧
      (S.card : ℝ) ≤ (3 / 2 : ℝ) / ((k : ℝ) / (n : ℝ)) := by
  have hkn : k ≤ n := by omega
  have htk : S.card + k ≤ n := by omega
  let s₀ := hypergeomMode n k S.card
  have hmodeK : s₀ ≤ k :=
    (hypergeomMode_le_min hk hS).trans (min_le_left _ _)
  have hmodeS : s₀ ≤ S.card :=
    (hypergeomMode_le_min hk hS).trans (min_le_right _ _)
  have hmMode := hypergeomMass_le_mode_all S m hk hS
  have hm1Mode := hypergeomMass_le_mode_all S (m + 1) hk hS
  have hmodeMass : (1 / 3 : ℝ) < hypergeomMass (k := k) S s₀ := by
    nlinarith
  have hs₀Zero : s₀ = 0 := by
    by_contra hs₀
    have hs₀Pos : 1 ≤ s₀ := by omega
    have hsupport : s₀ + 2 ≤ min k S.card :=
      hypergeomMode_add_two_le hk4 hS4 hk hS
    have hs₀K : s₀ + 2 ≤ k := hsupport.trans (min_le_left _ _)
    have hs₀S : s₀ + 2 ≤ S.card := hsupport.trans (min_le_right _ _)
    have hprevThreshold :
        (s₀ - 1 + 1) * (n + 2) ≤ (k + 1) * (S.card + 1) := by
      have hmodeLower :
          s₀ * (n + 2) ≤ (k + 1) * (S.card + 1) := by
        simpa only [s₀] using hypergeomMode_mul_le n k S.card
      rw [Nat.sub_add_cancel hs₀Pos]
      exact hmodeLower
    have hratioPrev : 1 ≤ hypergeomRatio n k S.card (s₀ - 1) :=
      (one_le_hypergeomRatio_iff (by omega) (by omega) htk).2 hprevThreshold
    have hratioStepPrev := hypergeomRatio_le_sixteen_mul_succ
      (n := n) (k := k) (t := S.card) (s := s₀ - 1) (by omega) (by omega) htk
    have hratioMode : (1 / 16 : ℝ) ≤ hypergeomRatio n k S.card s₀ := by
      have hs₀Pred : s₀ - 1 + 1 = s₀ := by omega
      rw [hs₀Pred] at hratioStepPrev
      nlinarith
    have hratioStepMode := hypergeomRatio_le_sixteen_mul_succ
      (n := n) (k := k) (t := S.card) (s := s₀) hs₀S hs₀K htk
    have hratioNext : (1 / 256 : ℝ) ≤ hypergeomRatio n k S.card (s₀ + 1) := by
      nlinarith
    have hmassSucc := hypergeomMass_succ_eq_mul_ratio S s₀ hkn (by omega) (by omega)
      (by omega)
    have hmassSuccSucc := hypergeomMass_succ_eq_mul_ratio S (s₀ + 1) hkn
      (by omega) (by omega) (by omega)
    have hmodeNonneg := hypergeomMass_nonneg S s₀ hkn
    have hfirstProduct :
        hypergeomMass (k := k) S s₀ * (1 / 16 : ℝ) ≤
          hypergeomMass (k := k) S s₀ * hypergeomRatio n k S.card s₀ :=
      mul_le_mul_of_nonneg_left hratioMode hmodeNonneg
    have hsuccNonneg :
        0 ≤ hypergeomMass (k := k) S s₀ * hypergeomRatio n k S.card s₀ := by
      rw [← hmassSucc]
      exact hypergeomMass_nonneg S (s₀ + 1) hkn
    have hsecondProduct :
        (hypergeomMass (k := k) S s₀ * hypergeomRatio n k S.card s₀) *
            (1 / 256 : ℝ) ≤
          (hypergeomMass (k := k) S s₀ * hypergeomRatio n k S.card s₀) *
            hypergeomRatio n k S.card (s₀ + 1) :=
      mul_le_mul_of_nonneg_left hratioNext hsuccNonneg
    have hfarMass : (1 / 12288 : ℝ) < hypergeomMass (k := k) S (s₀ + 2) := by
      have hlower :
          hypergeomMass (k := k) S s₀ * (1 / 16 : ℝ) * (1 / 256 : ℝ) ≤
            hypergeomMass (k := k) S (s₀ + 2) := by
        calc
          _ ≤ (hypergeomMass (k := k) S s₀ *
              hypergeomRatio n k S.card s₀) * (1 / 256 : ℝ) :=
            mul_le_mul_of_nonneg_right hfirstProduct (by norm_num)
          _ ≤ (hypergeomMass (k := k) S s₀ *
              hypergeomRatio n k S.card s₀) *
                hypergeomRatio n k S.card (s₀ + 1) := hsecondProduct
          _ = hypergeomMass (k := k) S (s₀ + 2) := by
            rw [← hmassSucc, ← hmassSuccSucc]
      nlinarith
    by_cases hs₀Pair : s₀ = m ∨ s₀ = m + 1
    · have hfarM : s₀ + 2 ≠ m := by omega
      have hfarM1 : s₀ + 2 ≠ m + 1 := by omega
      have hthree := hypergeomMass_add_add_le_one S m (m + 1) (s₀ + 2)
        (by omega) (Ne.symm hfarM) (Ne.symm hfarM1) hkn
      nlinarith
    · have hs₀M : s₀ ≠ m := fun h => hs₀Pair (Or.inl h)
      have hs₀M1 : s₀ ≠ m + 1 := fun h => hs₀Pair (Or.inr h)
      have hthree := hypergeomMass_add_add_le_one S m (m + 1) s₀
        (by omega) (Ne.symm hs₀M) (Ne.symm hs₀M1) hkn
      nlinarith
  have hzeroMass : (1 / 3 : ℝ) < hypergeomMass (k := k) S 0 := by
    simpa only [hs₀Zero] using hmodeMass
  refine ⟨hzeroMass, ?_⟩
  have hmodeUpper :
      (k + 1) * (S.card + 1) < (s₀ + 1) * (n + 2) := by
    simpa only [s₀] using hypergeomMode_lt_succ_mul n k S.card
  rw [hs₀Zero, zero_add, one_mul] at hmodeUpper
  have hkt : k * S.card < n := by nlinarith
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 < (k : ℝ) / (n : ℝ) := div_pos hkR hnR
  apply (le_div_iff₀ hp).2
  have hratio : (S.card : ℝ) * (k : ℝ) / (n : ℝ) < 1 := by
    rw [div_lt_one hnR]
    exact_mod_cast (show S.card * k < n by simpa [Nat.mul_comm] using hkt)
  rw [show (S.card : ℝ) * ((k : ℝ) / (n : ℝ)) =
      (S.card : ℝ) * (k : ℝ) / (n : ℝ) by ring]
  exact hratio.le.trans (by norm_num)

/-- **Filmus Lemma 4.7.** Let `0 < k ≤ n/2`, `|S| ≤ n/2` and `p = k/n`. If
`Pr[X ∈ {m, m + 1}] ≥ 1 - 1/50000` for some `m`, then `Pr[X = 0] ≥ 1/820` and `|S| ≤ 3/(2p)`. -/
theorem filmus_hypergeom_two_point {n k : ℕ} (S : Finset (Fin n))
    (hkPos : 0 < k) (hk : k ≤ n / 2) (hS : S.card ≤ n / 2) (m : ℕ)
    (hconcentrated :
      1 - (1 / 50000 : ℝ) ≤
        hypergeomMass (k := k) S m + hypergeomMass (k := k) S (m + 1)) :
    (1 / 820 : ℝ) ≤ hypergeomMass (k := k) S 0 ∧
      (S.card : ℝ) ≤ (3 / 2 : ℝ) / ((k : ℝ) / (n : ℝ)) := by
  by_cases hk4 : 4 ≤ k
  · by_cases hS4 : 4 ≤ S.card
    · obtain ⟨hzero, hcard⟩ :=
        filmus_hypergeom_two_point_large_parameters S hk4 hS4 hk hS m hconcentrated
      exact ⟨by nlinarith, hcard⟩
    · have hsmall : k ≤ 3 ∨ S.card ≤ 3 := Or.inr (by omega)
      exact ⟨one_div_820_le_hypergeomMass_zero_of_small_parameter S hk hS hsmall,
        card_le_three_halves_div_density_of_small_parameter S hkPos hk hS hsmall⟩
  · have hsmall : k ≤ 3 ∨ S.card ≤ 3 := Or.inl (by omega)
    exact ⟨one_div_820_le_hypergeomMass_zero_of_small_parameter S hk hS hsmall,
      card_le_three_halves_div_density_of_small_parameter S hkPos hk hS hsmall⟩

/-- `filmus_hypergeom_two_point` with an integer index `m`, the form that arises after rounding
the additive constant in Lemma 4.8. -/
theorem filmus_hypergeom_two_point_int {n k : ℕ} (S : Finset (Fin n))
    (hkPos : 0 < k) (hk : k ≤ n / 2) (hS : S.card ≤ n / 2) (m : ℤ)
    (hconcentrated : 1 - (1 / 50000 : ℝ) ≤ hypergeomIntPairMass (k := k) S m) :
    (1 / 820 : ℝ) ≤ hypergeomMass (k := k) S 0 ∧
      (S.card : ℝ) ≤ (3 / 2 : ℝ) / ((k : ℝ) / (n : ℝ)) := by
  have hkn : k ≤ n := by omega
  by_cases hm : 0 ≤ m
  · let q := m.toNat
    have hqCast : (q : ℤ) = m := by
      simp only [q, Int.toNat_of_nonneg hm]
    have hpair :
        hypergeomIntPairMass (k := k) S m =
          hypergeomMass (k := k) S q + hypergeomMass (k := k) S (q + 1) := by
      unfold hypergeomIntPairMass hypergeomMass
      rw [← Probability.avg_add]
      apply congrArg Probability.avg
      funext T
      rw [← hqCast]
      by_cases hq : (T.val ∩ S).card = q
      · simp [hq]
      · by_cases hqOne : (T.val ∩ S).card = q + 1
        · simp [hqOne]
        · have hqOneInt :
              ((T.val ∩ S).card : ℤ) ≠ (q : ℤ) + 1 := by
            intro h
            apply hqOne
            exact_mod_cast h
          simp [hqOne, hqOneInt]
    rw [hpair] at hconcentrated
    exact filmus_hypergeom_two_point S hkPos hk hS q hconcentrated
  · have hmNeg : m < 0 := by omega
    by_cases hmOne : m = -1
    · have hpair : hypergeomIntPairMass (k := k) S m = hypergeomMass (k := k) S 0 := by
        subst m
        unfold hypergeomIntPairMass hypergeomMass
        apply congrArg Probability.avg
        funext T
        simp
      have honeNonneg := hypergeomMass_nonneg S 1 hkn
      have hnatural :
          1 - (1 / 50000 : ℝ) ≤
            hypergeomMass (k := k) S 0 + hypergeomMass (k := k) S 1 := by
        rw [hpair] at hconcentrated
        linarith
      exact filmus_hypergeom_two_point S hkPos hk hS 0 hnatural
    · have hmTwo : m ≤ -2 := by omega
      have hpair : hypergeomIntPairMass (k := k) S m = 0 := by
        unfold hypergeomIntPairMass
        have hfun : (fun T : Slice n k =>
            if ((T.val ∩ S).card : ℤ) = m ∨ ((T.val ∩ S).card : ℤ) = m + 1
              then (1 : ℝ) else 0) = fun _ => 0 := by
          funext T
          rw [ite_eq_right]
          intro h
          rcases h with h | h <;> omega
        rw [hfun]
        unfold Probability.avg
        simp
      rw [hpair] at hconcentrated
      norm_num at hconcentrated

end Slice.FKN
