import Games.FeigeKilian.McKayWormald.Reverse.Y2Reindex

/-!
# McKay--Wormald: lower bound on an adjacent class ratio

This file turns the averaged bracket on reverse bad choices of the double-link switching
(Lemma 4.4 of McKay--Wormald) into a lower bound on the ratio of the sizes of two adjacent
configuration classes, the class `i` and the class with one fewer double link.  The bound is
`(M₂² - E) / (4δ(nd - 4δ)²)`, where `M₂ = nd(d-1)`, `δ` is the double-link count, `E` is the
explicit error `mckayWormaldDSwitching_reversePaperScaleBadError` coming from the `Y₁`--`Y₄`
estimates (error terms of the order used in the paper, hence "paper scale"), and the
denominator is the exact forward count of initial choices for a class with no loops and no
triple links.

The proof bounds the total `V` of valid reverse labels over the smaller class from below,
identifies it with the forward total over class `i` by the forward/reverse incidence equality,
and bounds the latter by the class size times the forward initial-choice count.  The
double-link count `δ` stays a free parameter throughout.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The explicit upper estimate `E(n, d, δ)` for the reverse bad-choice aggregate, from the
`Y₁`--`Y₄` analysis.  It is stated at the same aggregate level as
`mckayWormaldDSwitching_reverseAverage_count_bracket_paperScale`. -/
def mckayWormaldDSwitching_reversePaperScaleBadError
    (n d delta : ℕ) : ℝ :=
  ((n * d * (d - 1) * (d * (d - 1)) +
      8 * (n * d * (d - 1)) * d ^ 2 +
      8 * (delta - 1) * (n * d * (d - 1)) : ℕ) : ℝ) +
    (((n * d * (d - 1) * (d - 2) : ℕ) : ℝ) ^ 2 /
        ((n * d : ℕ) : ℝ) +
      8 * ((d : ℝ) ^ 2 + (delta : ℝ)) *
        ((n * d * (d - 1) : ℕ) : ℝ)) +
    2 * ((n * d * (d - 1) * d -
        d * (d - 1) * (2 * (delta - 1))) *
        (d * (d - 1)) : ℕ) +
    (16 * (delta - 1) * (d - 2) *
        (n * d * (d - 1)) : ℕ)

/-- The lower bound `(M₂² - E) / (4δ(nd - 4δ)²)` for the adjacent class ratio at class `i`,
with `M₂ = nd(d-1)` and `δ` the double-link count of `i`.  The denominator is the exact forward
initial-choice count for a class with no loops and no triple links. -/
def mckayWormaldDSwitching_cleanReversePaperScaleEndpoint
    {n d : ℕ} (i : mckayWormaldClassIndex n d) : ℝ :=
  let M2 : ℝ := ((n * d * (d - 1) : ℕ) : ℝ)
  (M2 ^ 2 -
      mckayWormaldDSwitching_reversePaperScaleBadError n d i.2.1.1) /
    (4 * (i.2.1.1 : ℝ) *
      (((n * d : ℕ) : ℝ) - 4 * (i.2.1.1 : ℝ)) ^ 2)

/-- The lower bound after extracting the factorial main term `(d-1)² / (4δ)`.  The correction is
affine in `δ - 1`, and the residual denominator `(nd - 4δ)²` is kept exact. -/
def mckayWormaldDSwitching_cleanReversePaperScaleNormalizedCorrection
    (n d delta : ℕ) : ℝ :=
  ((((n * d : ℕ) : ℝ) ^ 2 -
      (((n * d : ℕ) : ℝ) / ((d : ℝ) - 1)) *
        (3 * (d : ℝ) ^ 3 + 10 * (d : ℝ) ^ 2 + 7 * (d : ℝ) + 4 +
          16 * ((delta : ℝ) - 1) * ((d : ℝ) - 1)) +
      4 * ((delta : ℝ) - 1) * (d : ℝ) ^ 2) /
    (((n * d : ℕ) : ℝ) - 4 * (delta : ℝ)) ^ 2)

/-- Exact normalization of the lower bound: multiplying
`mckayWormaldDSwitching_cleanReversePaperScaleEndpoint i` by `4δ / (d-1)²` gives
`mckayWormaldDSwitching_cleanReversePaperScaleNormalizedCorrection n d δ`. -/
theorem mckayWormaldDSwitching_cleanReversePaperScaleEndpoint_normalized_eq
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hn : 0 < n) (hd : 2 ≤ d) (hdelta : 0 < i.2.1.1)
    (hres : 4 * i.2.1.1 < n * d) :
    mckayWormaldDSwitching_cleanReversePaperScaleEndpoint i *
        (4 * (i.2.1.1 : ℝ)) / ((d : ℝ) - 1) ^ 2 =
      mckayWormaldDSwitching_cleanReversePaperScaleNormalizedCorrection
        n d i.2.1.1 := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hdpos : 0 < d := by omega
  have hdelta1 : 1 ≤ i.2.1.1 := by omega
  have hsmall : 2 * (i.2.1.1 - 1) ≤ n * d := by omega
  have hRnat :
      d * (d - 1) * (2 * (i.2.1.1 - 1)) ≤ n * d * (d - 1) * d := by
    have h := Nat.mul_le_mul_left (d * (d - 1)) hsmall
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
  have hd1R : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
    linarith
  have herror_eq :
      mckayWormaldDSwitching_reversePaperScaleBadError n d i.2.1.1 =
        ((n * d * (d - 1) : ℕ) : ℝ) *
          (3 * (d : ℝ) ^ 3 + 10 * (d : ℝ) ^ 2 + 7 * (d : ℝ) + 4 +
            16 * ((i.2.1.1 : ℝ) - 1) * ((d : ℝ) - 1)) -
          4 * ((i.2.1.1 : ℝ) - 1) *
            ((d : ℝ) * ((d : ℝ) - 1)) ^ 2 := by
    dsimp [mckayWormaldDSwitching_reversePaperScaleBadError]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub hRnat, Nat.cast_sub hd1, Nat.cast_sub hd2,
      Nat.cast_sub hdelta1]
    field_simp [ne_of_gt hnR, ne_of_gt hdR, ne_of_gt hd1R]
    ring
  unfold mckayWormaldDSwitching_cleanReversePaperScaleEndpoint
  dsimp only
  rw [herror_eq]
  unfold mckayWormaldDSwitching_cleanReversePaperScaleNormalizedCorrection
  simp only [Nat.cast_mul, Nat.cast_sub hd1]
  have hdeltaR : (0 : ℝ) < (i.2.1.1 : ℝ) := by
    exact_mod_cast hdelta
  have hresR' : (4 * (i.2.1.1 : ℝ)) < ((n * d : ℕ) : ℝ) := by
    exact_mod_cast hres
  have hresR : (0 : ℝ) <
      ((n * d : ℕ) : ℝ) - 4 * (i.2.1.1 : ℝ) := by
    linarith
  field_simp [ne_of_gt hdeltaR, ne_of_gt hd1R, ne_of_gt hresR]
  push_cast
  ring

/-- If `d ≥ 4`, `δ > 0` and `n ≥ 10240 (δ + d + 2)`, the error `E(n, d, δ)` is at most `M₂²`, so
the numerator of the lower bound is nonnegative. -/
theorem mckayWormaldDSwitching_reversePaperScaleBadError_le_m2_sq_of_budget
    {n d delta : ℕ}
    (hd : 4 ≤ d) (hdelta : 0 < delta)
    (hscale : 10240 * (delta + d + 2) ≤ n) :
    mckayWormaldDSwitching_reversePaperScaleBadError n d delta ≤
      ((n * d * (d - 1) : ℕ) : ℝ) ^ 2 := by
  have hn : 0 < n := by omega
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hdpos : 0 < d := by omega
  have hdelta1 : 1 ≤ delta := by omega
  have hsmall : 2 * (delta - 1) ≤ n * d := by
    have hdn : delta ≤ n := by omega
    have h1 : 2 * (delta - 1) ≤ 2 * n := by omega
    have h2 : 2 * n ≤ n * d := by
      calc
        2 * n = n * 2 := by omega
        _ ≤ n * d := Nat.mul_le_mul_left n (by omega)
    exact h1.trans h2
  have hRnat :
      d * (d - 1) * (2 * (delta - 1)) ≤ n * d * (d - 1) * d := by
    have h := Nat.mul_le_mul_left (d * (d - 1)) hsmall
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
  have hd1R : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
    linarith
  let A : ℝ := ((n * d * (d - 1) : ℕ) : ℝ)
  let b : ℝ := (d : ℝ) * ((d : ℝ) - 1)
  let q : ℝ := (delta : ℝ) - 1
  let S : ℝ := (delta : ℝ) + (d : ℝ) + 2
  let T : ℝ :=
    3 * (d : ℝ) ^ 3 + 10 * (d : ℝ) ^ 2 + 7 * (d : ℝ) + 4 +
      16 * q * ((d : ℝ) - 1)
  have hAeq : A = (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) := by
    change ((n * d * (d - 1) : ℕ) : ℝ) =
      (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)
    push_cast
    rw [Nat.cast_sub hd1]
    ring
  have hqnonneg : 0 ≤ q := by
    change 0 ≤ (delta : ℝ) - 1
    exact_mod_cast (Nat.zero_le (delta - 1))
  have hSnonneg : 0 ≤ S := by
    change 0 ≤ (delta : ℝ) + (d : ℝ) + 2
    positivity
  have herror_eq :
      mckayWormaldDSwitching_reversePaperScaleBadError n d delta =
        A * T - 4 * q * b ^ 2 := by
    dsimp [mckayWormaldDSwitching_reversePaperScaleBadError, A, T, q, b]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub hRnat, Nat.cast_sub hd1, Nat.cast_sub hd2,
      Nat.cast_sub hdelta1]
    push_cast
    field_simp [ne_of_gt hnR, ne_of_gt hdR, ne_of_gt hd1R]
    ring
  have hqd : q * ((d : ℝ) - 1) ≤ q * (d : ℝ) ^ 2 := by
    apply mul_le_mul_of_nonneg_left
    · nlinarith [sq_nonneg (d : ℝ)]
    · exact hqnonneg
  have hbase :
      3 * (d : ℝ) ^ 3 + 10 * (d : ℝ) ^ 2 + 7 * (d : ℝ) + 4 ≤
        32 * ((d : ℝ) + 2) * (d : ℝ) ^ 2 := by
    have hdlower : 4 * (d : ℝ) ≤ (d : ℝ) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left
        (show (4 : ℝ) ≤ (d : ℝ) by exact_mod_cast hd)
        (by positivity : 0 ≤ (d : ℝ))
      nlinarith
    nlinarith [sq_nonneg (d : ℝ)]
  have hTbound : T ≤ 32 * S * (d : ℝ) ^ 2 := by
    change 3 * (d : ℝ) ^ 3 + 10 * (d : ℝ) ^ 2 + 7 * (d : ℝ) + 4 +
        16 * q * ((d : ℝ) - 1) ≤
      32 * ((delta : ℝ) + (d : ℝ) + 2) * (d : ℝ) ^ 2
    nlinarith [hbase, hqd]
  have hd320 : (d : ℝ) ≤ 320 * ((d : ℝ) - 1) := by
    have hdR4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have hdd : (d : ℝ) ^ 2 ≤ 320 * (d : ℝ) * ((d : ℝ) - 1) := by
    have h := mul_le_mul_of_nonneg_left hd320 (by positivity : 0 ≤ (d : ℝ))
    nlinarith
  have hTleA : T ≤ A := by
    have h1 := mul_le_mul_of_nonneg_left hdd hSnonneg
    have h2 : 32 * S * (d : ℝ) ^ 2 ≤ 10240 * S * b := by
      dsimp [b]
      nlinarith [h1]
    have hscaleR : 10240 * S ≤ (n : ℝ) := by
      change 10240 * ((delta : ℝ) + (d : ℝ) + 2) ≤ (n : ℝ)
      exact_mod_cast hscale
    have h3 := mul_le_mul_of_nonneg_right hscaleR (by
      dsimp [b]
      positivity : 0 ≤ b)
    rw [hAeq]
    change T ≤ (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1)
    nlinarith [hTbound, h2, h3]
  have hAnonneg : 0 ≤ A := by
    rw [hAeq]
    positivity
  have hnonneg : 0 ≤ 4 * q * b ^ 2 := by positivity
  change mckayWormaldDSwitching_reversePaperScaleBadError n d delta ≤ A ^ 2
  rw [herror_eq]
  have hAT : A * T ≤ A ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hTleA hAnonneg
    nlinarith
  nlinarith

/-- Under the same size conditions, and if `4δ < nd`, the lower bound
`mckayWormaldDSwitching_cleanReversePaperScaleEndpoint i` is nonnegative. -/
theorem mckayWormaldDSwitching_cleanReversePaperScaleEndpoint_nonneg_of_budget
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hd : 4 ≤ d) (hdelta : 0 < i.2.1.1)
    (hscale : 10240 * (i.2.1.1 + d + 2) ≤ n)
    (hres : 4 * i.2.1.1 < n * d) :
    0 ≤ mckayWormaldDSwitching_cleanReversePaperScaleEndpoint i := by
  have herror :=
    mckayWormaldDSwitching_reversePaperScaleBadError_le_m2_sq_of_budget
      hd hdelta hscale
  have hnum :
      0 ≤ ((n * d * (d - 1) : ℕ) : ℝ) ^ 2 -
        mckayWormaldDSwitching_reversePaperScaleBadError n d i.2.1.1 := by
    exact sub_nonneg.mpr herror
  have hdeltaR : (0 : ℝ) < (i.2.1.1 : ℝ) := by
    exact_mod_cast hdelta
  have hresR' : (4 * (i.2.1.1 : ℝ)) < ((n * d : ℕ) : ℝ) := by
    exact_mod_cast hres
  have hresR : (0 : ℝ) <
      ((n * d : ℕ) : ℝ) - 4 * (i.2.1.1 : ℝ) := by
    linarith
  have hden : (0 : ℝ) <
      4 * (i.2.1.1 : ℝ) *
        (((n * d : ℕ) : ℝ) - 4 * (i.2.1.1 : ℝ)) ^ 2 := by
    positivity
  unfold mckayWormaldDSwitching_cleanReversePaperScaleEndpoint
  dsimp only
  exact div_nonneg hnum (le_of_lt hden)

/-- The lower adjacent-class ratio step of McKay--Wormald Lemma 4.4: for a class `i` with no
loops, no triple links and `δ > 0` double links, `|C_i| / |C_{i'}|` is at least
`mckayWormaldDSwitching_cleanReversePaperScaleEndpoint i`, where `i'` has `δ - 1` double links.
The explicit error term is kept. -/
theorem mckayWormaldDSwitching_cleanAdjacentClass_ratio_ge_paperScale
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hn : 0 < n) (hd : 3 ≤ d)
    (hi : 0 < i.2.1.1)
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0)
    (hpred : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)))
    (hforward : 0 < 4 * i.2.1.1 *
      (n * d - 4 * i.2.1.1) ^ 2)
    (hres : 4 * i.2.1.1 < n * d) :
    mckayWormaldDSwitching_cleanReversePaperScaleEndpoint i ≤
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexDoublePred i)) : ℝ) := by
  let C : ℕ := Fintype.card
    (mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i))
  let V : ℕ :=
    ∑ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexDoublePred i),
      Fintype.card {x : mckayWormaldDSwitchingLabel n d //
        mckayWormaldDSwitchingReversePredicate q.1.1 x}
  let F : ℕ :=
    ∑ p : mckayWormaldConfigurationClass i,
      Fintype.card {x : mckayWormaldDSwitchingLabel n d //
        mckayWormaldDSwitchingForwardPredicate p.1.1 x}
  let M2N : ℕ := n * d * (d - 1)
  let U : ℕ := 4 * i.2.1.1 * (n * d - 4 * i.2.1.1) ^ 2
  let B : ℝ :=
    mckayWormaldDSwitching_reversePaperScaleBadError n d i.2.1.1
  dsimp only [mckayWormaldDSwitching_cleanReversePaperScaleEndpoint]
  change (((M2N : ℝ) ^ 2 - B) /
      (4 * (i.2.1.1 : ℝ) *
        (((n * d : ℕ) : ℝ) - 4 * (i.2.1.1 : ℝ)) ^ 2)) ≤
    (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
      (C : ℝ)
  have hreverse :=
    mckayWormaldDSwitching_reverseAverage_count_bracket_paperScale
      i hn hd hloop htriple
  have hreverse' :
      (C : ℝ) * ((M2N ^ 2 : ℕ) : ℝ) - (C : ℝ) * B ≤ (V : ℝ) := by
    simp only [B]
    unfold mckayWormaldDSwitching_reversePaperScaleBadError
    exact hreverse.1
  have hclass := mckayWormaldDSwitching_classFiber_card_eq_sum i hi
  have hclassR : (V : ℝ) = (F : ℝ) := by
    exact_mod_cast hclass.symm
  have hforward' :=
    mckayWormaldDSwitching_forwardClassFiber_card_le_initialChoices
      i htriple
  have hforward'' : F ≤
      Fintype.card (mckayWormaldConfigurationClass i) * U := by
    change
      (∑ p : mckayWormaldConfigurationClass i,
        Fintype.card {x : mckayWormaldDSwitchingLabel n d //
          mckayWormaldDSwitchingForwardPredicate p.1.1 x}) ≤
        Fintype.card (mckayWormaldConfigurationClass i) *
          (4 * i.2.1.1 * (n * d - 4 * i.2.1.1) ^ 2)
    rw [hloop] at hforward'
    simpa only [Nat.mul_zero, Nat.sub_zero] using hforward'
  have hpredR : (0 : ℝ) < (C : ℝ) := by
    exact_mod_cast hpred
  have hUeq : (U : ℝ) =
      4 * (i.2.1.1 : ℝ) *
        (((n * d : ℕ) : ℝ) - 4 * (i.2.1.1 : ℝ)) ^ 2 := by
    simp only [U]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hforwardR : (0 : ℝ) <
      4 * (i.2.1.1 : ℝ) *
        (((n * d : ℕ) : ℝ) - 4 * (i.2.1.1 : ℝ)) ^ 2 := by
    rw [← hUeq]
    exact_mod_cast hforward
  have hinc :
      (C : ℝ) * ((M2N : ℝ) ^ 2 - B) ≤
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          (4 * (i.2.1.1 : ℝ) *
            (((n * d : ℕ) : ℝ) - 4 * (i.2.1.1 : ℝ)) ^ 2) := by
    calc
      (C : ℝ) * ((M2N : ℝ) ^ 2 - B) =
          (C : ℝ) * (((M2N ^ 2 : ℕ) : ℝ) - B) := by
            norm_num only [Nat.cast_pow]
      _ = (C : ℝ) * ((M2N ^ 2 : ℕ) : ℝ) - (C : ℝ) * B := by
        ring
      _ ≤ (V : ℝ) := hreverse'
      _ = (F : ℝ) := hclassR
      _ ≤ (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          (U : ℝ) := by
        exact_mod_cast hforward''
      _ = _ := by rw [hUeq]
  apply (div_le_div_iff₀ hforwardR hpredR).2
  calc
    ((M2N : ℝ) ^ 2 - B) * (C : ℝ) =
        (C : ℝ) * ((M2N : ℝ) ^ 2 - B) := by ring
    _ ≤ (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
        (4 * (i.2.1.1 : ℝ) *
          (((n * d : ℕ) : ℝ) - 4 * (i.2.1.1 : ℝ)) ^ 2) := hinc

end
end
end Games.FeigeKilian
