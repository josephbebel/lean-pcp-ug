import UniqueGames.ConstantRegime.InfluenceList.Doob.MartingaleVariance
import UniqueGames.InfluenceList.MomentBounds

/-!
# Fourth-moment bounds for long-code Doob increments

This file proves the genuine one-coordinate fourth-moment estimate used in
the smoothed Doob/Lindeberg route.  The input is the finite q-ary fiber
`L4`/`L2` norm equivalence from `OneCoordinateMomentBounds`; the output is
stated directly for the left and right Doob increments over Rao's correlated
long-code pair law.
-/

namespace UniqueGames.ConstantRegime
open Probability

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

/-- Weighted averages commute with multiplying the integrand by a scalar. -/
theorem _root_.Probability.FiniteProbabilityMass.avg_const_mul
    {Ω : Type*} [Fintype Ω] (prob : FiniteProbabilityMass Ω)
    (c : ℝ) (f : Ω → ℝ) :
    prob.avg (fun ω : Ω => c * f ω) = c * prob.avg f := by
  unfold FiniteProbabilityMass.avg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro ω _hω
  ring

/--
Finite product-space `L²/L¹` profile estimate for nonnegative functions.

For a nonnegative profile on a finite uniform probability space, the second
moment is bounded by the size of the space times the square of the first
moment.  This is the product-space companion to the one-coordinate fiber
`L4/L2` estimate.
-/
theorem avg_sq_le_card_mul_avg_sq_of_nonneg
    {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (v : Ω → ℝ) (hv : ∀ x : Ω, 0 ≤ v x) :
    Probability.avg (fun x : Ω => v x ^ (2 : ℕ))
      ≤
    (Fintype.card Ω : ℝ) * (Probability.avg v) ^ (2 : ℕ) := by
  classical
  let S : ℝ := ∑ x : Ω, v x
  have hcard_pos_nat : 0 < Fintype.card Ω :=
    Fintype.card_pos_iff.mpr inferInstance
  have hcard_pos : (0 : ℝ) < Fintype.card Ω := by
    exact_mod_cast hcard_pos_nat
  have hpoint :
      ∀ x : Ω, v x ^ (2 : ℕ) ≤ v x * S := by
    intro x
    have hx_le_sum : v x ≤ S :=
      Finset.single_le_sum
        (fun y _hy => hv y)
        (Finset.mem_univ x)
    calc
      v x ^ (2 : ℕ) = v x * v x := by ring
      _ ≤ v x * S := mul_le_mul_of_nonneg_left hx_le_sum (hv x)
  have hsum :
      (∑ x : Ω, v x ^ (2 : ℕ)) ≤ ∑ x : Ω, v x * S :=
    Finset.sum_le_sum fun x _hx => hpoint x
  calc
    Probability.avg (fun x : Ω => v x ^ (2 : ℕ))
        =
      (∑ x : Ω, v x ^ (2 : ℕ)) /
        (Fintype.card Ω : ℝ) := by
        rfl
    _ ≤
      (∑ x : Ω, v x * S) / (Fintype.card Ω : ℝ) :=
        div_le_div_of_nonneg_right hsum (le_of_lt hcard_pos)
    _ =
      S * S / (Fintype.card Ω : ℝ) := by
        rw [Finset.sum_mul]
    _ =
      (Fintype.card Ω : ℝ) *
        (S / (Fintype.card Ω : ℝ)) ^ (2 : ℕ) := by
        field_simp [ne_of_gt hcard_pos]
    _ =
      (Fintype.card Ω : ℝ) * (Probability.avg v) ^ (2 : ℕ) := by
        rfl

/--
The fourth moment of the left Doob fiber increment is bounded by the alphabet
size times the `L²` mass of the left conditional-variance profile.

This is the coordinate-level hypercontractive/fourth-moment input that is
available without any product-space regularity hypothesis: after fixing the
base point, the active coordinate is a finite q-ary fiber.
-/
theorem longCodeDoobLeftFiberIncrementFourthMoment_le_q_mul_varianceSecondMoment
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (hk : k < R) (F : LongCodeRealFunc q R) :
    longCodeDoobLeftFiberIncrementFourthMoment
        (q := q) (R := R) ρ hρ k hk F
      ≤
    (q : ℝ) *
      longCodeDoobLeftFiberVarianceSecondMoment
        (q := q) (R := R) ρ hρ k hk F := by
  let prob := longCodeNoisePairMass (q := q) (R := R) ρ hρ
  let v : LongCodePoint q R × LongCodePoint q R → ℝ :=
    longCodeDoobLeftFiberVarianceOnPair (q := q) (R := R) k hk F
  have hpoint :
      ∀ xy : LongCodePoint q R × LongCodePoint q R,
        Probability.avg (fun a : LongCodeValue q =>
            |longCodeDoobFiberIncrement (q := q) (R := R) k hk F xy.1 a| ^
              (4 : ℕ))
          ≤
        (q : ℝ) * v xy ^ (2 : ℕ) := by
    intro xy
    have hfiber :=
      uniformFourthAbsMoment_le_card_mul_secondMoment_sq
        (Ω := LongCodeValue q)
        (fun a : LongCodeValue q =>
          longCodeDoobFiberIncrement (q := q) (R := R) k hk F xy.1 a)
    simpa [v, LongCodeValue, ZMod.card, longCodeDoobLeftFiberVarianceOnPair,
      longCodeDoobFiberVariance]
      using hfiber
  calc
    longCodeDoobLeftFiberIncrementFourthMoment
        (q := q) (R := R) ρ hρ k hk F
        ≤
      prob.avg (fun xy : LongCodePoint q R × LongCodePoint q R =>
        (q : ℝ) * v xy ^ (2 : ℕ)) := by
        unfold longCodeDoobLeftFiberIncrementFourthMoment
        exact prob.avg_le_of_pointwise hpoint
    _ =
      (q : ℝ) *
        longCodeDoobLeftFiberVarianceSecondMoment
          (q := q) (R := R) ρ hρ k hk F := by
        rw [prob.avg_const_mul]
        rfl

/--
The fourth moment of the right Doob fiber increment is bounded by the alphabet
size times the `L²` mass of the right conditional-variance profile.
-/
theorem longCodeDoobRightFiberIncrementFourthMoment_le_q_mul_varianceSecondMoment
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (hk : k < R) (G : LongCodeRealFunc q R) :
    longCodeDoobRightFiberIncrementFourthMoment
        (q := q) (R := R) ρ hρ k hk G
      ≤
    (q : ℝ) *
      longCodeDoobRightFiberVarianceSecondMoment
        (q := q) (R := R) ρ hρ k hk G := by
  let prob := longCodeNoisePairMass (q := q) (R := R) ρ hρ
  let v : LongCodePoint q R × LongCodePoint q R → ℝ :=
    longCodeDoobRightFiberVarianceOnPair (q := q) (R := R) k hk G
  have hpoint :
      ∀ xy : LongCodePoint q R × LongCodePoint q R,
        Probability.avg (fun a : LongCodeValue q =>
            |longCodeDoobFiberIncrement (q := q) (R := R) k hk G xy.2 a| ^
              (4 : ℕ))
          ≤
        (q : ℝ) * v xy ^ (2 : ℕ) := by
    intro xy
    have hfiber :=
      uniformFourthAbsMoment_le_card_mul_secondMoment_sq
        (Ω := LongCodeValue q)
        (fun a : LongCodeValue q =>
          longCodeDoobFiberIncrement (q := q) (R := R) k hk G xy.2 a)
    simpa [v, LongCodeValue, ZMod.card, longCodeDoobRightFiberVarianceOnPair,
      longCodeDoobFiberVariance]
      using hfiber
  calc
    longCodeDoobRightFiberIncrementFourthMoment
        (q := q) (R := R) ρ hρ k hk G
        ≤
      prob.avg (fun xy : LongCodePoint q R × LongCodePoint q R =>
        (q : ℝ) * v xy ^ (2 : ℕ)) := by
        unfold longCodeDoobRightFiberIncrementFourthMoment
        exact prob.avg_le_of_pointwise hpoint
    _ =
      (q : ℝ) *
        longCodeDoobRightFiberVarianceSecondMoment
          (q := q) (R := R) ρ hρ k hk G := by
        rw [prob.avg_const_mul]
        rfl

/--
The `L²` mass of the left conditional-variance profile is controlled by its
mean with the finite product-space constant `|LongCodePoint q R|`.
-/
theorem longCodeDoobLeftFiberVarianceSecondMoment_le_cardPoint_mul_varianceAvg_sq
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (hk : k < R) (F : LongCodeRealFunc q R) :
    longCodeDoobLeftFiberVarianceSecondMoment
        (q := q) (R := R) ρ hρ k hk F
      ≤
    (Fintype.card (LongCodePoint q R) : ℝ) *
      (longCodeDoobLeftFiberVarianceAvg
        (q := q) (R := R) ρ hρ k hk F) ^ (2 : ℕ) := by
  let v : LongCodeRealFunc q R :=
    fun x : LongCodePoint q R =>
      longCodeDoobFiberVariance (q := q) (R := R) k hk F x
  have hv_nonneg : ∀ x : LongCodePoint q R, 0 ≤ v x := by
    intro x
    exact Probability.avg_nonneg fun a : LongCodeValue q =>
      sq_nonneg
        (longCodeDoobFiberIncrement (q := q) (R := R) k hk F x a)
  have hsecond :
      longCodeDoobLeftFiberVarianceSecondMoment
          (q := q) (R := R) ρ hρ k hk F
        =
      Probability.avg (fun x : LongCodePoint q R => v x ^ (2 : ℕ)) := by
    calc
      longCodeDoobLeftFiberVarianceSecondMoment
          (q := q) (R := R) ρ hρ k hk F
          =
        (longCodeNoisePairMass (q := q) (R := R) ρ hρ).leftSecondMoment v := by
          rfl
      _ =
        longCodeMean (fun x : LongCodePoint q R => v x ^ (2 : ℕ)) :=
          longCodeNoisePairMass_leftSecondMoment_eq_mean_sq
            (q := q) (R := R) hρ v
      _ =
        Probability.avg (fun x : LongCodePoint q R => v x ^ (2 : ℕ)) := by
          rfl
  have havg :
      longCodeDoobLeftFiberVarianceAvg
          (q := q) (R := R) ρ hρ k hk F
        =
      Probability.avg v := by
    simpa [v] using
      longCodeDoobLeftFiberVarianceAvg_eq_uniform
        (q := q) (R := R) hρ k hk F
  rw [hsecond, havg]
  exact avg_sq_le_card_mul_avg_sq_of_nonneg v hv_nonneg

/--
The `L²` mass of the right conditional-variance profile is controlled by its
mean with the finite product-space constant `|LongCodePoint q R|`.
-/
theorem longCodeDoobRightFiberVarianceSecondMoment_le_cardPoint_mul_varianceAvg_sq
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (hk : k < R) (G : LongCodeRealFunc q R) :
    longCodeDoobRightFiberVarianceSecondMoment
        (q := q) (R := R) ρ hρ k hk G
      ≤
    (Fintype.card (LongCodePoint q R) : ℝ) *
      (longCodeDoobRightFiberVarianceAvg
        (q := q) (R := R) ρ hρ k hk G) ^ (2 : ℕ) := by
  let v : LongCodeRealFunc q R :=
    fun y : LongCodePoint q R =>
      longCodeDoobFiberVariance (q := q) (R := R) k hk G y
  have hv_nonneg : ∀ y : LongCodePoint q R, 0 ≤ v y := by
    intro y
    exact Probability.avg_nonneg fun a : LongCodeValue q =>
      sq_nonneg
        (longCodeDoobFiberIncrement (q := q) (R := R) k hk G y a)
  have hsecond :
      longCodeDoobRightFiberVarianceSecondMoment
          (q := q) (R := R) ρ hρ k hk G
        =
      Probability.avg (fun y : LongCodePoint q R => v y ^ (2 : ℕ)) := by
    calc
      longCodeDoobRightFiberVarianceSecondMoment
          (q := q) (R := R) ρ hρ k hk G
          =
        (longCodeNoisePairMass (q := q) (R := R) ρ hρ).rightSecondMoment v := by
          rfl
      _ =
        longCodeMean (fun y : LongCodePoint q R => v y ^ (2 : ℕ)) :=
          longCodeNoisePairMass_rightSecondMoment_eq_mean_sq
            (q := q) (R := R) hρ v
      _ =
        Probability.avg (fun y : LongCodePoint q R => v y ^ (2 : ℕ)) := by
          rfl
  have havg :
      longCodeDoobRightFiberVarianceAvg
          (q := q) (R := R) ρ hρ k hk G
        =
      Probability.avg v := by
    simpa [v] using
      longCodeDoobRightFiberVarianceAvg_eq_uniform
        (q := q) (R := R) hρ k hk G
  rw [hsecond, havg]
  exact avg_sq_le_card_mul_avg_sq_of_nonneg v hv_nonneg

/--
Totalized left profile version, matching the `OfNat` profile used by the
tail-profile tensorization API.
-/
theorem longCodeDoobLeftFiberVarianceSecondMoment_le_cardPoint_mul_varianceAvgOfNat_sq
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (hk : k < R) (F : LongCodeRealFunc q R) :
    longCodeDoobLeftFiberVarianceSecondMoment
        (q := q) (R := R) ρ hρ k hk F
      ≤
    (Fintype.card (LongCodePoint q R) : ℝ) *
      (longCodeDoobLeftFiberVarianceAvgOfNat
        (q := q) (R := R) ρ hρ F k) ^ (2 : ℕ) := by
  simpa [longCodeDoobLeftFiberVarianceAvgOfNat, hk] using
    longCodeDoobLeftFiberVarianceSecondMoment_le_cardPoint_mul_varianceAvg_sq
      (q := q) (R := R) hρ k hk F

/--
Totalized right profile version, matching the `OfNat` profile used by the
tail-profile tensorization API.
-/
theorem longCodeDoobRightFiberVarianceSecondMoment_le_cardPoint_mul_varianceAvgOfNat_sq
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (hk : k < R) (G : LongCodeRealFunc q R) :
    longCodeDoobRightFiberVarianceSecondMoment
        (q := q) (R := R) ρ hρ k hk G
      ≤
    (Fintype.card (LongCodePoint q R) : ℝ) *
      (longCodeDoobRightFiberVarianceAvgOfNat
        (q := q) (R := R) ρ hρ G k) ^ (2 : ℕ) := by
  simpa [longCodeDoobRightFiberVarianceAvgOfNat, hk] using
    longCodeDoobRightFiberVarianceSecondMoment_le_cardPoint_mul_varianceAvg_sq
      (q := q) (R := R) hρ k hk G

/--
Product-space variance-profile estimate with any explicit constant dominating
`|LongCodePoint q R|`.
-/
theorem longCodeDoobLeftFiberVarianceSecondMoment_le_H_mul_varianceAvgOfNat_sq
    {q R : ℕ} [NeZero q] {ρ H : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hH : (Fintype.card (LongCodePoint q R) : ℝ) ≤ H)
    (k : ℕ) (hk : k < R) (F : LongCodeRealFunc q R) :
    longCodeDoobLeftFiberVarianceSecondMoment
        (q := q) (R := R) ρ hρ k hk F
      ≤
    H *
      (longCodeDoobLeftFiberVarianceAvgOfNat
        (q := q) (R := R) ρ hρ F k) ^ (2 : ℕ) := by
  have hbase :=
    longCodeDoobLeftFiberVarianceSecondMoment_le_cardPoint_mul_varianceAvgOfNat_sq
      (q := q) (R := R) hρ k hk F
  exact hbase.trans
    (mul_le_mul_of_nonneg_right hH
      (sq_nonneg
        (longCodeDoobLeftFiberVarianceAvgOfNat
          (q := q) (R := R) ρ hρ F k)))

/--
Product-space variance-profile estimate with any explicit constant dominating
`|LongCodePoint q R|`.
-/
theorem longCodeDoobRightFiberVarianceSecondMoment_le_H_mul_varianceAvgOfNat_sq
    {q R : ℕ} [NeZero q] {ρ H : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hH : (Fintype.card (LongCodePoint q R) : ℝ) ≤ H)
    (k : ℕ) (hk : k < R) (G : LongCodeRealFunc q R) :
    longCodeDoobRightFiberVarianceSecondMoment
        (q := q) (R := R) ρ hρ k hk G
      ≤
    H *
      (longCodeDoobRightFiberVarianceAvgOfNat
        (q := q) (R := R) ρ hρ G k) ^ (2 : ℕ) := by
  have hbase :=
    longCodeDoobRightFiberVarianceSecondMoment_le_cardPoint_mul_varianceAvgOfNat_sq
      (q := q) (R := R) hρ k hk G
  exact hbase.trans
    (mul_le_mul_of_nonneg_right hH
      (sq_nonneg
        (longCodeDoobRightFiberVarianceAvgOfNat
          (q := q) (R := R) ρ hρ G k)))

/--
Combined left fourth-moment profile estimate with explicit finite
product-space constant.
-/
theorem longCodeDoobLeftFiberIncrementFourthMoment_le_q_cardPoint_mul_varianceAvgOfNat_sq
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (hk : k < R) (F : LongCodeRealFunc q R) :
    longCodeDoobLeftFiberIncrementFourthMoment
        (q := q) (R := R) ρ hρ k hk F
      ≤
    ((q : ℝ) * (Fintype.card (LongCodePoint q R) : ℝ)) *
      (longCodeDoobLeftFiberVarianceAvgOfNat
        (q := q) (R := R) ρ hρ F k) ^ (2 : ℕ) := by
  have hq_nonneg : 0 ≤ (q : ℝ) := by positivity
  calc
    longCodeDoobLeftFiberIncrementFourthMoment
        (q := q) (R := R) ρ hρ k hk F
        ≤
      (q : ℝ) *
        longCodeDoobLeftFiberVarianceSecondMoment
          (q := q) (R := R) ρ hρ k hk F :=
        longCodeDoobLeftFiberIncrementFourthMoment_le_q_mul_varianceSecondMoment
          (q := q) (R := R) hρ k hk F
    _ ≤
      (q : ℝ) *
        ((Fintype.card (LongCodePoint q R) : ℝ) *
          (longCodeDoobLeftFiberVarianceAvgOfNat
            (q := q) (R := R) ρ hρ F k) ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_left
          (longCodeDoobLeftFiberVarianceSecondMoment_le_cardPoint_mul_varianceAvgOfNat_sq
            (q := q) (R := R) hρ k hk F)
          hq_nonneg
    _ =
      ((q : ℝ) * (Fintype.card (LongCodePoint q R) : ℝ)) *
        (longCodeDoobLeftFiberVarianceAvgOfNat
          (q := q) (R := R) ρ hρ F k) ^ (2 : ℕ) := by
        ring

/--
Combined left fourth-moment profile estimate with any constant dominating
`q * |LongCodePoint q R|`.
-/
theorem longCodeDoobLeftFiberIncrementFourthMoment_le_H_mul_varianceAvgOfNat_sq
    {q R : ℕ} [NeZero q] {ρ H : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hH : ((q : ℝ) * (Fintype.card (LongCodePoint q R) : ℝ)) ≤ H)
    (k : ℕ) (hk : k < R) (F : LongCodeRealFunc q R) :
    longCodeDoobLeftFiberIncrementFourthMoment
        (q := q) (R := R) ρ hρ k hk F
      ≤
    H *
      (longCodeDoobLeftFiberVarianceAvgOfNat
        (q := q) (R := R) ρ hρ F k) ^ (2 : ℕ) := by
  have hbase :=
    longCodeDoobLeftFiberIncrementFourthMoment_le_q_cardPoint_mul_varianceAvgOfNat_sq
      (q := q) (R := R) hρ k hk F
  exact hbase.trans
    (mul_le_mul_of_nonneg_right hH
      (sq_nonneg
        (longCodeDoobLeftFiberVarianceAvgOfNat
          (q := q) (R := R) ρ hρ F k)))

/--
Combined right fourth-moment profile estimate with explicit finite
product-space constant.
-/
theorem longCodeDoobRightFiberIncrementFourthMoment_le_q_cardPoint_mul_varianceAvgOfNat_sq
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (k : ℕ) (hk : k < R) (G : LongCodeRealFunc q R) :
    longCodeDoobRightFiberIncrementFourthMoment
        (q := q) (R := R) ρ hρ k hk G
      ≤
    ((q : ℝ) * (Fintype.card (LongCodePoint q R) : ℝ)) *
      (longCodeDoobRightFiberVarianceAvgOfNat
        (q := q) (R := R) ρ hρ G k) ^ (2 : ℕ) := by
  have hq_nonneg : 0 ≤ (q : ℝ) := by positivity
  calc
    longCodeDoobRightFiberIncrementFourthMoment
        (q := q) (R := R) ρ hρ k hk G
        ≤
      (q : ℝ) *
        longCodeDoobRightFiberVarianceSecondMoment
          (q := q) (R := R) ρ hρ k hk G :=
        longCodeDoobRightFiberIncrementFourthMoment_le_q_mul_varianceSecondMoment
          (q := q) (R := R) hρ k hk G
    _ ≤
      (q : ℝ) *
        ((Fintype.card (LongCodePoint q R) : ℝ) *
          (longCodeDoobRightFiberVarianceAvgOfNat
            (q := q) (R := R) ρ hρ G k) ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_left
          (longCodeDoobRightFiberVarianceSecondMoment_le_cardPoint_mul_varianceAvgOfNat_sq
            (q := q) (R := R) hρ k hk G)
          hq_nonneg
    _ =
      ((q : ℝ) * (Fintype.card (LongCodePoint q R) : ℝ)) *
        (longCodeDoobRightFiberVarianceAvgOfNat
          (q := q) (R := R) ρ hρ G k) ^ (2 : ℕ) := by
        ring

/--
Combined right fourth-moment profile estimate with any constant dominating
`q * |LongCodePoint q R|`.
-/
theorem longCodeDoobRightFiberIncrementFourthMoment_le_H_mul_varianceAvgOfNat_sq
    {q R : ℕ} [NeZero q] {ρ H : ℝ} (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hH : ((q : ℝ) * (Fintype.card (LongCodePoint q R) : ℝ)) ≤ H)
    (k : ℕ) (hk : k < R) (G : LongCodeRealFunc q R) :
    longCodeDoobRightFiberIncrementFourthMoment
        (q := q) (R := R) ρ hρ k hk G
      ≤
    H *
      (longCodeDoobRightFiberVarianceAvgOfNat
        (q := q) (R := R) ρ hρ G k) ^ (2 : ℕ) := by
  have hbase :=
    longCodeDoobRightFiberIncrementFourthMoment_le_q_cardPoint_mul_varianceAvgOfNat_sq
      (q := q) (R := R) hρ k hk G
  exact hbase.trans
    (mul_le_mul_of_nonneg_right hH
      (sq_nonneg
        (longCodeDoobRightFiberVarianceAvgOfNat
          (q := q) (R := R) ρ hρ G k)))

end

end UniqueGames.ConstantRegime
