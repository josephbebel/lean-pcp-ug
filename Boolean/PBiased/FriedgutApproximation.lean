import Boolean.PBiased.RussoMargulis
import Boolean.Cube.Parseval
import Mathlib.Tactic

/-!
# Fourier-energy estimates for Friedgut's junta theorem on the p-biased cube

The Fourier-energy, noise-operator and low-degree-tail estimates used in the p-biased version of
Friedgut's junta theorem: the level-weighted Fourier mass of a family equals
`q(1-q)` times its average sensitivity, the p-biased noise operator `T_ρ` and its `L²` error,
and the projection of a function onto the characters supported inside a coordinate set `J`,
rounded at threshold `1/2` to a family that depends only on `J`. The approximation theorems built
from these are `exists_pBiasedFriedgutThresholdJunta` and `exists_pBiasedFriedgutJunta` in
`Boolean.PBiased.LowDegreeInfluence`.
-/

open scoped BigOperators symmDiff
open BigOperators Finset

namespace Boolean
namespace FriedgutApproximation

open RussoMargulis
open Gaussian
open Boolean.MultilinearPoly

/-- The level-weighted Fourier mass `∑_S |S| f̂(S)²` of the indicator of a family `F` equals
`q(1-q)` times the `q`-biased average sensitivity of `F`. -/
lemma weightedCubeFourierMass_eq_bias_mul_sensitivity
    {n : ℕ} (q : ℝ) (F : Finset (Boolean.BooleanCube n))
    (hq0 : 0 < q) (hq1 : q < 1) :
    (∑ S : Finset (Fin n), (S.card : ℝ) *
        (cubeFourierCoeff n q (familyIndicator F) S) ^ 2) =
      q * (1 - q) * averageSensitivity n q F := by
  classical
  have hboundary (i : Fin n) :
      coordinateInfluence n q F i =
        cubeL2Sq n q (discreteDerivativeBool (familyIndicator F) i) := by
    unfold coordinateInfluence cubeL2Sq
    apply Finset.sum_congr rfl
    intro x _
    have hderiv :
        (discreteDerivativeBool (familyIndicator F) i x) ^ 2 =
          if exactlyOneMembership F x (Boolean.flipCoord i x) then (1 : ℝ) else 0 := by
      by_cases hxi : x i
      · have htrue : Function.update x i true = x := by
          funext j
          by_cases hji : j = i
          · subst j
            simp [hxi]
          · simp [Function.update_of_ne hji]
        have hfalse : Function.update x i false = Boolean.flipCoord i x := by
          simp [Boolean.flipCoord, hxi]
        by_cases hxF : x ∈ F <;>
          by_cases hflipF : Boolean.flipCoord i x ∈ F <;>
            simp [discreteDerivativeBool, familyIndicator, exactlyOneMembership,
              htrue, hfalse, hxF, hflipF]
      · have hfalse : Function.update x i false = x := by
          funext j
          by_cases hji : j = i
          · subst j
            simp [hxi]
          · simp [Function.update_of_ne hji]
        have htrue : Function.update x i true = Boolean.flipCoord i x := by
          simp [Boolean.flipCoord, hxi]
        by_cases hxF : x ∈ F <;>
          by_cases hflipF : Boolean.flipCoord i x ∈ F <;>
            simp [discreteDerivativeBool, familyIndicator, exactlyOneMembership,
              htrue, hfalse, hxF, hflipF]
    rw [hderiv]
    split_ifs <;> simp [Boolean.MultilinearPoly.cubeWeight]
  have hcoord (i : Fin n) :
      coordinateInfluence n q F i =
        cubeInfluenceBool n q (familyIndicator F) i := by
    exact (hboundary i).trans
      (cubeL2Sq_discreteDerivativeBool_eq_cubeInfluenceBool n q hq0 hq1
        (familyIndicator F) i)
  have hswap :
      (∑ i : Fin n, ∑ S : Finset (Fin n),
        if i ∈ S then (cubeFourierCoeff n q (familyIndicator F) S) ^ 2 else 0) =
        ∑ S : Finset (Fin n), (S.card : ℝ) *
          (cubeFourierCoeff n q (familyIndicator F) S) ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    calc
      (∑ i : Fin n,
          if i ∈ S then (cubeFourierCoeff n q (familyIndicator F) S) ^ 2 else 0) =
          (∑ i : Fin n, if i ∈ S then (1 : ℝ) else 0) *
            (cubeFourierCoeff n q (familyIndicator F) S) ^ 2 := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> ring
      _ = (S.card : ℝ) *
          (cubeFourierCoeff n q (familyIndicator F) S) ^ 2 := by
        simp
  have hcube :
      (∑ i : Fin n, cubeInfluenceBool n q (familyIndicator F) i) =
        (1 / (q * (1 - q))) *
          (∑ i : Fin n, ∑ S : Finset (Fin n),
            if i ∈ S then (cubeFourierCoeff n q (familyIndicator F) S) ^ 2
            else 0) := by
    unfold cubeInfluenceBool
    rw [← Finset.mul_sum]
  calc
    (∑ S : Finset (Fin n), (S.card : ℝ) *
        (cubeFourierCoeff n q (familyIndicator F) S) ^ 2) =
        q * (1 - q) *
          (∑ i : Fin n, cubeInfluenceBool n q (familyIndicator F) i) := by
      rw [hcube, hswap]
      rw [div_eq_mul_inv]
      have hpq_ne : q * (1 - q) ≠ 0 :=
        ne_of_gt (mul_pos hq0 (sub_pos.mpr hq1))
      have hcancel : q * (1 - q) * (q * (1 - q))⁻¹ = 1 :=
        mul_inv_cancel₀ hpq_ne
      calc
        (∑ S : Finset (Fin n), (S.card : ℝ) *
            (cubeFourierCoeff n q (familyIndicator F) S) ^ 2) =
            1 * (∑ S : Finset (Fin n), (S.card : ℝ) *
              (cubeFourierCoeff n q (familyIndicator F) S) ^ 2) := by
          rw [one_mul]
        _ = (q * (1 - q) * (q * (1 - q))⁻¹) *
            (∑ S : Finset (Fin n), (S.card : ℝ) *
              (cubeFourierCoeff n q (familyIndicator F) S) ^ 2) := by
          rw [hcancel]
        _ = q * (1 - q) *
            (1 * (q * (1 - q))⁻¹ *
              (∑ S : Finset (Fin n), (S.card : ℝ) *
                (cubeFourierCoeff n q (familyIndicator F) S) ^ 2)) := by
          rw [one_mul, mul_assoc]
    _ = q * (1 - q) * averageSensitivity n q F := by
      have hsumcoord :
          (∑ i : Fin n, cubeInfluenceBool n q (familyIndicator F) i) =
            averageSensitivity n q F := by
        unfold averageSensitivity
        apply Finset.sum_congr rfl
        intro i _
        exact (hcoord i).symm
      rw [hsumcoord]

/-- The Fourier mass of `1_F` above level `d` is at most `q(1-q) · as_q(F) / d`, where `as_q` is
the `q`-biased average sensitivity. -/
lemma highDegreeCubeFourierMass_le_weightedCubeFourierMass_div
    {n : ℕ} (q : ℝ) (F : Finset (Boolean.BooleanCube n)) (d : ℕ)
    (hq0 : 0 < q) (hq1 : q < 1) (hd : 0 < d) :
    (∑ S : Finset (Fin n),
        if d < S.card then
          (cubeFourierCoeff n q (familyIndicator F) S) ^ 2
        else 0) ≤
      q * (1 - q) * averageSensitivity n q F / (d : ℝ) := by
  have hweighted :
      (∑ S : Finset (Fin n),
          if d < S.card then
            (cubeFourierCoeff n q (familyIndicator F) S) ^ 2
          else 0) * (d : ℝ) ≤
        ∑ S : Finset (Fin n), (S.card : ℝ) *
          (cubeFourierCoeff n q (familyIndicator F) S) ^ 2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro S _
    by_cases hdegree : d < S.card
    · rw [ite_eq_left hdegree]
      have hcast : (d : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast Nat.le_of_lt hdegree
      simpa [mul_comm] using
        (mul_le_mul_of_nonneg_left hcast
          (sq_nonneg (cubeFourierCoeff n q (familyIndicator F) S)))
    · simp [hdegree]
      positivity
  have hden : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast hd
  apply (le_div_iff₀ hden).2
  calc
    (∑ S : Finset (Fin n),
        if d < S.card then
          (cubeFourierCoeff n q (familyIndicator F) S) ^ 2
        else 0) * (d : ℝ) ≤
        ∑ S : Finset (Fin n), (S.card : ℝ) *
          (cubeFourierCoeff n q (familyIndicator F) S) ^ 2 := hweighted
    _ = q * (1 - q) * averageSensitivity n q F :=
      weightedCubeFourierMass_eq_bias_mul_sensitivity q F hq0 hq1

/-- The `q`-biased noise operator `T_ρ`, which multiplies the Fourier coefficient on `S` by
`ρ^|S|`. -/
noncomputable def biasedNoiseOperator (n : ℕ) (q ρ : ℝ)
    (f : (Fin n → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  fun x => ∑ S : Finset (Fin n),
    ρ ^ S.card * cubeFourierCoeff n q f S * cubeCharacter n q S x

lemma cubeFourierCoeff_biasedNoiseOperator
    {n : ℕ} (q ρ : ℝ) (f : (Fin n → Bool) → ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (S : Finset (Fin n)) :
    cubeFourierCoeff n q (biasedNoiseOperator n q ρ f) S =
      ρ ^ S.card * cubeFourierCoeff n q f S := by
  unfold biasedNoiseOperator
  simpa using
    (cubeFourierCoeff_sum_cubeCharacter n q hq0 hq1
      (Finset.univ : Finset (Finset (Fin n)))
      (fun T => ρ ^ T.card * cubeFourierCoeff n q f T) S)

lemma cubeL2Sq_sub_biasedNoiseOperator_eq
    {n : ℕ} (q ρ : ℝ) (f : (Fin n → Bool) → ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) :
    cubeL2Sq n q (fun x => f x - biasedNoiseOperator n q ρ f x) =
      ∑ S : Finset (Fin n),
        (cubeFourierCoeff n q f S -
          ρ ^ S.card * cubeFourierCoeff n q f S) ^ 2 := by
  rw [cubeL2Sq_eq_sum_cubeFourierCoeff_sq n q hq0 hq1]
  apply Finset.sum_congr rfl
  intro S _
  rw [cubeFourierCoeff_sub,
    cubeFourierCoeff_biasedNoiseOperator q ρ f hq0 hq1 S]

/-- For `0 ≤ ρ ≤ 1`, the squared `L²` distance from `1_F` to `T_ρ 1_F` is at most
`(1 - ρ) q(1-q) as_q(F)`. -/
lemma biasedNoiseOperator_family_error_le
    {n : ℕ} (q ρ : ℝ) (F : Finset (Boolean.BooleanCube n))
    (hq0 : 0 < q) (hq1 : q < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    cubeL2Sq n q
        (fun x => familyIndicator F x -
          biasedNoiseOperator n q ρ (familyIndicator F) x) ≤
      (1 - ρ) * q * (1 - q) * averageSensitivity n q F := by
  have hpow_bound : ∀ k : ℕ, 1 - ρ ^ k ≤ (k : ℝ) * (1 - ρ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hpow_nonneg : 0 ≤ ρ ^ k := pow_nonneg hρ0 k
        have hpow_le_one : ρ ^ k ≤ 1 := pow_le_one₀ hρ0 hρ1
        have hstep :
            1 - ρ ^ (Nat.succ k) =
              (1 - ρ ^ k) + ρ ^ k * (1 - ρ) := by
          rw [pow_succ]
          ring
        calc
          1 - ρ ^ (Nat.succ k) =
              (1 - ρ ^ k) + ρ ^ k * (1 - ρ) := hstep
          _ ≤ (k : ℝ) * (1 - ρ) + ρ ^ k * (1 - ρ) :=
            add_le_add_left ih _
          _ ≤ (k : ℝ) * (1 - ρ) + 1 * (1 - ρ) := by
            exact add_le_add_right
              (mul_le_mul_of_nonneg_right hpow_le_one (sub_nonneg.mpr hρ1)) _
          _ = (Nat.succ k : ℝ) * (1 - ρ) := by
            push_cast
            ring
  rw [cubeL2Sq_sub_biasedNoiseOperator_eq q ρ
    (familyIndicator F) hq0 hq1]
  calc
    (∑ S : Finset (Fin n),
        (cubeFourierCoeff n q (familyIndicator F) S -
          ρ ^ S.card * cubeFourierCoeff n q (familyIndicator F) S) ^ 2) =
        ∑ S : Finset (Fin n),
          (1 - ρ ^ S.card) ^ 2 *
            (cubeFourierCoeff n q (familyIndicator F) S) ^ 2 := by
      apply Finset.sum_congr rfl
      intro S _
      ring
    _ ≤ ∑ S : Finset (Fin n),
        ((1 - ρ) * (S.card : ℝ)) *
          (cubeFourierCoeff n q (familyIndicator F) S) ^ 2 := by
      apply Finset.sum_le_sum
      intro S _
      have hpow_le_one : ρ ^ S.card ≤ 1 := pow_le_one₀ hρ0 hρ1
      have hdiff_nonneg : 0 ≤ 1 - ρ ^ S.card :=
        sub_nonneg.mpr hpow_le_one
      have hdiff_le_one : 1 - ρ ^ S.card ≤ 1 :=
        sub_le_self 1 (pow_nonneg hρ0 S.card)
      have hsq_le :
          (1 - ρ ^ S.card) ^ 2 ≤
            (1 - ρ) * (S.card : ℝ) := by
        calc
          (1 - ρ ^ S.card) ^ 2 =
              (1 - ρ ^ S.card) * (1 - ρ ^ S.card) := by ring
          _ ≤ 1 * (1 - ρ ^ S.card) := by
            exact mul_le_mul_of_nonneg_right
              hdiff_le_one hdiff_nonneg
          _ = 1 - ρ ^ S.card := one_mul _
          _ ≤ (S.card : ℝ) * (1 - ρ) := hpow_bound S.card
          _ = (1 - ρ) * (S.card : ℝ) := by ring
      exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
    _ = (1 - ρ) *
        (∑ S : Finset (Fin n), (S.card : ℝ) *
          (cubeFourierCoeff n q (familyIndicator F) S) ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S _
      ring
    _ = (1 - ρ) * q * (1 - q) * averageSensitivity n q F := by
      rw [weightedCubeFourierMass_eq_bias_mul_sensitivity q F hq0 hq1]
      ring

/-- p-biased coordinate influence does not increase under noise. -/
lemma cubeInfluenceBool_biasedNoiseOperator_le
    {n : ℕ} (q ρ : ℝ) (f : (Fin n → Bool) → ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (i : Fin n) :
    cubeInfluenceBool n q (biasedNoiseOperator n q ρ f) i ≤
      cubeInfluenceBool n q f i := by
  have hsum :
      (∑ S : Finset (Fin n),
        if i ∈ S then
          (ρ ^ S.card * cubeFourierCoeff n q f S) ^ 2
        else 0) ≤
        ∑ S : Finset (Fin n),
          if i ∈ S then (cubeFourierCoeff n q f S) ^ 2 else 0 := by
    apply Finset.sum_le_sum
    intro S hS
    split_ifs with hiS
    · have hρpow_nonneg : 0 ≤ ρ ^ S.card := pow_nonneg hρ0 S.card
      have hρpow_le_one : ρ ^ S.card ≤ 1 := pow_le_one₀ hρ0 hρ1
      have hfactor : (ρ ^ S.card) ^ 2 ≤ (1 : ℝ) := by
        nlinarith [mul_nonneg hρpow_nonneg
          (sub_nonneg.mpr hρpow_le_one)]
      calc
        (ρ ^ S.card * cubeFourierCoeff n q f S) ^ 2 =
            (ρ ^ S.card) ^ 2 * (cubeFourierCoeff n q f S) ^ 2 := by
              ring
        _ ≤ 1 * (cubeFourierCoeff n q f S) ^ 2 := by
          exact mul_le_mul_of_nonneg_right hfactor
            (sq_nonneg (cubeFourierCoeff n q f S))
        _ = (cubeFourierCoeff n q f S) ^ 2 := one_mul _
    · rfl
  unfold cubeInfluenceBool
  simp_rw [cubeFourierCoeff_biasedNoiseOperator q ρ f hq0 hq1]
  exact mul_le_mul_of_nonneg_left hsum
    (le_of_lt (one_div_pos.mpr (mul_pos hq0 (sub_pos.mpr hq1))))

/-- For `0 ≤ ρ ≤ 1`, the number of coordinates on which `T_ρ f` has influence at least `τ`,
times `τ`, is at most the total influence of `f`: `|{i : τ ≤ Inf_i(T_ρ f)}| · τ ≤ ∑ᵢ Inf_i f`. -/
lemma biasedNoise_highInfluence_card_mul_le
    {n : ℕ} (q ρ τ : ℝ) (f : (Fin n → Bool) → ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ((Finset.univ.filter (fun i : Fin n =>
        τ ≤ cubeInfluenceBool n q (biasedNoiseOperator n q ρ f) i)).card : ℝ) * τ ≤
      ∑ i : Fin n, cubeInfluenceBool n q f i := by
  let high : Finset (Fin n) := Finset.univ.filter (fun i : Fin n =>
    τ ≤ cubeInfluenceBool n q (biasedNoiseOperator n q ρ f) i)
  have hhigh_lower :
      (high.card : ℝ) * τ ≤
        ∑ i ∈ high, cubeInfluenceBool n q
          (biasedNoiseOperator n q ρ f) i := by
    calc
      (high.card : ℝ) * τ = ∑ i ∈ high, τ := by
        simp [nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ high, cubeInfluenceBool n q
          (biasedNoiseOperator n q ρ f) i := by
        apply Finset.sum_le_sum
        intro i hi
        exact Finset.mem_filter.mp hi |>.2
  have hinfl_nonneg : ∀ i : Fin n,
      0 ≤ cubeInfluenceBool n q (biasedNoiseOperator n q ρ f) i := by
    intro i
    unfold cubeInfluenceBool
    positivity
  have hhigh_total :
      (∑ i ∈ high, cubeInfluenceBool n q
          (biasedNoiseOperator n q ρ f) i) ≤
        ∑ i : Fin n, cubeInfluenceBool n q
          (biasedNoiseOperator n q ρ f) i := by
    simpa using
      (Finset.sum_le_univ_sum_of_nonneg (s := high) hinfl_nonneg)
  have htotal :
      (∑ i : Fin n, cubeInfluenceBool n q
          (biasedNoiseOperator n q ρ f) i) ≤
        ∑ i : Fin n, cubeInfluenceBool n q f i := by
    apply Finset.sum_le_sum
    intro i hi
    exact cubeInfluenceBool_biasedNoiseOperator_le q ρ f hq0 hq1 hρ0 hρ1 i
  simpa [high] using hhigh_lower.trans (hhigh_total.trans htotal)

/-- Fourier mass outside a coordinate set is controlled by the influences outside it. -/
lemma cubeFourierTail_not_subset_le_outsideInfluence
    {n : ℕ} (q : ℝ) (J : Finset (Fin n))
    (f : (Fin n → Bool) → ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (∑ S : Finset (Fin n),
        if ¬ S ⊆ J then (cubeFourierCoeff n q f S) ^ 2 else 0) ≤
      q * (1 - q) *
        ∑ i ∈ (Finset.univ.filter (fun i : Fin n => i ∉ J)),
          cubeInfluenceBool n q f i := by
  let outside : Finset (Fin n) :=
    Finset.univ.filter (fun i : Fin n => i ∉ J)
  have hpoint (S : Finset (Fin n)) :
      (if ¬ S ⊆ J then (cubeFourierCoeff n q f S) ^ 2 else 0) ≤
        ∑ i ∈ outside,
          if i ∈ S then (cubeFourierCoeff n q f S) ^ 2 else 0 := by
    by_cases hS : S ⊆ J
    · have hzero :
          (∑ i ∈ outside,
            if i ∈ S then (cubeFourierCoeff n q f S) ^ 2 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hiJ : i ∉ J := (Finset.mem_filter.mp hi).2
        have hiS : i ∉ S := fun hiS => hiJ (hS hiS)
        simp [hiS]
      rw [hzero]
      simp [hS]
    · rcases Finset.not_subset.mp hS with ⟨i, hiS, hiJ⟩
      have hiout : i ∈ outside := by
        simp [outside, hiJ]
      calc
        (if ¬ S ⊆ J then (cubeFourierCoeff n q f S) ^ 2 else 0) =
            (if i ∈ S then (cubeFourierCoeff n q f S) ^ 2 else 0) := by
              simp [hS, hiS]
        _ ≤ ∑ j ∈ outside,
            if j ∈ S then (cubeFourierCoeff n q f S) ^ 2 else 0 := by
              have hsingle :
                  (if i ∈ S then (cubeFourierCoeff n q f S) ^ 2 else 0) ≤
                    ∑ j ∈ outside,
                      if j ∈ S then (cubeFourierCoeff n q f S) ^ 2 else 0 := by
                apply Finset.single_le_sum
                  (f := fun j : Fin n =>
                    if j ∈ S then (cubeFourierCoeff n q f S) ^ 2 else 0)
                · intro j hj
                  split_ifs
                  · positivity
                  · positivity
                · exact hiout
              exact hsingle
  have hsum :
      (∑ S : Finset (Fin n),
        if ¬ S ⊆ J then (cubeFourierCoeff n q f S) ^ 2 else 0) ≤
        ∑ S : Finset (Fin n), ∑ i ∈ outside,
          if i ∈ S then (cubeFourierCoeff n q f S) ^ 2 else 0 := by
    apply Finset.sum_le_sum
    intro S hS
    exact hpoint S
  calc
    (∑ S : Finset (Fin n),
        if ¬ S ⊆ J then (cubeFourierCoeff n q f S) ^ 2 else 0) ≤
        ∑ S : Finset (Fin n), ∑ i ∈ outside,
          if i ∈ S then (cubeFourierCoeff n q f S) ^ 2 else 0 := hsum
    _ = ∑ i ∈ outside, ∑ S : Finset (Fin n),
          if i ∈ S then (cubeFourierCoeff n q f S) ^ 2 else 0 := by
      rw [Finset.sum_comm]
    _ = q * (1 - q) *
        ∑ i ∈ outside, cubeInfluenceBool n q f i := by
      have hpq : q * (1 - q) ≠ 0 :=
        ne_of_gt (mul_pos hq0 (sub_pos.mpr hq1))
      have hq1ne : 1 - q ≠ 0 := ne_of_gt (sub_pos.mpr hq1)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      unfold cubeInfluenceBool
      field_simp [hpq, hq1ne]

/-- The p-biased Fourier projection onto supports contained in `J`. -/
noncomputable def pBiasedFourierProjection
    {n : ℕ} (q : ℝ) (J : Finset (Fin n))
    (f : (Fin n → Bool) → ℝ) :
    (Fin n → Bool) → ℝ :=
  fun x =>
    ∑ S ∈ J.powerset,
      cubeFourierCoeff n q f S * cubeCharacter n q S x

/-- The Fourier projection depends only on the selected coordinates. -/
lemma pBiasedFourierProjection_dependsOnCoords
    {n : ℕ} (q : ℝ) (J : Finset (Fin n))
    (f : (Fin n → Bool) → ℝ)
    {x y : Fin n → Bool}
    (hxy : ∀ i ∈ J, x i = y i) :
    pBiasedFourierProjection q J f x = pBiasedFourierProjection q J f y := by
  unfold pBiasedFourierProjection
  apply Finset.sum_congr rfl
  intro S hS
  have hSJ : S ⊆ J := Finset.mem_powerset.mp hS
  congr 1
  unfold cubeCharacter
  apply Finset.prod_congr rfl
  intro i hi
  rw [hxy i (hSJ hi)]

/-- The squared error of the Fourier projection is exactly the omitted tail. -/
lemma pBiasedFourierProjection_error_eq_tail
    {n : ℕ} (q : ℝ) (J : Finset (Fin n))
    (f : (Fin n → Bool) → ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    cubeL2Sq n q
        (fun x => f x - pBiasedFourierProjection q J f x) =
      ∑ S : Finset (Fin n),
        if ¬ S ⊆ J then (cubeFourierCoeff n q f S) ^ 2 else 0 := by
  let all : Finset (Finset (Fin n)) := Finset.univ
  let coeff : Finset (Fin n) → ℝ := cubeFourierCoeff n q f
  let kept : Finset (Fin n) → ℝ :=
    fun S => if S ∈ J.powerset then coeff S else 0
  have hfull (x : Fin n → Bool) :
      f x = ∑ S ∈ all, coeff S * cubeCharacter n q S x := by
    dsimp [all, coeff]
    simpa using (Boolean.cubeFourierInversion n q hq0 hq1 f x)
  have hproj (x : Fin n → Bool) :
      pBiasedFourierProjection q J f x =
        ∑ S ∈ all, kept S * cubeCharacter n q S x := by
    dsimp [pBiasedFourierProjection, all, kept, coeff]
    calc
      (∑ S ∈ J.powerset,
          cubeFourierCoeff n q f S * cubeCharacter n q S x) =
          ∑ S ∈ J.powerset,
            (if S ∈ J.powerset then cubeFourierCoeff n q f S else 0) *
              cubeCharacter n q S x := by
                apply Finset.sum_congr rfl
                intro S hS
                simp [hS]
      _ = ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))),
            (if S ∈ J.powerset then cubeFourierCoeff n q f S else 0) *
              cubeCharacter n q S x := by
        refine Finset.sum_subset ?_ ?_
        · intro S hS
          exact Finset.mem_univ S
        · intro S hS hSnot
          simp [hSnot]
  have hdiff :
      (fun x => f x - pBiasedFourierProjection q J f x) =
        (fun x =>
          (∑ S ∈ all, coeff S * cubeCharacter n q S x) -
            (∑ S ∈ all, kept S * cubeCharacter n q S x)) := by
    funext x
    rw [hfull x, hproj x]
  rw [hdiff]
  have hparse :=
    cubeL2Sq_sub_sum_cubeCharacter n q hq0 hq1 all coeff kept
  rw [hparse]
  dsimp [all, kept, coeff]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases hSJ : S ⊆ J
  · simp [Finset.mem_powerset.mpr hSJ, hSJ]
  · simp [Finset.mem_powerset, hSJ]

/-- The thresholded p-biased Fourier projection, viewed as a concrete family. -/
noncomputable def pBiasedFourierThresholdFamily
    {n : ℕ} (q : ℝ) (J : Finset (Fin n))
    (f : (Fin n → Bool) → ℝ) :
    Finset (Fin n → Bool) :=
  Finset.univ.filter
    (fun x => (1 / 2 : ℝ) < pBiasedFourierProjection q J f x)

/-- The threshold family depends only on the selected coordinates. -/
lemma pBiasedFourierThresholdFamily_dependsOnCoords
    {n : ℕ} (q : ℝ) (J : Finset (Fin n))
    (f : (Fin n → Bool) → ℝ)
    {x y : Fin n → Bool}
    (hxy : ∀ i ∈ J, x i = y i) :
    x ∈ pBiasedFourierThresholdFamily q J f ↔
      y ∈ pBiasedFourierThresholdFamily q J f := by
  simp only [pBiasedFourierThresholdFamily, Finset.mem_filter, Finset.mem_univ,
    true_and]
  rw [pBiasedFourierProjection_dependsOnCoords q J f hxy]

/-- Threshold rounding incurs at most four times the squared projection error. -/
lemma pBiasedFourierThresholdFamily_error_le
    {n : ℕ} (q : ℝ) (J : Finset (Fin n))
    (F : Finset (Fin n → Bool)) (hq0 : 0 < q) (hq1 : q < 1) :
    biasedFamilyWeight n q
        (F ∆ pBiasedFourierThresholdFamily q J (familyIndicator F)) ≤
      4 * cubeL2Sq n q
        (fun x => familyIndicator F x -
          pBiasedFourierProjection q J (familyIndicator F) x) := by
  let G := pBiasedFourierThresholdFamily q J (familyIndicator F)
  have hpoint (x : Fin n → Bool) :
      (familyIndicator (F ∆ G) x) ≤
        4 * (familyIndicator F x -
          pBiasedFourierProjection q J (familyIndicator F) x) ^ 2 := by
    by_cases hF : x ∈ F
    · by_cases hG : x ∈ G
      · simp [familyIndicator, Finset.mem_symmDiff, hF, hG]; positivity
      · have hnot : ¬ (1 / 2 : ℝ) <
            pBiasedFourierProjection q J (familyIndicator F) x := by
          simpa [G, pBiasedFourierThresholdFamily] using hG
        have hproj : pBiasedFourierProjection q J (familyIndicator F) x ≤
            (1 / 2 : ℝ) :=
          le_of_not_gt hnot
        have hhalf : (1 / 2 : ℝ) ≤
            1 - pBiasedFourierProjection q J (familyIndicator F) x := by
          linarith
        have hsquare : (1 / 2 : ℝ) ^ 2 ≤
            (1 - pBiasedFourierProjection q J (familyIndicator F) x) ^ 2 := by
          apply sq_le_sq' <;> linarith
        have hsq :
            (1 : ℝ) ≤ 4 *
              (familyIndicator F x -
                pBiasedFourierProjection q J (familyIndicator F) x) ^ 2 := by
          simp [familyIndicator, hF]
          nlinarith
        simpa [familyIndicator, Finset.mem_symmDiff, hF, hG] using hsq
    · by_cases hG : x ∈ G
      · have hgt : (1 / 2 : ℝ) <
            pBiasedFourierProjection q J (familyIndicator F) x := by
          simpa [G, pBiasedFourierThresholdFamily] using hG
        have hproj : (1 / 2 : ℝ) ≤
            pBiasedFourierProjection q J (familyIndicator F) x :=
          le_of_lt hgt
        have hsquare : (1 / 2 : ℝ) ^ 2 ≤
            (pBiasedFourierProjection q J (familyIndicator F) x) ^ 2 := by
          apply sq_le_sq' <;> linarith
        have hsq :
            (1 : ℝ) ≤ 4 *
              (familyIndicator F x -
                pBiasedFourierProjection q J (familyIndicator F) x) ^ 2 := by
          simp [familyIndicator, hF]
          nlinarith
        simpa [familyIndicator, Finset.mem_symmDiff, hF, hG] using hsq
      · simp [familyIndicator, Finset.mem_symmDiff, hF, hG]; positivity
  calc
    biasedFamilyWeight n q (F ∆ G) =
        ∑ x : Fin n → Bool,
          familyIndicator (F ∆ G) x * cubeWeight n q x := by
      rfl
    _ ≤ ∑ x : Fin n → Bool,
          (4 * (familyIndicator F x -
            pBiasedFourierProjection q J (familyIndicator F) x) ^ 2) *
            cubeWeight n q x := by
      apply Finset.sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_right (hpoint x)
        (by
          unfold cubeWeight
          positivity)
    _ = 4 * cubeL2Sq n q
        (fun x => familyIndicator F x -
          pBiasedFourierProjection q J (familyIndicator F) x) := by
      unfold cubeL2Sq
      simp [cubeWeight]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring

/-- The threshold-junta error is controlled by the outside Fourier influence. -/
lemma pBiasedFourierThresholdFamily_error_le_outsideInfluence
    {n : ℕ} (q : ℝ) (J : Finset (Fin n))
    (F : Finset (Fin n → Bool)) (hq0 : 0 < q) (hq1 : q < 1) :
    biasedFamilyWeight n q
        (F ∆ pBiasedFourierThresholdFamily q J (familyIndicator F)) ≤
      4 * (q * (1 - q) *
        ∑ i ∈ (Finset.univ.filter (fun i : Fin n => i ∉ J)),
          cubeInfluenceBool n q (familyIndicator F) i) := by
  calc
    biasedFamilyWeight n q
        (F ∆ pBiasedFourierThresholdFamily q J (familyIndicator F)) ≤
        4 * cubeL2Sq n q
          (fun x => familyIndicator F x -
            pBiasedFourierProjection q J (familyIndicator F) x) :=
      pBiasedFourierThresholdFamily_error_le q J F hq0 hq1
    _ = 4 * (∑ S : Finset (Fin n),
        if ¬ S ⊆ J then (cubeFourierCoeff n q (familyIndicator F) S) ^ 2
        else 0) := by
      rw [pBiasedFourierProjection_error_eq_tail q J (familyIndicator F)
        hq0 hq1]
    _ ≤ 4 * (q * (1 - q) *
        ∑ i ∈ (Finset.univ.filter (fun i : Fin n => i ∉ J)),
          cubeInfluenceBool n q (familyIndicator F) i) := by
      exact mul_le_mul_of_nonneg_left
        (cubeFourierTail_not_subset_le_outsideInfluence q J
          (familyIndicator F) hq0 hq1) (by norm_num)

end FriedgutApproximation
end Boolean
