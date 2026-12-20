import Boolean.PBiased.InfluenceSelection
import Mathlib.Tactic

/-!
# Friedgut's junta theorem on the p-biased cube

This file proves Friedgut's junta theorem for families `F` on the `q`-biased cube, with explicit
parameters, as used in the Khot–Minzer–Safra analysis of *On Independent Sets, 2-to-2 Games
and Grassmann Graphs*. The low-degree Fourier mass of `F` outside a coordinate set `J` is bounded
by `ρ^(-2d)` times the noisy influence of the coordinates outside `J`
(`cubeFourierLowDegree_not_subset_le_noisyOutsideInfluence`); with the high-degree tail bound
this controls the error of rounding the Fourier projection onto `J`. Taking `J` to be the
coordinates of influence at least `τ` and choosing `d` and `τ` in terms of `ε` and the average
sensitivity gives the junta.

## Main results

* `pBiasedFriedgutThresholdJunta_of_parameters`: the approximation for any `d`, `τ` meeting
  two explicit error conditions.
* `exists_pBiasedFriedgutThresholdJunta`: the approximation with explicit `d` and `τ`.
* `exists_pBiasedFriedgutThresholdJunta_with_dimension`: the same with a junta-size bound
  `C_q^((as(F)+1)/ε)` for `ε ≤ 1`.
* `exists_pBiasedFriedgutJunta`: `F` is `ε`-close to a junta on at most `C_q^(as(F)/ε)`
  coordinates, where `as(F)` is the average sensitivity and `C_q` depends only on `q`.
-/

open scoped BigOperators symmDiff
open BigOperators Finset

namespace Boolean
namespace PBiasedLowDegreeInfluence


open FriedgutApproximation
open Invariance.MOO
open Invariance.MOO
open PBiasedHypercontractivity
open PBiasedCubeTensorization
open PBiasedDualHypercontractivity
open PBiasedAttenuatedInfluence
open PBiasedInfluenceSelection
open RussoMargulis
open Gaussian
open Boolean.MultilinearPoly

noncomputable section

/--
For `0 < q < 1` and `0 < ρ ≤ 1`, the Fourier mass of `f` on sets `S` with `|S| ≤ d` and
`S ⊄ J` is at most `ρ^(-2d) · q(1-q) · ∑_{i ∉ J} Inf_i(T_ρ f)`.
-/
lemma cubeFourierLowDegree_not_subset_le_noisyOutsideInfluence
    {n : ℕ} (q ρ : ℝ) (J : Finset (Fin n)) (d : ℕ)
    (f : (Fin n → Bool) → ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    (∑ S : Finset (Fin n),
        if S.card ≤ d ∧ ¬ S ⊆ J then
          (cubeFourierCoeff n q f S) ^ (2 : ℕ)
        else 0) ≤
      (ρ ^ (2 * d : ℕ))⁻¹ * (q * (1 - q)) *
        ∑ i ∈ (Finset.univ.filter (fun i : Fin n => i ∉ J)),
          cubeInfluenceBool n q
            (biasedNoiseOperator n q ρ f) i := by
  classical
  let outside : Finset (Fin n) :=
    Finset.univ.filter (fun i : Fin n => i ∉ J)
  have hpq_pos : 0 < q * (1 - q) :=
    mul_pos hq0 (sub_pos.mpr hq1)
  have hpq_ne : q * (1 - q) ≠ 0 := ne_of_gt hpq_pos
  have hρpow_pos : 0 < ρ ^ (2 * d : ℕ) := pow_pos hρ0 _
  have hρpow_ne : ρ ^ (2 * d : ℕ) ≠ 0 := ne_of_gt hρpow_pos
  have hfactor_nonneg : 0 ≤ (ρ ^ (2 * d : ℕ))⁻¹ :=
    inv_nonneg.mpr hρpow_pos.le
  have hpoint (S : Finset (Fin n)) :
      (if S.card ≤ d ∧ ¬ S ⊆ J then
          (cubeFourierCoeff n q f S) ^ (2 : ℕ)
        else 0) ≤
        ∑ i ∈ outside,
          (ρ ^ (2 * d : ℕ))⁻¹ *
            (if i ∈ S then
              (ρ ^ S.card * cubeFourierCoeff n q f S) ^ (2 : ℕ)
            else 0) := by
    by_cases hgood : S.card ≤ d ∧ ¬ S ⊆ J
    · rcases Finset.not_subset.mp hgood.2 with ⟨i, hiS, hiJ⟩
      have hiout : i ∈ outside := by
        simp [outside, hiJ]
      have hpow : ρ ^ (2 * d : ℕ) ≤ ρ ^ (2 * S.card : ℕ) := by
        apply pow_le_pow_of_le_one hρ0.le hρ1
        exact Nat.mul_le_mul_left 2 hgood.1
      have hcoeff :
          ρ ^ (2 * d : ℕ) * (cubeFourierCoeff n q f S) ^ (2 : ℕ) ≤
            (ρ ^ S.card * cubeFourierCoeff n q f S) ^ (2 : ℕ) := by
        calc
          ρ ^ (2 * d : ℕ) * (cubeFourierCoeff n q f S) ^ (2 : ℕ) ≤
              ρ ^ (2 * S.card : ℕ) *
                (cubeFourierCoeff n q f S) ^ (2 : ℕ) := by
            exact mul_le_mul_of_nonneg_right hpow
              (sq_nonneg (cubeFourierCoeff n q f S))
          _ = (ρ ^ S.card * cubeFourierCoeff n q f S) ^ (2 : ℕ) := by
            rw [pow_mul]
            ring
      have hcoeff' :
          (cubeFourierCoeff n q f S) ^ (2 : ℕ) ≤
            (ρ ^ (2 * d : ℕ))⁻¹ *
              (ρ ^ S.card * cubeFourierCoeff n q f S) ^ (2 : ℕ) := by
        calc
          (cubeFourierCoeff n q f S) ^ (2 : ℕ) =
              (ρ ^ (2 * d : ℕ))⁻¹ *
                (ρ ^ (2 * d : ℕ) *
                  (cubeFourierCoeff n q f S) ^ (2 : ℕ)) := by
            field_simp [hρpow_ne]
          _ ≤ (ρ ^ (2 * d : ℕ))⁻¹ *
              (ρ ^ S.card * cubeFourierCoeff n q f S) ^ (2 : ℕ) := by
            exact mul_le_mul_of_nonneg_left hcoeff hfactor_nonneg
      have hsingle :
          (if i ∈ S then
              (ρ ^ S.card * cubeFourierCoeff n q f S) ^ (2 : ℕ)
            else 0) ≤
            ∑ j ∈ outside,
              if j ∈ S then
                (ρ ^ S.card * cubeFourierCoeff n q f S) ^ (2 : ℕ)
              else 0 := by
        apply Finset.single_le_sum
          (f := fun j : Fin n =>
            if j ∈ S then
              (ρ ^ S.card * cubeFourierCoeff n q f S) ^ (2 : ℕ)
            else 0)
        · intro j hj
          split_ifs <;> positivity
        · exact hiout
      calc
        (if S.card ≤ d ∧ ¬ S ⊆ J then
            (cubeFourierCoeff n q f S) ^ (2 : ℕ)
          else 0) = (cubeFourierCoeff n q f S) ^ (2 : ℕ) := by
            simp [hgood]
        _ ≤ (ρ ^ (2 * d : ℕ))⁻¹ *
              (ρ ^ S.card * cubeFourierCoeff n q f S) ^ (2 : ℕ) := hcoeff'
        _ = (ρ ^ (2 * d : ℕ))⁻¹ *
            (if i ∈ S then
                (ρ ^ S.card * cubeFourierCoeff n q f S) ^ (2 : ℕ)
              else 0) := by
            simp [hiS]
        _ ≤ ∑ j ∈ outside,
            (ρ ^ (2 * d : ℕ))⁻¹ *
              (if j ∈ S then
                  (ρ ^ S.card * cubeFourierCoeff n q f S) ^ (2 : ℕ)
                else 0) := by
            calc
              (ρ ^ (2 * d : ℕ))⁻¹ *
                  (if i ∈ S then
                    (ρ ^ S.card * cubeFourierCoeff n q f S) ^ (2 : ℕ)
                  else 0) ≤
                  (ρ ^ (2 * d : ℕ))⁻¹ *
                    ∑ j ∈ outside,
                      if j ∈ S then
                        (ρ ^ S.card * cubeFourierCoeff n q f S) ^ (2 : ℕ)
                      else 0 :=
                mul_le_mul_of_nonneg_left hsingle hfactor_nonneg
              _ = ∑ j ∈ outside,
                  (ρ ^ (2 * d : ℕ))⁻¹ *
                    (if j ∈ S then
                      (ρ ^ S.card * cubeFourierCoeff n q f S) ^ (2 : ℕ)
                    else 0) := by
                rw [Finset.mul_sum]
    · have hsum_nonneg :
          0 ≤ ∑ i ∈ outside,
            (ρ ^ (2 * d : ℕ))⁻¹ *
              (if i ∈ S then
                (ρ ^ S.card * cubeFourierCoeff n q f S) ^ (2 : ℕ)
              else 0) := by
        apply Finset.sum_nonneg
        intro i hi
        exact mul_nonneg hfactor_nonneg (by split_ifs <;> positivity)
      simpa [hgood] using hsum_nonneg
  have hsum :
      (∑ S : Finset (Fin n),
        if S.card ≤ d ∧ ¬ S ⊆ J then
          (cubeFourierCoeff n q f S) ^ (2 : ℕ)
        else 0) ≤
        ∑ S : Finset (Fin n), ∑ i ∈ outside,
          (ρ ^ (2 * d : ℕ))⁻¹ *
            (if i ∈ S then
              (ρ ^ S.card * cubeFourierCoeff n q f S) ^ (2 : ℕ)
            else 0) := by
    apply Finset.sum_le_sum
    intro S hS
    exact hpoint S
  calc
    (∑ S : Finset (Fin n),
        if S.card ≤ d ∧ ¬ S ⊆ J then
          (cubeFourierCoeff n q f S) ^ (2 : ℕ)
        else 0) ≤
        ∑ S : Finset (Fin n), ∑ i ∈ outside,
          (ρ ^ (2 * d : ℕ))⁻¹ *
            (if i ∈ S then
              (ρ ^ S.card * cubeFourierCoeff n q f S) ^ (2 : ℕ)
            else 0) := hsum
    _ = ∑ i ∈ outside, ∑ S : Finset (Fin n),
          (ρ ^ (2 * d : ℕ))⁻¹ *
            (if i ∈ S then
              (ρ ^ S.card * cubeFourierCoeff n q f S) ^ (2 : ℕ)
            else 0) := by
      rw [Finset.sum_comm]
    _ = (ρ ^ (2 * d : ℕ))⁻¹ * (q * (1 - q)) *
          ∑ i ∈ outside,
            cubeInfluenceBool n q
              (biasedNoiseOperator n q ρ f) i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      unfold cubeInfluenceBool
      simp_rw [cubeFourierCoeff_biasedNoiseOperator q ρ f hq0 hq1]
      rw [← Finset.mul_sum]
      have hsub_ne : 1 - q ≠ 0 := ne_of_gt (sub_pos.mpr hq1)
      field_simp [hpq_ne, hsub_ne]

/-- For `0 < q < 1`, `d > 0` and `0 < ρ ≤ 1`, the `q`-biased measure of `F ∆ G`, where `G`
rounds the Fourier projection of `F` onto `J`, is at most
`4 (q(1-q) as(F) / d + ρ^(-2d) q(1-q) ∑_{i ∉ J} Inf_i(T_ρ 1_F))`: the first term bounds the
Fourier mass above degree `d`, the second the low-degree mass outside `J`. -/
lemma pBiasedFourierThresholdFamily_error_le_degree_and_noisyOutsideInfluence
    {n : ℕ} (q ρ : ℝ) (J : Finset (Fin n))
    (F : Finset (Boolean.BooleanCube n)) (d : ℕ)
    (hq0 : 0 < q) (hq1 : q < 1) (hd : 0 < d)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    biasedFamilyWeight n q
        (F ∆ pBiasedFourierThresholdFamily q J (familyIndicator F)) ≤
      4 * (q * (1 - q) * averageSensitivity n q F / (d : ℝ) +
        (ρ ^ (2 * d : ℕ))⁻¹ * (q * (1 - q)) *
          ∑ i ∈ (Finset.univ.filter (fun i : Fin n => i ∉ J)),
            cubeInfluenceBool n q
              (biasedNoiseOperator n q ρ (familyIndicator F)) i) := by
  have htail := highDegreeCubeFourierMass_le_weightedCubeFourierMass_div
    q F d hq0 hq1 hd
  have hlow := cubeFourierLowDegree_not_subset_le_noisyOutsideInfluence
    q ρ J d (familyIndicator F) hq0 hq1 hρ0 hρ1
  have hmass :
      (∑ S : Finset (Fin n),
          if ¬ S ⊆ J then (cubeFourierCoeff n q (familyIndicator F) S) ^ 2
          else 0) ≤
        (∑ S : Finset (Fin n),
          if d < S.card then
            (cubeFourierCoeff n q (familyIndicator F) S) ^ 2
          else 0) +
        (∑ S : Finset (Fin n),
          if S.card ≤ d ∧ ¬ S ⊆ J then
            (cubeFourierCoeff n q (familyIndicator F) S) ^ 2
          else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro S hS
    by_cases hdegree : d < S.card
    · by_cases hsubset : S ⊆ J
      · simp [hdegree, hsubset]
        positivity
      · have hnotle : ¬ S.card ≤ d := Nat.not_le_of_gt hdegree
        simp [hdegree, hnotle, hsubset]
    · have hle : S.card ≤ d := Nat.le_of_not_gt hdegree
      by_cases hsubset : S ⊆ J
      · simp [hdegree, hle, hsubset]
      · simp [hdegree, hle, hsubset]
  have hmass' :
      (∑ S : Finset (Fin n),
          if ¬ S ⊆ J then (cubeFourierCoeff n q (familyIndicator F) S) ^ 2
          else 0) ≤
        q * (1 - q) * averageSensitivity n q F / (d : ℝ) +
          (ρ ^ (2 * d : ℕ))⁻¹ * (q * (1 - q)) *
            ∑ i ∈ (Finset.univ.filter (fun i : Fin n => i ∉ J)),
              cubeInfluenceBool n q
                (biasedNoiseOperator n q ρ (familyIndicator F)) i := by
    calc
      (∑ S : Finset (Fin n),
          if ¬ S ⊆ J then (cubeFourierCoeff n q (familyIndicator F) S) ^ 2
          else 0) ≤
          (∑ S : Finset (Fin n),
            if d < S.card then
              (cubeFourierCoeff n q (familyIndicator F) S) ^ 2
            else 0) +
          (∑ S : Finset (Fin n),
            if S.card ≤ d ∧ ¬ S ⊆ J then
              (cubeFourierCoeff n q (familyIndicator F) S) ^ 2
            else 0) := hmass
      _ ≤ q * (1 - q) * averageSensitivity n q F / (d : ℝ) +
          (ρ ^ (2 * d : ℕ))⁻¹ * (q * (1 - q)) *
            ∑ i ∈ (Finset.univ.filter (fun i : Fin n => i ∉ J)),
              cubeInfluenceBool n q
                (biasedNoiseOperator n q ρ (familyIndicator F)) i :=
        add_le_add htail hlow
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
    _ ≤ 4 * (q * (1 - q) * averageSensitivity n q F / (d : ℝ) +
        (ρ ^ (2 * d : ℕ))⁻¹ * (q * (1 - q)) *
          ∑ i ∈ (Finset.univ.filter (fun i : Fin n => i ∉ J)),
            cubeInfluenceBool n q
              (biasedNoiseOperator n q ρ (familyIndicator F)) i) := by
      exact mul_le_mul_of_nonneg_left hmass' (by norm_num)

/-- The total p-biased influence of a Boolean family equals its average sensitivity. -/
lemma pBiasedFamilyIndicator_cubeInfluence_sum_eq_averageSensitivity
    {n : ℕ} (q : ℝ) (F : Finset (Boolean.BooleanCube n))
    (hq0 : 0 < q) (hq1 : q < 1) :
    (∑ i : Fin n, cubeInfluenceBool n q (familyIndicator F) i) =
      averageSensitivity n q F := by
  have hswap :
      (∑ i : Fin n, ∑ S : Finset (Fin n),
        if i ∈ S then (cubeFourierCoeff n q (familyIndicator F) S) ^ 2
        else 0) =
        ∑ S : Finset (Fin n), (S.card : ℝ) *
          (cubeFourierCoeff n q (familyIndicator F) S) ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    calc
      (∑ i : Fin n,
          if i ∈ S then (cubeFourierCoeff n q (familyIndicator F) S) ^ 2
          else 0) =
          (∑ i : Fin n, if i ∈ S then (1 : ℝ) else 0) *
            (cubeFourierCoeff n q (familyIndicator F) S) ^ 2 := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> ring
      _ = (S.card : ℝ) *
          (cubeFourierCoeff n q (familyIndicator F) S) ^ 2 := by
        simp
  have hpq_pos : 0 < q * (1 - q) :=
    mul_pos hq0 (sub_pos.mpr hq1)
  have hpq_ne : q * (1 - q) ≠ 0 := ne_of_gt hpq_pos
  have hq1_ne : 1 - q ≠ 0 := ne_of_gt (sub_pos.mpr hq1)
  calc
    (∑ i : Fin n, cubeInfluenceBool n q (familyIndicator F) i) =
        (1 / (q * (1 - q))) *
          (∑ i : Fin n, ∑ S : Finset (Fin n),
            if i ∈ S then
              (cubeFourierCoeff n q (familyIndicator F) S) ^ 2
            else 0) := by
      unfold cubeInfluenceBool
      rw [← Finset.mul_sum]
    _ = (1 / (q * (1 - q))) *
        (∑ S : Finset (Fin n), (S.card : ℝ) *
          (cubeFourierCoeff n q (familyIndicator F) S) ^ 2) := by
      rw [hswap]
    _ = averageSensitivity n q F := by
      rw [weightedCubeFourierMass_eq_bias_mul_sensitivity q F hq0 hq1]
      field_simp [hpq_ne, hq1_ne]

/-- The number of coordinates with influence at least `τ`, times `τ`, is at most the average
sensitivity `as(F)`; for `τ > 0` there are at most `as(F) / τ` such coordinates. -/
lemma pBiasedFamilyIndicator_highInfluence_card_mul_le
    {n : ℕ} (q τ : ℝ) (F : Finset (Boolean.BooleanCube n))
    (hq0 : 0 < q) (hq1 : q < 1) :
    ((Finset.univ.filter (fun i : Fin n =>
        τ ≤ cubeInfluenceBool n q (familyIndicator F) i)).card : ℝ) * τ ≤
      averageSensitivity n q F := by
  let high : Finset (Fin n) := Finset.univ.filter (fun i : Fin n =>
    τ ≤ cubeInfluenceBool n q (familyIndicator F) i)
  have hhigh_lower :
      (high.card : ℝ) * τ ≤
        ∑ i ∈ high, cubeInfluenceBool n q (familyIndicator F) i := by
    calc
      (high.card : ℝ) * τ = ∑ i ∈ high, τ := by
        simp [nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ high, cubeInfluenceBool n q (familyIndicator F) i := by
        apply Finset.sum_le_sum
        intro i hi
        exact Finset.mem_filter.mp hi |>.2
  have hinfl_nonneg : ∀ i : Fin n,
      0 ≤ cubeInfluenceBool n q (familyIndicator F) i := by
    intro i
    unfold cubeInfluenceBool
    positivity
  have hhigh_total :
      (∑ i ∈ high, cubeInfluenceBool n q (familyIndicator F) i) ≤
        ∑ i : Fin n, cubeInfluenceBool n q (familyIndicator F) i := by
    exact Finset.sum_le_univ_sum_of_nonneg (s := high) hinfl_nonneg
  rw [pBiasedFamilyIndicator_cubeInfluence_sum_eq_averageSensitivity
    q F hq0 hq1] at hhigh_total
  simpa [high] using hhigh_lower.trans hhigh_total

/-- The p-biased Poincaré inequality for a family: `μ(F)(1 - μ(F)) ≤ q(1-q) · as(F)`, where
`μ` is the `q`-biased measure and `as(F)` the average sensitivity. -/
lemma pBiasedFamilyIndicator_variance_le_bias_mul_sensitivity
    {n : ℕ} (q : ℝ) (F : Finset (Boolean.BooleanCube n))
    (hq0 : 0 < q) (hq1 : q < 1) :
    biasedFamilyWeight n q F * (1 - biasedFamilyWeight n q F) ≤
      q * (1 - q) * averageSensitivity n q F := by
  have hmass :
      cubeL2Sq n q (familyIndicator F) = biasedFamilyWeight n q F := by
    unfold cubeL2Sq biasedFamilyWeight familyIndicator
      Boolean.MultilinearPoly.cubeWeight
    simp [pow_two]
  have hempty :
      cubeFourierCoeff n q (familyIndicator F) ∅ =
        biasedFamilyWeight n q F := by
    unfold cubeFourierCoeff cubeInner cubeCharacter biasedFamilyWeight
    simp only [Finset.prod_empty, mul_one]
  have hparseval := cubeL2Sq_eq_sum_cubeFourierCoeff_sq n q hq0 hq1
    (familyIndicator F)
  have henergy := weightedCubeFourierMass_eq_bias_mul_sensitivity q F hq0 hq1
  have hsplit :
      (∑ S : Finset (Fin n),
          (cubeFourierCoeff n q (familyIndicator F) S) ^ 2) =
        (cubeFourierCoeff n q (familyIndicator F) ∅) ^ 2 +
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
            (cubeFourierCoeff n q (familyIndicator F) S) ^ 2 := by
    have hsum := Finset.sum_erase_add
      (s := (Finset.univ : Finset (Finset (Fin n))))
      (f := fun S : Finset (Fin n) =>
        (cubeFourierCoeff n q (familyIndicator F) S) ^ 2)
      (a := ∅) (Finset.mem_univ ∅)
    linarith
  have hterm :
      ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
        (cubeFourierCoeff n q (familyIndicator F) S) ^ 2 ≤
          (S.card : ℝ) *
            (cubeFourierCoeff n q (familyIndicator F) S) ^ 2 := by
    intro S hS
    have hSne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
    have hcardNat : 1 ≤ S.card := by
      apply Nat.one_le_iff_ne_zero.mpr
      intro hzero
      apply hSne
      exact Finset.card_eq_zero.mp hzero
    have hcard : (1 : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast hcardNat
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hcard
        (sq_nonneg (cubeFourierCoeff n q (familyIndicator F) S)))
  have hnonempty_le :
      (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
          (cubeFourierCoeff n q (familyIndicator F) S) ^ 2) ≤
        ∑ S : Finset (Fin n), (S.card : ℝ) *
          (cubeFourierCoeff n q (familyIndicator F) S) ^ 2 := by
    calc
      (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
          (cubeFourierCoeff n q (familyIndicator F) S) ^ 2) ≤
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
            (S.card : ℝ) *
              (cubeFourierCoeff n q (familyIndicator F) S) ^ 2 := by
        apply Finset.sum_le_sum
        intro S hS
        exact hterm S hS
      _ ≤ ∑ S : Finset (Fin n), (S.card : ℝ) *
          (cubeFourierCoeff n q (familyIndicator F) S) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset ∅ (Finset.univ : Finset (Finset (Fin n))))
        intro S hS hSne
        positivity
  calc
    biasedFamilyWeight n q F * (1 - biasedFamilyWeight n q F) =
        cubeL2Sq n q (familyIndicator F) -
          (cubeFourierCoeff n q (familyIndicator F) ∅) ^ 2 := by
      rw [hmass, hempty]
      ring
    _ = (∑ S : Finset (Fin n),
          (cubeFourierCoeff n q (familyIndicator F) S) ^ 2) -
          (cubeFourierCoeff n q (familyIndicator F) ∅) ^ 2 := by
      rw [hparseval]
    _ = ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
          (cubeFourierCoeff n q (familyIndicator F) S) ^ 2 := by
      linarith [hsplit]
    _ ≤ ∑ S : Finset (Fin n), (S.card : ℝ) *
          (cubeFourierCoeff n q (familyIndicator F) S) ^ 2 := hnonempty_le
    _ = q * (1 - q) * averageSensitivity n q F := henergy

lemma biasedFamilyWeight_symmDiff_univ
    {n : ℕ} (q : ℝ) (F : Finset (Boolean.BooleanCube n)) :
    biasedFamilyWeight n q (F ∆ (Finset.univ : Finset (Boolean.BooleanCube n))) =
      1 - biasedFamilyWeight n q F := by
  have hpoint (x : Boolean.BooleanCube n) :
      familyIndicator (F ∆ (Finset.univ : Finset (Boolean.BooleanCube n))) x =
        1 - familyIndicator F x := by
    by_cases hx : x ∈ F <;>
      simp [familyIndicator, Finset.mem_symmDiff, hx]
  unfold biasedFamilyWeight
  calc
    (∑ x : Boolean.BooleanCube n,
        familyIndicator (F ∆ (Finset.univ : Finset (Boolean.BooleanCube n))) x *
          Boolean.MultilinearPoly.cubeWeight n q x) =
        ∑ x : Boolean.BooleanCube n,
          (1 - familyIndicator F x) *
            Boolean.MultilinearPoly.cubeWeight n q x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hpoint]
    _ = (∑ x : Boolean.BooleanCube n,
          Boolean.MultilinearPoly.cubeWeight n q x) -
          ∑ x : Boolean.BooleanCube n,
            familyIndicator F x * Boolean.MultilinearPoly.cubeWeight n q x := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = 1 - ∑ x : Boolean.BooleanCube n,
          familyIndicator F x * Boolean.MultilinearPoly.cubeWeight n q x := by
      rw [Boolean.MultilinearPoly.sum_cubeWeight_eq_one]
    _ = 1 - biasedFamilyWeight n q F := by
      rfl

lemma pBiasedHypercontractiveEta_four_pos
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < pBiasedHypercontractiveEta q 4 := by
  unfold pBiasedHypercontractiveEta
  positivity

lemma pBiasedHypercontractiveEta_four_le_one
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    pBiasedHypercontractiveEta q 4 ≤ 1 := by
  unfold pBiasedHypercontractiveEta
  have hpq : q * (1 - q) ≤ 1 := by
    nlinarith [sq_nonneg (q - (1 / 2 : ℝ))]
  have hsqrt : Real.sqrt (q * (1 - q)) ≤ 1 := by
    apply (Real.sqrt_le_left (by norm_num)).2
    simpa using hpq
  have hsqrt_three : (1 : ℝ) ≤ Real.sqrt (4 - 1) := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).2
    norm_num
  have hden : (0 : ℝ) < 2 * Real.sqrt (4 - 1) := by positivity
  apply (div_le_iff₀ hden).2
  nlinarith

/-- Friedgut's theorem for given parameters: if the degree `d > 0` and threshold `τ > 0` make
both error terms at most `ε / 2`, then for `J` the coordinates of influence `≥ τ`, the threshold
rounding `G` of the Fourier projection onto `J` satisfies `μ(F ∆ G) ≤ ε`, depends only on the
coordinates in `J`, and `|J| ≤ as(F) / τ`. -/
lemma pBiasedFriedgutThresholdJunta_of_parameters
    {n : ℕ} (q ε τ : ℝ) (F : Finset (Boolean.BooleanCube n)) (d : ℕ)
    (hq0 : 0 < q) (hq1 : q < 1) (hτ : 0 < τ)
    (hd : 0 < d)
    (hdegree :
      4 * (q * (1 - q)) * averageSensitivity n q F / (d : ℝ) ≤ ε / 2)
    (hnoise :
      4 * (pBiasedHypercontractiveEta q 4 ^ (2 * d : ℕ))⁻¹ *
          (q * (1 - q)) * Real.sqrt τ * averageSensitivity n q F ≤ ε / 2) :
    ∃ J : Finset (Fin n), ∃ G : Finset (Boolean.BooleanCube n),
      J = Finset.univ.filter (fun i : Fin n =>
        τ ≤ cubeInfluenceBool n q (familyIndicator F) i) ∧
      G = pBiasedFourierThresholdFamily q J (familyIndicator F) ∧
      biasedFamilyWeight n q (F ∆ G) ≤ ε ∧
      (J.card : ℝ) * τ ≤ averageSensitivity n q F ∧
      (J.card : ℝ) ≤ averageSensitivity n q F / τ ∧
      ∀ ⦃x y : Boolean.BooleanCube n⦄,
        (∀ i ∈ J, x i = y i) → (x ∈ G ↔ y ∈ G) := by
  let ρ := pBiasedHypercontractiveEta q 4
  let J : Finset (Fin n) := Finset.univ.filter (fun i : Fin n =>
    τ ≤ cubeInfluenceBool n q (familyIndicator F) i)
  let G : Finset (Boolean.BooleanCube n) :=
    pBiasedFourierThresholdFamily q J (familyIndicator F)
  have hρ0 : 0 < ρ := by
    exact pBiasedHypercontractiveEta_four_pos q hq0 hq1
  have hρ1 : ρ ≤ 1 := by
    exact pBiasedHypercontractiveEta_four_le_one q hq0 hq1
  have hagg :=
    pBiasedFourierThresholdFamily_error_le_degree_and_noisyOutsideInfluence
      q ρ J F d hq0 hq1 hd hρ0 hρ1
  have hout := pBiasedFamilyIndicator_noisyOutsideInfluence_le
    q τ F hq0 hq1
  have hsum := pBiasedFamilyIndicator_cubeInfluence_sum_eq_averageSensitivity
    q F hq0 hq1
  have hout' :
      (∑ i ∈ (Finset.univ.filter (fun i : Fin n => i ∉ J)),
        cubeInfluenceBool n q
          (biasedNoiseOperator n q ρ (familyIndicator F)) i) ≤
        Real.sqrt τ * averageSensitivity n q F := by
    have hfilter :
        (Finset.univ.filter (fun i : Fin n => i ∉ J)) =
          (Finset.univ.filter (fun i : Fin n =>
            cubeInfluenceBool n q (familyIndicator F) i < τ)) := by
      ext i
      simp [J, not_le]
    rw [hfilter]
    calc
      (∑ i ∈ (Finset.univ.filter (fun i : Fin n =>
          cubeInfluenceBool n q (familyIndicator F) i < τ)),
        cubeInfluenceBool n q
          (biasedNoiseOperator n q ρ (familyIndicator F)) i) ≤
          Real.sqrt τ * ∑ i : Fin n,
            cubeInfluenceBool n q (familyIndicator F) i := by
        simpa [ρ] using hout
      _ = Real.sqrt τ * averageSensitivity n q F := by
        rw [hsum]
  have hfactor_nonneg :
      0 ≤ (ρ ^ (2 * d : ℕ))⁻¹ * (q * (1 - q)) := by
    positivity
  have herror : biasedFamilyWeight n q (F ∆ G) ≤ ε := by
    dsimp [G, J, ρ] at hagg ⊢
    calc
      biasedFamilyWeight n q
          (F ∆ pBiasedFourierThresholdFamily q J (familyIndicator F)) ≤
          4 * (q * (1 - q) * averageSensitivity n q F / (d : ℝ) +
            (ρ ^ (2 * d : ℕ))⁻¹ * (q * (1 - q)) *
              ∑ i ∈ (Finset.univ.filter (fun i : Fin n => i ∉ J)),
                cubeInfluenceBool n q
                  (biasedNoiseOperator n q ρ (familyIndicator F)) i) := hagg
      _ ≤ 4 * (q * (1 - q) * averageSensitivity n q F / (d : ℝ) +
            (ρ ^ (2 * d : ℕ))⁻¹ * (q * (1 - q)) *
              (Real.sqrt τ * averageSensitivity n q F)) := by
        gcongr
      _ ≤ ε := by
        have hparams :
            4 * (q * (1 - q) * averageSensitivity n q F / (d : ℝ) +
              (ρ ^ (2 * d : ℕ))⁻¹ * (q * (1 - q)) *
                (Real.sqrt τ * averageSensitivity n q F)) ≤ ε := by
          dsimp [ρ]
          calc
            4 * (q * (1 - q) * averageSensitivity n q F / (d : ℝ) +
                (pBiasedHypercontractiveEta q 4 ^ (2 * d : ℕ))⁻¹ *
                  (q * (1 - q)) *
                  (Real.sqrt τ * averageSensitivity n q F)) =
                4 * (q * (1 - q)) * averageSensitivity n q F / (d : ℝ) +
                  4 * (pBiasedHypercontractiveEta q 4 ^ (2 * d : ℕ))⁻¹ *
                    (q * (1 - q)) * Real.sqrt τ *
                    averageSensitivity n q F := by ring
            _ ≤ ε / 2 + ε / 2 := add_le_add hdegree hnoise
            _ = ε := by ring
        exact hparams
  have hcard := pBiasedFamilyIndicator_highInfluence_card_mul_le
    q τ F hq0 hq1
  have hcard' : (J.card : ℝ) ≤ averageSensitivity n q F / τ := by
    apply (le_div_iff₀ hτ).2
    simpa [J] using hcard
  have hdepends : ∀ ⦃x y : Boolean.BooleanCube n⦄,
      (∀ i ∈ J, x i = y i) → (x ∈ G ↔ y ∈ G) := by
    intro x y hxy
    exact pBiasedFourierThresholdFamily_dependsOnCoords q J
      (familyIndicator F) hxy
  exact ⟨J, G, rfl, rfl, herror, hcard, hcard', hdepends⟩

lemma pBiasedFriedgut_degree_choice
    (B s ε : ℝ) (hB : 0 < B) (hs : 0 ≤ s) (hε : 0 < ε) :
    let d : ℕ := Nat.ceil (8 * B * (s + 1) / ε)
    0 < d ∧ 4 * B * s / (d : ℝ) ≤ ε / 2 := by
  let d : ℕ := Nat.ceil (8 * B * (s + 1) / ε)
  have hx : 0 < 8 * B * (s + 1) / ε := by
    positivity
  have hd : 0 < d := by
    dsimp [d]
    exact (Nat.ceil_pos.mpr hx)
  have hd_real : 0 < (d : ℝ) := by
    exact_mod_cast hd
  have hceil : 8 * B * (s + 1) / ε ≤ (d : ℝ) := by
    dsimp [d]
    exact Nat.le_ceil _
  have hscaled :
      (ε / 2) * (8 * B * (s + 1) / ε) ≤ (ε / 2) * (d : ℝ) := by
    exact mul_le_mul_of_nonneg_left hceil (by positivity)
  have hnumer : 4 * B * s ≤
      (ε / 2) * (8 * B * (s + 1) / ε) := by
    field_simp
    nlinarith [hB, hs, hε]
  dsimp [d]
  constructor
  · exact hd
  · apply (div_le_iff₀ hd_real).2
    exact hnumer.trans hscaled

lemma pBiasedFriedgut_threshold_choice
    (r B s ε : ℝ) (d : ℕ)
    (hr : 0 < r) (hB : 0 < B) (hs : 0 ≤ s) (hε : 0 < ε) :
    let R : ℝ := (r ^ (2 * d : ℕ))⁻¹
    let τ : ℝ := (ε / (8 * R * B * (s + 1))) ^ (2 : ℕ)
    0 < τ ∧ 4 * R * B * Real.sqrt τ * s ≤ ε / 2 := by
  let R : ℝ := (r ^ (2 * d : ℕ))⁻¹
  let τ : ℝ := (ε / (8 * R * B * (s + 1))) ^ (2 : ℕ)
  have hR : 0 < R := by
    dsimp [R]
    positivity
  have hz : 0 < ε / (8 * R * B * (s + 1)) := by
    positivity
  have hsqrt : Real.sqrt τ = ε / (8 * R * B * (s + 1)) := by
    dsimp [τ]
    rw [Real.sqrt_sq_eq_abs, abs_of_pos hz]
  have hscale : 0 ≤ 4 * R * B *
      (ε / (8 * R * B * (s + 1))) := by
    positivity
  have hbound :
      4 * R * B * (ε / (8 * R * B * (s + 1))) * s ≤ ε / 2 := by
    calc
      4 * R * B * (ε / (8 * R * B * (s + 1))) * s ≤
          4 * R * B * (ε / (8 * R * B * (s + 1))) * (s + 1) := by
        exact mul_le_mul_of_nonneg_left (by linarith) hscale
      _ = ε / 2 := by
        field_simp
        norm_num
  dsimp [τ]
  constructor
  · positivity
  · rw [hsqrt]
    exact hbound

lemma pBiasedFriedgut_degree_choice_exact
    (B s ε : ℝ) (hB : 0 < B) (hs : 0 < s) (hε : 0 < ε) :
    let d : ℕ := Nat.ceil (8 * B * s / ε)
    0 < d ∧ 4 * B * s / (d : ℝ) ≤ ε / 2 := by
  let d : ℕ := Nat.ceil (8 * B * s / ε)
  have hx : 0 < 8 * B * s / ε := by
    positivity
  have hd : 0 < d := by
    dsimp [d]
    exact Nat.ceil_pos.mpr hx
  have hd_real : 0 < (d : ℝ) := by
    exact_mod_cast hd
  have hceil : 8 * B * s / ε ≤ (d : ℝ) := by
    dsimp [d]
    exact Nat.le_ceil _
  have hscaled :
      (ε / 2) * (8 * B * s / ε) ≤ (ε / 2) * (d : ℝ) := by
    exact mul_le_mul_of_nonneg_left hceil (by positivity)
  have hnumer : 4 * B * s ≤ (ε / 2) * (8 * B * s / ε) := by
    field_simp
    norm_num
  dsimp [d]
  constructor
  · exact hd
  · apply (div_le_iff₀ hd_real).2
    exact hnumer.trans hscaled

lemma pBiasedFriedgut_threshold_choice_exact
    (r B s ε : ℝ) (d : ℕ)
    (hr : 0 < r) (hB : 0 < B) (hs : 0 < s) (hε : 0 < ε) :
    let R : ℝ := (r ^ (2 * d : ℕ))⁻¹
    let τ : ℝ := (ε / (8 * R * B * s)) ^ (2 : ℕ)
    0 < τ ∧ 4 * R * B * Real.sqrt τ * s ≤ ε / 2 := by
  let R : ℝ := (r ^ (2 * d : ℕ))⁻¹
  let τ : ℝ := (ε / (8 * R * B * s)) ^ (2 : ℕ)
  have hR : 0 < R := by
    dsimp [R]
    positivity
  have hz : 0 < ε / (8 * R * B * s) := by
    positivity
  have hsqrt : Real.sqrt τ = ε / (8 * R * B * s) := by
    dsimp [τ]
    rw [Real.sqrt_sq_eq_abs, abs_of_pos hz]
  have hscale : 0 ≤ 4 * R * B *
      (ε / (8 * R * B * s)) := by
    positivity
  have hbound :
      4 * R * B * (ε / (8 * R * B * s)) * s ≤ ε / 2 := by
    calc
      4 * R * B * (ε / (8 * R * B * s)) * s = ε / 2 := by
        field_simp
        norm_num
      _ ≤ ε / 2 := le_rfl
  dsimp [τ]
  constructor
  · positivity
  · rw [hsqrt]
    exact hbound

lemma pBiasedFriedgut_explicit_dimension_le
    (q ε s u : ℝ) (d : ℕ)
    (hq0 : 0 < q) (hq1 : q < 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hs : 0 ≤ s) (hsu : s ≤ u) (hu : 1 ≤ u / ε)
    (hd : d = Nat.ceil (8 * q * (1 - q) * u / ε)) :
    s * (8 * (pBiasedHypercontractiveEta q 4 ^ (2 * d : ℕ))⁻¹ *
      q * (1 - q) * u / ε) ^ (2 : ℕ) ≤
      (((max 1 ((8 * q * (1 - q)) ^ (2 : ℕ))) * Real.exp 3) *
        ((pBiasedHypercontractiveEta q 4)⁻¹ ^
          (4 * (8 * q * (1 - q) + 1)))) ^ (u / ε) := by
  let B : ℝ := q * (1 - q)
  let r : ℝ := pBiasedHypercontractiveEta q 4
  let t : ℝ := u / ε
  let K : ℝ := 8 * B
  let a : ℝ := r⁻¹
  let M : ℝ := max 1 (K ^ (2 : ℕ))
  let L : ℝ := 4 * (K + 1)
  have hB : 0 < B := by
    dsimp [B]
    positivity
  have hr0 : 0 < r := by
    dsimp [r]
    exact pBiasedHypercontractiveEta_four_pos q hq0 hq1
  have hr1 : r ≤ 1 := by
    dsimp [r]
    exact pBiasedHypercontractiveEta_four_le_one q hq0 hq1
  have ht0 : 0 < t := by
    exact lt_of_lt_of_le zero_lt_one (by simpa [t] using hu)
  have ht1 : 1 ≤ t := by
    simpa [t] using hu
  have hu_nonneg : 0 ≤ u := hs.trans hsu
  have hu_le_t : u ≤ t := by
    apply (le_div_iff₀ hε).2
    nlinarith [hu_nonneg, hε1]
  have hs_le_t : s ≤ t := by
    exact hsu.trans hu_le_t
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hceil : (d : ℝ) < K * t + 1 := by
    rw [hd]
    have hx : 0 ≤ 8 * q * (1 - q) * u / ε := by
      positivity
    calc
      (↑(Nat.ceil (8 * q * (1 - q) * u / ε)) : ℝ) <
          8 * q * (1 - q) * u / ε + 1 :=
        Nat.ceil_lt_add_one hx
      _ = K * t + 1 := by
        dsimp [K, t, B]
        ring
  have hdt : 4 * (d : ℝ) ≤ L * t := by
    have hstep : K * t + 1 ≤ (K + 1) * t := by
      nlinarith [ht1, le_of_lt hK]
    dsimp [L]
    nlinarith [hceil, hstep]
  have ha1 : 1 ≤ a := by
    dsimp [a]
    exact (one_le_inv₀ hr0).2 hr1
  have hRpow :
      ((r ^ (2 * d : ℕ))⁻¹) ^ (2 : ℕ) =
        a ^ (4 * (d : ℝ)) := by
    dsimp [a]
    calc
      ((r ^ (2 * d : ℕ))⁻¹) ^ (2 : ℕ) =
          ((r ^ (2 * d : ℕ)) ^ (2 : ℕ))⁻¹ := by rw [inv_pow]
      _ = (r ^ (4 * d : ℕ))⁻¹ := by
        rw [← pow_mul]
        congr 1
        ring
      _ = (r⁻¹) ^ (4 * d : ℕ) := by rw [inv_pow]
      _ = (r⁻¹) ^ (4 * (d : ℝ)) := by
        rw [Real.rpow_mul (by positivity : 0 ≤ r⁻¹)]
        have hpow := pow_mul (r⁻¹) 4 d
        norm_num [Real.rpow_natCast] at hpow ⊢
        exact hpow
  have hRbound :
      ((r ^ (2 * d : ℕ))⁻¹) ^ (2 : ℕ) ≤ a ^ (L * t) := by
    rw [hRpow]
    exact Real.rpow_le_rpow_of_exponent_le ha1 hdt
  have ht_exp : t ≤ Real.exp t := by
    have hlog : Real.log t ≤ t := by
      exact (Real.log_le_sub_one_of_pos ht0).trans (by linarith)
    have hexp := (Real.exp_le_exp).2 hlog
    rwa [Real.exp_log ht0] at hexp
  have ht_cube : t ^ (3 : ℕ) ≤ (Real.exp 3) ^ t := by
    calc
      t ^ (3 : ℕ) ≤ (Real.exp t) ^ (3 : ℕ) := by
        exact pow_le_pow_left₀ (by positivity) ht_exp 3
      _ = Real.exp (3 * t) := by
        symm
        simpa using (Real.exp_natCast_mul 3 t)
      _ = (Real.exp 3) ^ t := by rw [Real.exp_mul]
  have hM : 1 ≤ M := by
    dsimp [M]
    exact le_max_left _ _
  have hMbound : K ^ (2 : ℕ) ≤ M ^ t := by
    calc
      K ^ (2 : ℕ) ≤ M := by
        dsimp [M]
        exact le_max_right _ _
      _ = M ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ M ^ t := Real.rpow_le_rpow_of_exponent_le hM ht1
  have hpoly :
      K ^ (2 : ℕ) * t ^ (3 : ℕ) ≤ (M * Real.exp 3) ^ t := by
    calc
      K ^ (2 : ℕ) * t ^ (3 : ℕ) ≤
          M ^ t * (Real.exp 3) ^ t := by
        exact mul_le_mul hMbound ht_cube (by positivity) (by positivity)
      _ = (M * Real.exp 3) ^ t := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
  have hcombined :
      ((r ^ (2 * d : ℕ))⁻¹) ^ (2 : ℕ) *
          K ^ (2 : ℕ) * t ^ (2 : ℕ) * s ≤
        (M * Real.exp 3) ^ t * (a ^ L) ^ t := by
    have hleft :
        ((r ^ (2 * d : ℕ))⁻¹) ^ (2 : ℕ) * K ^ (2 : ℕ) *
            t ^ (2 : ℕ) * s ≤
          ((r ^ (2 * d : ℕ))⁻¹) ^ (2 : ℕ) * K ^ (2 : ℕ) *
            t ^ (3 : ℕ) := by
      have hnonneg : 0 ≤
          ((r ^ (2 * d : ℕ))⁻¹) ^ (2 : ℕ) * K ^ (2 : ℕ) *
            t ^ (2 : ℕ) := by positivity
      calc
        _ ≤ ((r ^ (2 * d : ℕ))⁻¹) ^ (2 : ℕ) * K ^ (2 : ℕ) *
            t ^ (2 : ℕ) * t :=
          mul_le_mul_of_nonneg_left hs_le_t hnonneg
        _ = ((r ^ (2 * d : ℕ))⁻¹) ^ (2 : ℕ) * K ^ (2 : ℕ) *
            t ^ (3 : ℕ) := by ring
    calc
      ((r ^ (2 * d : ℕ))⁻¹) ^ (2 : ℕ) * K ^ (2 : ℕ) *
          t ^ (2 : ℕ) * s ≤
        ((r ^ (2 * d : ℕ))⁻¹) ^ (2 : ℕ) * K ^ (2 : ℕ) *
          t ^ (3 : ℕ) := hleft
      _ ≤ (a ^ (L * t)) * (M * Real.exp 3) ^ t := by
        have hnonneg : 0 ≤ K ^ (2 : ℕ) * t ^ (3 : ℕ) := by positivity
        calc
          ((r ^ (2 * d : ℕ))⁻¹) ^ (2 : ℕ) * K ^ (2 : ℕ) *
              t ^ (3 : ℕ) ≤
            a ^ (L * t) * K ^ (2 : ℕ) * t ^ (3 : ℕ) := by
              simpa [mul_assoc] using
                (mul_le_mul_of_nonneg_right hRbound hnonneg)
          _ ≤ a ^ (L * t) * (M * Real.exp 3) ^ t := by
            have ha_nonneg : 0 ≤ a ^ (L * t) :=
              Real.rpow_nonneg (by positivity) _
            calc
              a ^ (L * t) * K ^ (2 : ℕ) * t ^ (3 : ℕ) =
                  a ^ (L * t) * (K ^ (2 : ℕ) * t ^ (3 : ℕ)) := by ring
              _ ≤ a ^ (L * t) * (M * Real.exp 3) ^ t :=
                mul_le_mul_of_nonneg_left hpoly ha_nonneg
      _ = (M * Real.exp 3) ^ t * (a ^ L) ^ t := by
        rw [Real.rpow_mul (by positivity : 0 ≤ a)]
        ring
  calc
    s * (8 * (pBiasedHypercontractiveEta q 4 ^ (2 * d : ℕ))⁻¹ *
        q * (1 - q) * u / ε) ^ (2 : ℕ) =
        ((r ^ (2 * d : ℕ))⁻¹) ^ (2 : ℕ) * K ^ (2 : ℕ) *
          t ^ (2 : ℕ) * s := by
      dsimp [r, K, t, B]
      ring
    _ ≤ (M * Real.exp 3) ^ t * (a ^ L) ^ t := hcombined
    _ = ((M * Real.exp 3) * (a ^ L)) ^ t := by
      symm
      rw [Real.mul_rpow (by positivity) (by positivity)]
    _ = (((max 1 ((8 * q * (1 - q)) ^ (2 : ℕ))) * Real.exp 3) *
          ((pBiasedHypercontractiveEta q 4)⁻¹ ^
            (4 * (8 * q * (1 - q) + 1)))) ^ (u / ε) := by
      dsimp [M, a, L, K, t, r, B]
      have hKexpr : 8 * (q * (1 - q)) = 8 * q * (1 - q) := by ring
      rw [hKexpr]

/-- **Friedgut's junta theorem, p-biased**, with explicit parameters: for
`d = ⌈8q(1-q)(as(F)+1)/ε⌉` and some `τ > 0`, the family `G` obtained by rounding onto the
coordinates `J` of influence `≥ τ` satisfies `μ(F ∆ G) ≤ ε`, depends only on `J`, and `|J|` is
bounded both by `as(F) / τ` and by an explicit expression in `d`, `q`, `ε` and `as(F)`. -/
theorem exists_pBiasedFriedgutThresholdJunta
    {n : ℕ} (q ε : ℝ) (F : Finset (Boolean.BooleanCube n))
    (hq0 : 0 < q) (hq1 : q < 1) (hε : 0 < ε) :
    ∃ d : ℕ, ∃ τ : ℝ, ∃ J : Finset (Fin n),
      ∃ G : Finset (Boolean.BooleanCube n),
        0 < d ∧
        d = Nat.ceil (8 * q * (1 - q) *
          (averageSensitivity n q F + 1) / ε) ∧
        0 < τ ∧
        J = Finset.univ.filter (fun i : Fin n =>
          τ ≤ cubeInfluenceBool n q (familyIndicator F) i) ∧
        G = pBiasedFourierThresholdFamily q J (familyIndicator F) ∧
        biasedFamilyWeight n q (F ∆ G) ≤ ε ∧
        (J.card : ℝ) ≤ averageSensitivity n q F / τ ∧
        (J.card : ℝ) ≤ averageSensitivity n q F *
          (8 * (pBiasedHypercontractiveEta q 4 ^ (2 * d : ℕ))⁻¹ *
            q * (1 - q) *
            (averageSensitivity n q F + 1) / ε) ^ (2 : ℕ) ∧
        ∀ ⦃x y : Boolean.BooleanCube n⦄,
          (∀ i ∈ J, x i = y i) → (x ∈ G ↔ y ∈ G) := by
  let B : ℝ := q * (1 - q)
  let s : ℝ := averageSensitivity n q F
  let ρ : ℝ := pBiasedHypercontractiveEta q 4
  let d : ℕ := Nat.ceil (8 * B * (s + 1) / ε)
  let R : ℝ := (ρ ^ (2 * d : ℕ))⁻¹
  let τ : ℝ := (ε / (8 * R * B * (s + 1))) ^ (2 : ℕ)
  have hB : 0 < B := by
    dsimp [B]
    positivity
  have hs : 0 ≤ s := by
    dsimp [s]
    exact averageSensitivity_nonneg_of_mem_Icc n q F hq0.le hq1.le
  have hρ : 0 < ρ := by
    dsimp [ρ]
    exact pBiasedHypercontractiveEta_four_pos q hq0 hq1
  have hd_choice :
      0 < d ∧ 4 * B * s / (d : ℝ) ≤ ε / 2 := by
    dsimp [d]
    exact pBiasedFriedgut_degree_choice B s ε hB hs hε
  have hτ_choice :
      0 < τ ∧ 4 * R * B * Real.sqrt τ * s ≤ ε / 2 := by
    dsimp [τ]
    exact pBiasedFriedgut_threshold_choice ρ B s ε d hρ hB hs hε
  have hdegree :
      4 * (q * (1 - q)) * averageSensitivity n q F / (d : ℝ) ≤ ε / 2 := by
    simpa [B, s] using hd_choice.2
  have hnoise :
      4 * (pBiasedHypercontractiveEta q 4 ^ (2 * d : ℕ))⁻¹ *
          (q * (1 - q)) * Real.sqrt τ * averageSensitivity n q F ≤ ε / 2 := by
    simpa [R, B, s, ρ] using hτ_choice.2
  obtain ⟨J, G, hJ, hG, herror, hcard, hcard', hdepends⟩ :=
    pBiasedFriedgutThresholdJunta_of_parameters q ε τ F d hq0 hq1
      hτ_choice.1 hd_choice.1 hdegree hnoise
  have hcard_explicit :
      (J.card : ℝ) ≤ averageSensitivity n q F *
        (8 * (pBiasedHypercontractiveEta q 4 ^ (2 * d : ℕ))⁻¹ *
          q * (1 - q) * (averageSensitivity n q F + 1) / ε) ^ (2 : ℕ) := by
    have hτ_formula :
        τ = (ε /
          (8 * (pBiasedHypercontractiveEta q 4 ^ (2 * d : ℕ))⁻¹ *
            q * (1 - q) * (averageSensitivity n q F + 1))) ^ (2 : ℕ) := by
      dsimp [τ, R, B, s, ρ]
      congr 1
      ring
    rw [hτ_formula] at hcard'
    calc
      (J.card : ℝ) ≤ averageSensitivity n q F /
          (ε /
            (8 * (pBiasedHypercontractiveEta q 4 ^ (2 * d : ℕ))⁻¹ *
              q * (1 - q) * (averageSensitivity n q F + 1))) ^ (2 : ℕ) := hcard'
      _ = averageSensitivity n q F *
          (8 * (pBiasedHypercontractiveEta q 4 ^ (2 * d : ℕ))⁻¹ *
            q * (1 - q) * (averageSensitivity n q F + 1) / ε) ^ (2 : ℕ) := by
        have hρpos : 0 < pBiasedHypercontractiveEta q 4 :=
          pBiasedHypercontractiveEta_four_pos q hq0 hq1
        have hden_pos : 0 <
            8 * (pBiasedHypercontractiveEta q 4 ^ (2 * d : ℕ))⁻¹ *
              q * (1 - q) * (averageSensitivity n q F + 1) := by
          positivity
        field_simp [ne_of_gt hden_pos, ne_of_gt hε]
  have hd_eq :
      d = Nat.ceil (8 * q * (1 - q) *
        (averageSensitivity n q F + 1) / ε) := by
    dsimp [d, B, s]
    apply congrArg Nat.ceil
    ring
  exact ⟨d, τ, J, G, hd_choice.1, hd_eq, hτ_choice.1, hJ, hG, herror,
    hcard', hcard_explicit, hdepends⟩

/-- `exists_pBiasedFriedgutThresholdJunta` for `ε ≤ 1`, with the size bound
`|J| ≤ C_q^((as(F)+1)/ε)`, where `C_q = max(1, (8q(1-q))²) · e³ · η^(-4(8q(1-q)+1))` and
`η = pBiasedHypercontractiveEta q 4` depend only on `q`. -/
theorem exists_pBiasedFriedgutThresholdJunta_with_dimension
    {n : ℕ} (q ε : ℝ) (F : Finset (Boolean.BooleanCube n))
    (hq0 : 0 < q) (hq1 : q < 1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ d : ℕ, ∃ τ : ℝ, ∃ J : Finset (Fin n),
      ∃ G : Finset (Boolean.BooleanCube n),
        d = Nat.ceil (8 * q * (1 - q) *
          (averageSensitivity n q F + 1) / ε) ∧
        0 < d ∧
        0 < τ ∧
        J = Finset.univ.filter (fun i : Fin n =>
          τ ≤ cubeInfluenceBool n q (familyIndicator F) i) ∧
        G = pBiasedFourierThresholdFamily q J (familyIndicator F) ∧
        biasedFamilyWeight n q (F ∆ G) ≤ ε ∧
        (J.card : ℝ) ≤ averageSensitivity n q F / τ ∧
        (J.card : ℝ) ≤
          (((max 1 ((8 * q * (1 - q)) ^ (2 : ℕ))) * Real.exp 3) *
            ((pBiasedHypercontractiveEta q 4)⁻¹ ^
              (4 * (8 * q * (1 - q) + 1)))) ^
            ((averageSensitivity n q F + 1) / ε) ∧
        ∀ ⦃x y : Boolean.BooleanCube n⦄,
          (∀ i ∈ J, x i = y i) → (x ∈ G ↔ y ∈ G) := by
  obtain ⟨d, τ, J, G, hd, hd_eq, hτ, hJ, hG, herror, hcard, hcard_explicit,
      hdepends⟩ := exists_pBiasedFriedgutThresholdJunta q ε F hq0 hq1 hε
  have hs : 0 ≤ averageSensitivity n q F :=
    averageSensitivity_nonneg_of_mem_Icc n q F hq0.le hq1.le
  have hu : 1 ≤ (averageSensitivity n q F + 1) / ε := by
    apply (le_div_iff₀ hε).2
    nlinarith [hs, hε1]
  have hdim := pBiasedFriedgut_explicit_dimension_le q ε
    (averageSensitivity n q F) (averageSensitivity n q F + 1) d
      hq0 hq1 hε hε1 hs (by linarith) hu (by simpa using hd_eq)
  exact ⟨d, τ, J, G, hd_eq, hd, hτ, hJ, hG, herror, hcard,
    hcard_explicit.trans hdim, hdepends⟩

/-- **Friedgut's junta theorem, p-biased**: for `0 < q < 1` and `ε > 0`, there are a set `J` of
coordinates and a family `G` depending only on `J` with `μ(F ∆ G) ≤ ε` and
`|J| ≤ C_q^(as(F)/ε)`, where `as(F)` is the average sensitivity and `C_q` is the constant of
`exists_pBiasedFriedgutThresholdJunta_with_dimension`. -/
theorem exists_pBiasedFriedgutJunta
    {n : ℕ} (q ε : ℝ) (F : Finset (Boolean.BooleanCube n))
    (hq0 : 0 < q) (hq1 : q < 1) (hε : 0 < ε) :
    ∃ J : Finset (Fin n), ∃ G : Finset (Boolean.BooleanCube n),
      biasedFamilyWeight n q (F ∆ G) ≤ ε ∧
      (J.card : ℝ) ≤
        (((max 1 ((8 * q * (1 - q)) ^ (2 : ℕ))) * Real.exp 3) *
          ((pBiasedHypercontractiveEta q 4)⁻¹ ^
            (4 * (8 * q * (1 - q) + 1)))) ^
          (averageSensitivity n q F / ε) ∧
      ∀ ⦃x y : Boolean.BooleanCube n⦄,
        (∀ i ∈ J, x i = y i) → (x ∈ G ↔ y ∈ G) := by
  let B : ℝ := q * (1 - q)
  let s : ℝ := averageSensitivity n q F
  let r : ℝ := pBiasedHypercontractiveEta q 4
  let C : ℝ :=
    ((max 1 ((8 * q * (1 - q)) ^ (2 : ℕ))) * Real.exp 3) *
      ((pBiasedHypercontractiveEta q 4)⁻¹ ^
        (4 * (8 * q * (1 - q) + 1)))
  have hB : 0 < B := by
    dsimp [B]
    positivity
  have hs0 : 0 ≤ s := by
    dsimp [s]
    exact averageSensitivity_nonneg_of_mem_Icc n q F hq0.le hq1.le
  have hr : 0 < r := by
    dsimp [r]
    exact pBiasedHypercontractiveEta_four_pos q hq0 hq1
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hweight := biasedFamilyWeight_mem_Icc n q F hq0.le hq1.le
  have hvariance := pBiasedFamilyIndicator_variance_le_bias_mul_sensitivity
    q F hq0 hq1
  have hsymm_empty :
      F ∆ (∅ : Finset (Boolean.BooleanCube n)) = F := by
    ext x
    simp [Finset.mem_symmDiff]
  have hconstant_dimension :
      (0 : ℝ) ≤ C ^ (s / ε) := Real.rpow_nonneg hC.le _
  by_cases hε1 : ε ≤ 1
  · by_cases hsmall : 2 * B * s ≤ ε
    · by_cases hμ : biasedFamilyWeight n q F ≤ 1 / 2
      · have hhalf :
            biasedFamilyWeight n q F / 2 ≤
              biasedFamilyWeight n q F *
                (1 - biasedFamilyWeight n q F) := by
          have hfactor : (1 / 2 : ℝ) ≤ 1 - biasedFamilyWeight n q F := by
            linarith
          have hmul := mul_le_mul_of_nonneg_left hfactor hweight.1
          nlinarith
        have hμ_two : biasedFamilyWeight n q F ≤ 2 * B * s := by
          nlinarith [hhalf, hvariance]
        have hμ_error : biasedFamilyWeight n q F ≤ ε :=
          hμ_two.trans hsmall
        refine ⟨∅, ∅, ?_, ?_, ?_⟩
        · rw [hsymm_empty]
          exact hμ_error
        · simpa using hconstant_dimension
        · intro x y hxy
          simp
      · have hμ_large : 1 / 2 < biasedFamilyWeight n q F :=
          lt_of_not_ge hμ
        have hcomp_half :
            1 - biasedFamilyWeight n q F ≤ 1 / 2 := by
          linarith
        have hcomp_nonneg :
            0 ≤ 1 - biasedFamilyWeight n q F := by
          linarith [hweight.2]
        have hhalf :
            (1 - biasedFamilyWeight n q F) / 2 ≤
              (1 - biasedFamilyWeight n q F) *
                (1 - (1 - biasedFamilyWeight n q F)) := by
          have hfactor :
              (1 / 2 : ℝ) ≤ 1 - (1 - biasedFamilyWeight n q F) := by
            linarith
          have hmul := mul_le_mul_of_nonneg_left hfactor hcomp_nonneg
          nlinarith
        have hprod :
            (1 - biasedFamilyWeight n q F) *
                (1 - (1 - biasedFamilyWeight n q F)) =
              biasedFamilyWeight n q F *
                (1 - biasedFamilyWeight n q F) := by
          ring
        have hcomp_two : 1 - biasedFamilyWeight n q F ≤ 2 * B * s := by
          nlinarith [hhalf, hprod, hvariance]
        have hcomp_error : 1 - biasedFamilyWeight n q F ≤ ε :=
          hcomp_two.trans hsmall
        refine ⟨∅, Finset.univ, ?_, ?_, ?_⟩
        · rw [biasedFamilyWeight_symmDiff_univ]
          exact hcomp_error
        · simpa using hconstant_dimension
        · intro x y hxy
          simp
    · have hlarge : ε < 2 * B * s := lt_of_not_ge hsmall
      have htwoB : 2 * B ≤ 1 := by
        dsimp [B]
        nlinarith [sq_nonneg (q - (1 / 2 : ℝ))]
      have hs : 0 < s := by
        by_contra hs'
        have hsle : s ≤ 0 := le_of_not_gt hs'
        have hprod : 2 * B * s ≤ 0 := by
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hsle
        linarith
      have hεs : ε < s := by
        have hmul : 2 * B * s ≤ s := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right htwoB hs.le
        exact hlarge.trans_le hmul
      have ht : 1 ≤ s / ε := by
        apply le_of_lt
        apply (lt_div_iff₀ hε).2
        simpa using hεs
      let d : ℕ := Nat.ceil (8 * B * s / ε)
      let R : ℝ := (r ^ (2 * d : ℕ))⁻¹
      let τ : ℝ := (ε / (8 * R * B * s)) ^ (2 : ℕ)
      have hd_choice :
          0 < d ∧ 4 * B * s / (d : ℝ) ≤ ε / 2 := by
        dsimp [d]
        exact pBiasedFriedgut_degree_choice_exact B s ε hB hs hε
      have hτ_choice :
          0 < τ ∧ 4 * R * B * Real.sqrt τ * s ≤ ε / 2 := by
        dsimp [τ]
        exact pBiasedFriedgut_threshold_choice_exact r B s ε d hr hB hs hε
      have hdegree :
          4 * (q * (1 - q)) * averageSensitivity n q F / (d : ℝ) ≤ ε / 2 := by
        simpa [B, s] using hd_choice.2
      have hnoise :
          4 * (pBiasedHypercontractiveEta q 4 ^ (2 * d : ℕ))⁻¹ *
              (q * (1 - q)) * Real.sqrt τ * averageSensitivity n q F ≤ ε / 2 := by
        simpa [R, B, s, r] using hτ_choice.2
      obtain ⟨J, G, -, -, herror, -, hcard', hdepends⟩ :=
        pBiasedFriedgutThresholdJunta_of_parameters q ε τ F d hq0 hq1
          hτ_choice.1 hd_choice.1 hdegree hnoise
      have hcard_explicit :
          (J.card : ℝ) ≤ s *
            (8 * (pBiasedHypercontractiveEta q 4 ^ (2 * d : ℕ))⁻¹ *
              q * (1 - q) * s / ε) ^ (2 : ℕ) := by
        have hτ_formula :
            τ = (ε /
              (8 * (pBiasedHypercontractiveEta q 4 ^ (2 * d : ℕ))⁻¹ *
                q * (1 - q) * averageSensitivity n q F)) ^ (2 : ℕ) := by
          dsimp [τ, R, B, s, r]
          congr 1
          ring
        rw [hτ_formula] at hcard'
        calc
          (J.card : ℝ) ≤ averageSensitivity n q F /
              (ε /
                (8 * (pBiasedHypercontractiveEta q 4 ^ (2 * d : ℕ))⁻¹ *
                  q * (1 - q) * averageSensitivity n q F)) ^ (2 : ℕ) := hcard'
          _ = s *
              (8 * (pBiasedHypercontractiveEta q 4 ^ (2 * d : ℕ))⁻¹ *
                q * (1 - q) * s / ε) ^ (2 : ℕ) := by
            have hden_pos : 0 <
                8 * (pBiasedHypercontractiveEta q 4 ^ (2 * d : ℕ))⁻¹ *
                  q * (1 - q) * averageSensitivity n q F := by
              positivity
            field_simp [ne_of_gt hden_pos, ne_of_gt hε]
            dsimp [s]
      have hd_eq :
          d = Nat.ceil (8 * q * (1 - q) *
            (averageSensitivity n q F) / ε) := by
        dsimp [d, B, s]
        apply congrArg Nat.ceil
        ring
      have hdim := pBiasedFriedgut_explicit_dimension_le q ε
        (averageSensitivity n q F) (averageSensitivity n q F) d
        hq0 hq1 hε hε1 hs0 (le_rfl) ht (by simpa using hd_eq)
      refine ⟨J, G, herror, ?_, hdepends⟩
      exact (hcard_explicit.trans hdim).trans_eq (by rfl)
  · have h1ε : 1 ≤ ε := le_of_not_ge hε1
    have hμ_error : biasedFamilyWeight n q F ≤ ε :=
      hweight.2.trans h1ε
    refine ⟨∅, ∅, ?_, ?_, ?_⟩
    · rw [hsymm_empty]
      exact hμ_error
    · simpa using hconstant_dimension
    · intro x y hxy
      simp

end
end Boolean.PBiasedLowDegreeInfluence
