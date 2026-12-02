import Boolean.PBiased.RussoMargulis
import UniqueGames.KMS.BiasedLongCode.Transport
import Mathlib.Tactic

/-!
# KMS: rounding a junta by conditional majority

This file formalizes the finite product-measure step that follows Friedgut's junta theorem in
the soundness analysis of the appendix of Khot–Minzer–Safra (2-to-2 Games to Independent Set via
the Biased Long Code). A Boolean family is viewed on a product of a junta trace (the inside
coordinate) and its outside extension; the conditional-majority family `thresholdFamily` keeps
the traces whose extension mass exceeds a threshold. Keeping the two coordinates separate makes
the factor-four loss between the `1/2` and `3/4` thresholds explicit.

## Main results

* `productFamilyMass_symmDiff_thresholdFamily_le`: the `1/2`-majority is the closest family
  among those constant on outside fibers;
* `majorityThreeQuarter_close`, `majorityThreeQuarter_close_cube`: the `(1/2)`-to-`(3/4)`
  rounding estimate, with loss factor `5`;
* `majorityThreeQuarter_nonempty_cube`: the `3/4`-threshold family is nonempty when the family
  has mass at least `ε / 2` and is `ε / 20`-close to its `1/2`-majority;
* `extensionMass_block_ge_three_quarter_of_focus_enlargement` and
  `residualFamily_ge_five_eighths_of_three_quarter`: for a monotone family, setting the
  coordinates added to the junta to `true` keeps conditional mass at least `3/4`, and then
  fixing the low-influence middle coordinates to `false` keeps it at least `5/8`.
-/

open scoped BigOperators symmDiff
open BigOperators Finset

namespace UniqueGames.KMS
namespace FriedgutRounding
open Boolean

noncomputable section

/-- The real-valued indicator of a finite family. -/
def productIndicator {α : Type*} [DecidableEq α]
    (F : Finset α) (x : α) : ℝ :=
  if x ∈ F then 1 else 0

/-- Mass of a family in a finite product with separate inside and outside weights. -/
def productFamilyMass {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (wInside : α → ℝ) (wOutside : β → ℝ)
    (F : Finset (α × β)) : ℝ :=
  ∑ a : α, ∑ b : β,
    productIndicator F (a, b) * (wInside a * wOutside b)

/-- The outside mass of a family at one fixed inside trace. -/
def extensionMass {α β : Type*} [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (wOutside : β → ℝ) (F : Finset (α × β)) (a : α) : ℝ :=
  ∑ b : β, productIndicator F (a, b) * wOutside b

open Classical in
/-- The weighted mass, at inside trace `a`, of the points `((a, b), c)` whose membership in `F`
changes when the middle Boolean coordinate `b` is flipped. -/
noncomputable def productCoordinateBoundaryMass
    {α γ : Type*} [Fintype γ] [DecidableEq α] [DecidableEq γ]
    (wInside : α → ℝ) (wMiddle : Bool → ℝ) (wOutside : γ → ℝ)
    (F : Finset ((α × Bool) × γ)) (a : α) : ℝ :=
  ∑ b : Bool, ∑ c : γ,
    if (((a, b), c) ∈ F) ≠ (((a, !b), c) ∈ F) then
      wInside a * wMiddle b * wOutside c
    else 0

open Classical in
/-- The loss from averaging one Boolean coordinate to fixing it to `false` is
    bounded by the weighted boundary crossing that coordinate, normalized by
    the weight of the retained inside trace. -/
lemma extensionMass_sub_fixedFalse_abs_le_boundary_div
    {α γ : Type*} [Fintype γ] [DecidableEq α] [DecidableEq γ]
    (wInside : α → ℝ) (wMiddle : Bool → ℝ) (wOutside : γ → ℝ)
    (hMiddle : ∀ b, 0 ≤ wMiddle b)
    (hMiddle_sum : ∑ b : Bool, wMiddle b = 1)
    (hOutside : ∀ c, 0 ≤ wOutside c)
    (F : Finset ((α × Bool) × γ)) (a : α)
    (hInside : 0 < wInside a) :
    |(∑ b : Bool, wMiddle b * extensionMass wOutside F (a, b)) -
        extensionMass wOutside F (a, false)| ≤
      productCoordinateBoundaryMass wInside wMiddle wOutside F a /
        wInside a := by
  have hsum : wMiddle true + wMiddle false = 1 := by
    simpa only [Fintype.sum_bool] using hMiddle_sum
  have htrue_le : wMiddle true ≤ 1 := by
    nlinarith [hMiddle false]
  have hdiff :
      (∑ b : Bool, wMiddle b * extensionMass wOutside F (a, b)) -
          extensionMass wOutside F (a, false) =
        wMiddle true *
          (extensionMass wOutside F (a, true) -
            extensionMass wOutside F (a, false)) := by
    rw [Fintype.sum_bool]
    calc
      wMiddle true * extensionMass wOutside F (a, true) +
          wMiddle false * extensionMass wOutside F (a, false) -
          extensionMass wOutside F (a, false) =
          wMiddle true * extensionMass wOutside F (a, true) +
            wMiddle false * extensionMass wOutside F (a, false) -
            (wMiddle true + wMiddle false) *
              extensionMass wOutside F (a, false) := by
        rw [hsum]
        ring
      _ = wMiddle true *
          (extensionMass wOutside F (a, true) -
            extensionMass wOutside F (a, false)) := by
        ring
  have hboundary :
      productCoordinateBoundaryMass wInside wMiddle wOutside F a =
        wInside a *
          ∑ c : γ,
            if (((a, true), c) ∈ F) ≠ (((a, false), c) ∈ F) then
              wOutside c else 0 := by
    unfold productCoordinateBoundaryMass
    calc
      (∑ b : Bool, ∑ c : γ,
          if (((a, b), c) ∈ F) ≠ (((a, !b), c) ∈ F) then
            wInside a * wMiddle b * wOutside c else 0) =
          ∑ c : γ, ∑ b : Bool,
            if (((a, b), c) ∈ F) ≠ (((a, !b), c) ∈ F) then
              wInside a * wMiddle b * wOutside c else 0 := by
            rw [Finset.sum_comm]
      _ = ∑ c : γ,
          wInside a *
            (if (((a, true), c) ∈ F) ≠ (((a, false), c) ∈ F) then
              (wMiddle true + wMiddle false) * wOutside c else 0) := by
            apply Finset.sum_congr rfl
            intro c _
            rw [Fintype.sum_bool]
            by_cases ht : ((a, true), c) ∈ F <;>
              by_cases hf : ((a, false), c) ∈ F <;>
              simp [ht, hf] <;> ring
      _ = wInside a *
          ∑ c : γ,
            if (((a, true), c) ∈ F) ≠ (((a, false), c) ∈ F) then
              wOutside c else 0 := by
            rw [hsum]
            simp only [one_mul]
            exact (Finset.mul_sum (Finset.univ : Finset γ)
              (fun c : γ =>
                if (((a, true), c) ∈ F) ≠ (((a, false), c) ∈ F) then
                  wOutside c else 0) (wInside a)).symm
  have hpoint :
      ∀ c : γ,
        |(productIndicator F ((a, true), c) -
            productIndicator F ((a, false), c)) * wOutside c| ≤
          if (((a, true), c) ∈ F) ≠ (((a, false), c) ∈ F) then
            wOutside c else 0 := by
    intro c
    by_cases ht : ((a, true), c) ∈ F <;>
      by_cases hf : ((a, false), c) ∈ F <;>
      simp [productIndicator, ht, hf, abs_of_nonneg (hOutside c)]
  have hbound :
      |extensionMass wOutside F (a, true) -
          extensionMass wOutside F (a, false)| ≤
        ∑ c : γ,
          if (((a, true), c) ∈ F) ≠ (((a, false), c) ∈ F) then
            wOutside c else 0 := by
    unfold extensionMass
    calc
      |(∑ c : γ, productIndicator F ((a, true), c) * wOutside c) -
          ∑ c : γ, productIndicator F ((a, false), c) * wOutside c| =
        |∑ c : γ,
          (productIndicator F ((a, true), c) -
            productIndicator F ((a, false), c)) * wOutside c| := by
          congr 1
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro c _
          ring
      _ ≤ ∑ c : γ,
          |(productIndicator F ((a, true), c) -
            productIndicator F ((a, false), c)) * wOutside c| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c : γ,
          if (((a, true), c) ∈ F) ≠ (((a, false), c) ∈ F) then
            wOutside c else 0 := by
          apply Finset.sum_le_sum
          intro c _
          exact hpoint c
  have htail_nonneg :
      0 ≤ ∑ c : γ,
          if (((a, true), c) ∈ F) ≠ (((a, false), c) ∈ F) then
            wOutside c else 0 := by
    apply Finset.sum_nonneg
    intro c _
    split_ifs
    · exact hOutside c
    · exact le_rfl
  calc
    |(∑ b : Bool, wMiddle b * extensionMass wOutside F (a, b)) -
        extensionMass wOutside F (a, false)| =
        wMiddle true *
          |extensionMass wOutside F (a, true) -
            extensionMass wOutside F (a, false)| := by
      rw [hdiff, abs_mul, abs_of_nonneg (hMiddle true)]
    _ ≤ wMiddle true *
          ∑ c : γ,
            if (((a, true), c) ∈ F) ≠ (((a, false), c) ∈ F) then
              wOutside c else 0 :=
      mul_le_mul_of_nonneg_left hbound (hMiddle true)
    _ ≤ ∑ c : γ,
          if (((a, true), c) ∈ F) ≠ (((a, false), c) ∈ F) then
            wOutside c else 0 := by
      nlinarith
    _ = productCoordinateBoundaryMass wInside wMiddle wOutside F a /
        wInside a := by
      rw [hboundary]
      field_simp

/-- The numerical estimate behind the paper's conditional-loss bound: for `1/4 ≤ p' ≤ 1/2` and
`2 ≤ k`, `3/4 - 2^(-10k) p'^(-(2k+1)) (1 - p')^(-(2k+1)) ≥ 5/8`. -/
lemma paperConditionalLossEndpoint
    (p' : ℝ) (k : ℕ)
    (hp_lower : (1 : ℝ) / 4 ≤ p')
    (hp_upper : p' ≤ (1 : ℝ) / 2)
    (hk : 2 ≤ k) :
    (3 : ℝ) / 4 -
        ((2 : ℝ) ^ (10 * k))⁻¹ *
          (p' ^ (2 * k + 1))⁻¹ *
          ((1 - p') ^ (2 * k + 1))⁻¹ ≥
      (5 : ℝ) / 8 := by
  have hp_pos : 0 < p' := lt_of_lt_of_le (by norm_num) hp_lower
  have hq_lower : (1 : ℝ) / 2 ≤ 1 - p' := by
    linarith
  have hq_pos : 0 < 1 - p' := lt_of_lt_of_le (by norm_num) hq_lower
  let m : ℕ := 2 * k + 1
  have hp_pow : ((1 : ℝ) / 4) ^ m ≤ p' ^ m :=
    pow_le_pow_left₀ (by norm_num) hp_lower m
  have hq_pow : ((1 : ℝ) / 2) ^ m ≤ (1 - p') ^ m :=
    pow_le_pow_left₀ (by norm_num) hq_lower m
  have hp_inv : (p' ^ m)⁻¹ ≤ (((1 : ℝ) / 4) ^ m)⁻¹ := by
    exact (inv_le_inv₀ (pow_pos hp_pos m) (by positivity)).2 hp_pow
  have hq_inv : ((1 - p') ^ m)⁻¹ ≤ (((1 : ℝ) / 2) ^ m)⁻¹ := by
    exact (inv_le_inv₀ (pow_pos hq_pos m) (by positivity)).2 hq_pow
  have hfactor :
      ((2 : ℝ) ^ (10 * k))⁻¹ *
          (p' ^ m)⁻¹ *
          ((1 - p') ^ m)⁻¹ ≤
        ((2 : ℝ) ^ (10 * k))⁻¹ *
          (((1 : ℝ) / 4) ^ m)⁻¹ *
          (((1 : ℝ) / 2) ^ m)⁻¹ := by
    gcongr
  have hpower :
      ((2 : ℝ) ^ (10 * k))⁻¹ *
          (((1 : ℝ) / 4) ^ m)⁻¹ *
          (((1 : ℝ) / 2) ^ m)⁻¹ ≤
        (1 : ℝ) / 32 := by
    dsimp [m] at *
    have hfour :
        (((1 : ℝ) / 4) ^ (2 * k + 1))⁻¹ =
          (4 : ℝ) ^ (2 * k + 1) := by
      rw [one_div, inv_pow, inv_inv]
    have htwo :
        (((1 : ℝ) / 2) ^ (2 * k + 1))⁻¹ =
          (2 : ℝ) ^ (2 * k + 1) := by
      rw [one_div, inv_pow, inv_inv]
    rw [hfour, htwo]
    have hfour' :
        (4 : ℝ) ^ (2 * k + 1) =
          (2 : ℝ) ^ (2 * (2 * k + 1)) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, pow_mul]
    rw [hfour']
    have hpowprod :
        (2 : ℝ) ^ (2 * (2 * k + 1)) * (2 : ℝ) ^ (2 * k + 1) =
          (2 : ℝ) ^ (2 * (2 * k + 1) + (2 * k + 1)) := by
      exact (pow_add (2 : ℝ) (2 * (2 * k + 1)) (2 * k + 1)).symm
    calc
      ((2 : ℝ) ^ (10 * k))⁻¹ *
            (2 : ℝ) ^ (2 * (2 * k + 1)) *
            (2 : ℝ) ^ (2 * k + 1) =
          ((2 : ℝ) ^ (10 * k))⁻¹ *
            ((2 : ℝ) ^ (2 * (2 * k + 1)) *
              (2 : ℝ) ^ (2 * k + 1)) := by ring
      _ = ((2 : ℝ) ^ (10 * k))⁻¹ *
            (2 : ℝ) ^ (2 * (2 * k + 1) + (2 * k + 1)) := by
        rw [hpowprod]
      _ = ((2 : ℝ) ^ (10 * k))⁻¹ * (2 : ℝ) ^ (6 * k + 3) := by
        congr 2
        ring
      _ ≤ (1 : ℝ) / 32 := by
        have hexp : 6 * k + 3 + (4 * k - 3) = 10 * k := by
          omega
        have hpowfactor :
            (2 : ℝ) ^ (10 * k) =
              (2 : ℝ) ^ (6 * k + 3) * (2 : ℝ) ^ (4 * k - 3) := by
          rw [← pow_add, hexp]
        have hsmall : (32 : ℝ) ≤ (2 : ℝ) ^ (4 * k - 3) := by
          have height : 5 ≤ 4 * k - 3 := by omega
          have hpow : (2 : ℝ) ^ 5 ≤ (2 : ℝ) ^ (4 * k - 3) :=
            pow_le_pow_right₀ (by norm_num) height
          norm_num at hpow ⊢
          exact hpow
        have hmul :
            32 * (2 : ℝ) ^ (6 * k + 3) ≤ (2 : ℝ) ^ (10 * k) := by
          rw [hpowfactor]
          nlinarith [hsmall,
            (show 0 ≤ (2 : ℝ) ^ (6 * k + 3) by positivity)]
        have hden : 0 < (2 : ℝ) ^ (10 * k) := by positivity
        rw [show ((2 : ℝ) ^ (10 * k))⁻¹ * (2 : ℝ) ^ (6 * k + 3) =
            (2 : ℝ) ^ (6 * k + 3) / (2 : ℝ) ^ (10 * k) by
              rw [div_eq_mul_inv]
              ring]
        apply (div_le_iff₀ hden).2
        nlinarith [hmul]
  have hloss :
      ((2 : ℝ) ^ (10 * k))⁻¹ *
          (p' ^ m)⁻¹ *
          ((1 - p') ^ m)⁻¹ ≤
        (1 : ℝ) / 32 :=
    hfactor.trans hpower
  dsimp [m] at hloss
  nlinarith

/-- The estimate of `paperConditionalLossEndpoint` with the extra factor `2k` (the multiplicity
from the boundary-to-influence comparison):
`3/4 - 2k · 2^(-10k) p'^(-(2k+1)) (1 - p')^(-(2k+1)) ≥ 5/8`. -/
lemma paperConditionalLossEndpointWithTwoK
    (p' : ℝ) (k : ℕ)
    (hp_lower : (1 : ℝ) / 4 ≤ p')
    (hp_upper : p' ≤ (1 : ℝ) / 2)
    (hk : 2 ≤ k) :
    (3 : ℝ) / 4 -
        ((2 * k : ℕ) : ℝ) * ((2 : ℝ) ^ (10 * k))⁻¹ *
          (p' ^ (2 * k + 1))⁻¹ *
          ((1 - p') ^ (2 * k + 1))⁻¹ ≥
      (5 : ℝ) / 8 := by
  have hp_pos : 0 < p' := lt_of_lt_of_le (by norm_num) hp_lower
  have hq_lower : (1 : ℝ) / 2 ≤ 1 - p' := by
    linarith
  have hq_pos : 0 < 1 - p' := lt_of_lt_of_le (by norm_num) hq_lower
  let m : ℕ := 2 * k + 1
  have hp_pow : ((1 : ℝ) / 4) ^ m ≤ p' ^ m :=
    pow_le_pow_left₀ (by norm_num) hp_lower m
  have hq_pow : ((1 : ℝ) / 2) ^ m ≤ (1 - p') ^ m :=
    pow_le_pow_left₀ (by norm_num) hq_lower m
  have hp_inv : (p' ^ m)⁻¹ ≤ (((1 : ℝ) / 4) ^ m)⁻¹ := by
    exact (inv_le_inv₀ (pow_pos hp_pos m) (by positivity)).2 hp_pow
  have hq_inv : ((1 - p') ^ m)⁻¹ ≤ (((1 : ℝ) / 2) ^ m)⁻¹ := by
    exact (inv_le_inv₀ (pow_pos hq_pos m) (by positivity)).2 hq_pow
  have hfactor :
      ((2 * k : ℕ) : ℝ) * ((2 : ℝ) ^ (10 * k))⁻¹ *
          (p' ^ m)⁻¹ *
          ((1 - p') ^ m)⁻¹ ≤
        ((2 * k : ℕ) : ℝ) * ((2 : ℝ) ^ (10 * k))⁻¹ *
          (((1 : ℝ) / 4) ^ m)⁻¹ *
          (((1 : ℝ) / 2) ^ m)⁻¹ := by
    gcongr
  have hpower :
      ((2 * k : ℕ) : ℝ) * ((2 : ℝ) ^ (10 * k))⁻¹ *
          (((1 : ℝ) / 4) ^ m)⁻¹ *
          (((1 : ℝ) / 2) ^ m)⁻¹ ≤
        (1 : ℝ) / 8 := by
    dsimp [m] at *
    have hfour :
        (((1 : ℝ) / 4) ^ (2 * k + 1))⁻¹ =
          (4 : ℝ) ^ (2 * k + 1) := by
      rw [one_div, inv_pow, inv_inv]
    have htwo :
        (((1 : ℝ) / 2) ^ (2 * k + 1))⁻¹ =
          (2 : ℝ) ^ (2 * k + 1) := by
      rw [one_div, inv_pow, inv_inv]
    rw [hfour, htwo]
    have hfour' :
        (4 : ℝ) ^ (2 * k + 1) =
          (2 : ℝ) ^ (2 * (2 * k + 1)) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, pow_mul]
    rw [hfour']
    have hpowprod :
        (2 : ℝ) ^ (2 * (2 * k + 1)) * (2 : ℝ) ^ (2 * k + 1) =
          (2 : ℝ) ^ (2 * (2 * k + 1) + (2 * k + 1)) := by
      exact (pow_add (2 : ℝ) (2 * (2 * k + 1)) (2 * k + 1)).symm
    calc
      ((2 * k : ℕ) : ℝ) * ((2 : ℝ) ^ (10 * k))⁻¹ *
            (2 : ℝ) ^ (2 * (2 * k + 1)) *
            (2 : ℝ) ^ (2 * k + 1) =
          ((2 * k : ℕ) : ℝ) * ((2 : ℝ) ^ (10 * k))⁻¹ *
            ((2 : ℝ) ^ (2 * (2 * k + 1)) *
              (2 : ℝ) ^ (2 * k + 1)) := by ring
      _ = ((2 * k : ℕ) : ℝ) * ((2 : ℝ) ^ (10 * k))⁻¹ *
            (2 : ℝ) ^ (6 * k + 3) := by
        rw [hpowprod]
        congr 2
        ring
      _ = ((2 * k : ℕ) : ℝ) *
            (2 : ℝ) ^ (6 * k + 3) / (2 : ℝ) ^ (10 * k) := by
        rw [div_eq_mul_inv]
        ring
      _ ≤ (1 : ℝ) / 8 := by
        have hlin : (16 * (k : ℝ)) ≤ (2 : ℝ) ^ (4 * k - 3) := by
          have hpowlin : ∀ j : ℕ, 2 ≤ j →
              (16 * (j : ℝ)) ≤ (2 : ℝ) ^ (4 * j - 3) := by
            intro j hj
            induction j, hj using Nat.le_induction with
            | base =>
                norm_num
            | succ j hj ih =>
                have hexp : 4 * (j + 1) - 3 = (4 * j - 3) + 4 := by
                  omega
                rw [hexp, pow_add]
                norm_num [Nat.cast_add] at ⊢
                have hpow_16 : (16 : ℝ) ≤ (2 : ℝ) ^ (4 * j - 3) := by
                  have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
                    (show 4 ≤ 4 * j - 3 by omega)
                  norm_num at hpow ⊢
                  exact hpow
                nlinarith [ih]
          exact hpowlin k hk
        have hexp : 10 * k = (6 * k + 3) + (4 * k - 3) := by
          omega
        have hpowfactor :
            (2 : ℝ) ^ (10 * k) =
              (2 : ℝ) ^ (6 * k + 3) * (2 : ℝ) ^ (4 * k - 3) := by
          rw [hexp, pow_add]
        have hmul :
            (16 * (k : ℝ)) * (2 : ℝ) ^ (6 * k + 3) ≤
              (2 : ℝ) ^ (10 * k) := by
          rw [hpowfactor]
          calc
            (16 * (k : ℝ)) * (2 : ℝ) ^ (6 * k + 3) =
                (2 : ℝ) ^ (6 * k + 3) * (16 * (k : ℝ)) := by ring
            _ ≤ (2 : ℝ) ^ (6 * k + 3) * (2 : ℝ) ^ (4 * k - 3) :=
              mul_le_mul_of_nonneg_left hlin (by positivity)
        have hden : 0 < (2 : ℝ) ^ (10 * k) := by positivity
        apply (div_le_iff₀ hden).2
        norm_num [Nat.cast_mul] at ⊢
        nlinarith [hmul]
  dsimp [m] at hfactor
  have hloss :
      ((2 * k : ℕ) : ℝ) * ((2 : ℝ) ^ (10 * k))⁻¹ *
          (p' ^ (2 * k + 1))⁻¹ *
          ((1 - p') ^ (2 * k + 1))⁻¹ ≤
        (1 : ℝ) / 8 :=
    hfactor.trans hpower
  nlinarith

open Classical in
/-- The number of `true` coordinates of `z`. -/
def boolSupportCard {m : ℕ} (z : Fin m → Bool) : ℕ :=
  (Finset.univ.filter (fun i => z i = true)).card

open Classical in
lemma boolSupportCard_flip_add_one {m : ℕ} (i : Fin m) (z : Fin m → Bool)
    (hi : z i = true) :
    boolSupportCard (Boolean.flipCoord i z) + 1 = boolSupportCard z := by
  let support : Finset (Fin m) :=
    Finset.univ.filter (fun j => z j = true)
  have hi_support : i ∈ support := by
    simp [support, hi]
  have hflip_support :
      Finset.univ.filter (fun j => (Boolean.flipCoord i z) j = true) =
        support.erase i := by
    ext j
    by_cases hji : j = i
    · subst j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      change (Function.update z i (!z i) i = true) ↔ _
      rw [Function.update_self]
      simp [hi]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      change (Function.update z i (!z i) j = true) ↔ _
      rw [Function.update_of_ne hji]
      constructor
      · intro hzj
        exact ⟨hji, by simpa [support] using hzj⟩
      · intro hjmem
        simpa [support] using hjmem.2
  dsimp [boolSupportCard]
  rw [hflip_support, Finset.card_erase_add_one hi_support]

open Classical in
lemma exists_minimal_boolBoundary
    {m : ℕ} (F : Finset (Fin m → Bool))
    (hzero : (fun _ : Fin m => false) ∉ F) (hF : F.Nonempty) :
    ∃ z ∈ F, ∃ i : Fin m, z i = true ∧
      Boolean.flipCoord i z ∉ F := by
  obtain ⟨z, hzF, hzmin⟩ := Finset.exists_min_image F boolSupportCard hF
  have hz_ne_zero : z ≠ (fun _ : Fin m => false) := by
    intro hz
    exact hzero (hz ▸ hzF)
  have htrue : ∃ i : Fin m, z i = true := by
    by_contra h
    push Not at h
    apply hz_ne_zero
    funext i
    cases hzi : z i with
    | false => simp
    | true => exact False.elim (h i hzi)
  obtain ⟨i, hi⟩ := htrue
  by_cases hboundary : Boolean.flipCoord i z ∉ F
  · exact ⟨z, hzF, i, hi, hboundary⟩
  · have hflipF : Boolean.flipCoord i z ∈ F := by
      exact Classical.byContradiction hboundary
    have hle : boolSupportCard z ≤ boolSupportCard (Boolean.flipCoord i z) :=
      hzmin _ hflipF
    have hcard := boolSupportCard_flip_add_one i z hi
    omega

open Classical in
lemma exists_boolBoundary_below
    {m : ℕ} (F : Finset (Fin m → Bool))
    (hzero : (fun _ : Fin m => false) ∉ F)
    (z : Fin m → Bool) (hzF : z ∈ F) :
    ∃ y ∈ F, y ≤ z ∧ ∃ i : Fin m, y i = true ∧
      Boolean.flipCoord i y ∉ F := by
  let U := F.filter (fun y : Fin m → Bool => y ≤ z)
  have hU : U.Nonempty := by
    exact ⟨z, Finset.mem_filter.mpr ⟨hzF, le_rfl⟩⟩
  have hUzero : (fun _ : Fin m => false) ∉ U := by
    intro h
    exact hzero (Finset.mem_filter.mp h).1
  obtain ⟨y, hyU, i, hi, hflipU⟩ :=
    exists_minimal_boolBoundary U hUzero hU
  have hyF : y ∈ F := (Finset.mem_filter.mp hyU).1
  have hyz : y ≤ z := (Finset.mem_filter.mp hyU).2
  have hflip_le : Boolean.flipCoord i y ≤ z := by
    intro j
    by_cases hji : j = i
    · subst j
      simp [Boolean.flipCoord, hi]
    · have hcoord := hyz j
      simp [Boolean.flipCoord, Function.update_of_ne hji]
      exact hcoord
  have hflipF : Boolean.flipCoord i y ∉ F := by
    intro hflip
    apply hflipU
    exact Finset.mem_filter.mpr ⟨hflip, hflip_le⟩
  exact ⟨y, hyF, hyz, i, hi, hflipF⟩

open Classical in
/-- The `w`-mass of the lower boundary of `F`: the points `z ∈ F` having a coordinate `i` with
`z i = true` such that flipping `i` leaves `F`. -/
def boolBoundaryMass {m : ℕ} (w : (Fin m → Bool) → ℝ)
    (F : Finset (Fin m → Bool)) : ℝ :=
  ∑ z : Fin m → Bool,
    if z ∈ F ∧ ∃ i : Fin m, z i = true ∧
        Boolean.flipCoord i z ∉ F then w z else 0

open Classical in
/-- The `w`-mass of the points `z ∈ F` with `z i = true` such that flipping coordinate `i`
leaves `F`. -/
def boolCoordinateBoundaryMass {m : ℕ} (w : (Fin m → Bool) → ℝ)
    (F : Finset (Fin m → Bool)) (i : Fin m) : ℝ :=
  ∑ z : Fin m → Bool,
    if z ∈ F ∧ z i = true ∧ Boolean.flipCoord i z ∉ F then w z else 0

open Classical in
lemma boolCoordinateBoundaryMass_le_coordinateInfluence
    (m : ℕ) (q : ℝ) (F : Finset (Boolean.BooleanCube m)) (i : Fin m)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    boolCoordinateBoundaryMass
        (fun z => Boolean.MultilinearPoly.cubeWeight m q z) F i ≤
      RussoMargulis.coordinateInfluence m q F i := by
  unfold boolCoordinateBoundaryMass RussoMargulis.coordinateInfluence
  apply Finset.sum_le_sum
  intro z _
  by_cases hboundary : z ∈ F ∧ z i = true ∧ Boolean.flipCoord i z ∉ F
  · have hexact : RussoMargulis.exactlyOneMembership F z
        (Boolean.flipCoord i z) := Or.inl ⟨hboundary.1, hboundary.2.2⟩
    simp [hboundary, hexact]
  · have hweight : 0 ≤ Boolean.MultilinearPoly.cubeWeight m q z :=
      Boolean.MultilinearPoly.cubeWeight_nonneg m hq0 hq1 z
    by_cases hexact : RussoMargulis.exactlyOneMembership F z
        (Boolean.flipCoord i z)
    · simp [hboundary, hexact, hweight]
    · simp [hboundary, hexact]

open Classical in
lemma boolBoundaryMass_le_sum_coordinateBoundaryMass
    {m : ℕ} (w : (Fin m → Bool) → ℝ)
    (hw : ∀ z, 0 ≤ w z) (F : Finset (Fin m → Bool)) :
    boolBoundaryMass w F ≤
      ∑ i : Fin m, boolCoordinateBoundaryMass w F i := by
  have hpoint : ∀ z : Fin m → Bool,
      (if z ∈ F ∧ ∃ i : Fin m, z i = true ∧
          Boolean.flipCoord i z ∉ F then w z else 0) ≤
        ∑ i : Fin m,
          (if z ∈ F ∧ z i = true ∧ Boolean.flipCoord i z ∉ F then
            w z else 0) := by
    intro z
    by_cases hboundary : z ∈ F ∧ ∃ i : Fin m, z i = true ∧
        Boolean.flipCoord i z ∉ F
    · obtain ⟨hzF, i, hi, hflip⟩ := hboundary
      rw [ite_eq_left ⟨hzF, ⟨i, hi, hflip⟩⟩]
      calc
        w z = (if z ∈ F ∧ z i = true ∧ Boolean.flipCoord i z ∉ F then
            w z else 0) := by
              rw [ite_eq_left ⟨hzF, hi, hflip⟩]
        _ ≤ ∑ j : Fin m,
            (if z ∈ F ∧ z j = true ∧ Boolean.flipCoord j z ∉ F then
              w z else 0) := by
          refine Finset.single_le_sum
            (s := (Finset.univ : Finset (Fin m)))
            (f := fun j : Fin m =>
              if z ∈ F ∧ z j = true ∧ Boolean.flipCoord j z ∉ F then
                w z else 0) ?_ (Finset.mem_univ i)
          intro j _
          split_ifs
          · exact hw z
          · exact le_rfl
    · rw [ite_eq_right hboundary]
      apply Finset.sum_nonneg
      intro i _
      split_ifs
      · exact hw z
      · exact le_rfl
  unfold boolBoundaryMass
  calc
    ∑ z : Fin m → Bool,
        (if z ∈ F ∧ ∃ i : Fin m, z i = true ∧
            Boolean.flipCoord i z ∉ F then w z else 0) ≤
      ∑ z : Fin m → Bool,
        ∑ i : Fin m,
          (if z ∈ F ∧ z i = true ∧ Boolean.flipCoord i z ∉ F then
            w z else 0) :=
      Finset.sum_le_sum (fun z _ => hpoint z)
    _ = ∑ i : Fin m, boolCoordinateBoundaryMass w F i := by
      rw [Finset.sum_comm]
      rfl

open Classical in
lemma weightedBoolMass_sub_false_le_boundary_div
    {m : ℕ} (w : (Fin m → Bool) → ℝ)
    (hw : ∀ z, 0 ≤ w z)
    (hw_sum : ∑ z : Fin m → Bool, w z = 1)
    (wmin : ℝ) (hwmin_pos : 0 < wmin)
    (hwmin : ∀ z, wmin ≤ w z)
    (F : Finset (Fin m → Bool))
    (hmono : ∀ ⦃z₁ z₂ : Fin m → Bool⦄, z₁ ∈ F → z₁ ≤ z₂ → z₂ ∈ F) :
    |(∑ z : Fin m → Bool, w z * productIndicator F z) -
        productIndicator F (fun _ : Fin m => false)| ≤
      boolBoundaryMass w F / wmin := by
  have hboundary_nonneg : 0 ≤ boolBoundaryMass w F := by
    unfold boolBoundaryMass
    apply Finset.sum_nonneg
    intro z _
    split_ifs
    · exact hw z
    · exact le_rfl
  by_cases hzero : (fun _ : Fin m => false) ∈ F
  · have hall : ∀ z : Fin m → Bool, z ∈ F := by
      intro z
      apply hmono hzero
      intro i
      cases z i <;> simp
    have hmass :
        ∑ z : Fin m → Bool, w z * productIndicator F z =
          ∑ z : Fin m → Bool, w z := by
      apply Finset.sum_congr rfl
      intro z _
      simp [productIndicator, hall z]
    rw [hmass, hw_sum]
    simp [productIndicator, hzero,
      div_nonneg hboundary_nonneg (le_of_lt hwmin_pos)]
  · by_cases hF : F.Nonempty
    · obtain ⟨z, hzF, i, hi, hflip⟩ :=
        exists_minimal_boolBoundary F hzero hF
      have hboundary : w z ≤ boolBoundaryMass w F := by
        calc
          w z = (if z ∈ F ∧ ∃ j : Fin m, z j = true ∧
              Boolean.flipCoord j z ∉ F then w z else 0) := by
                rw [ite_eq_left ⟨hzF, ⟨i, hi, hflip⟩⟩]
          _ ≤ boolBoundaryMass w F := by
            unfold boolBoundaryMass
            refine Finset.single_le_sum
              (s := (Finset.univ : Finset (Fin m → Bool)))
              (f := fun y : Fin m → Bool =>
                if y ∈ F ∧ ∃ j : Fin m, y j = true ∧
                    Boolean.flipCoord j y ∉ F then w y else 0) ?_
              (Finset.mem_univ z)
            intro y _
            split_ifs
            · exact hw y
            · exact le_rfl
      have hmass_nonneg :
          0 ≤ ∑ z : Fin m → Bool, w z * productIndicator F z := by
        apply Finset.sum_nonneg
        intro y _
        by_cases hy : y ∈ F
        · simp [productIndicator, hy, hw y]
        · simp [productIndicator, hy]
      have hmass_le_one :
          ∑ z : Fin m → Bool, w z * productIndicator F z ≤ 1 := by
        rw [← hw_sum]
        apply Finset.sum_le_sum
        intro y _
        by_cases hy : y ∈ F
        · simp [productIndicator, hy]
        · simp [productIndicator, hy, hw y]
      have hone_le : (1 : ℝ) ≤ w z / wmin := by
        apply (le_div_iff₀ hwmin_pos).2
        simpa using hwmin z
      have hmass_boundary :
          ∑ z : Fin m → Bool, w z * productIndicator F z ≤
            boolBoundaryMass w F / wmin :=
        hmass_le_one.trans
          (hone_le.trans
            (div_le_div_of_nonneg_right hboundary (le_of_lt hwmin_pos)))
      have hzeroIndicator :
          productIndicator F (fun _ : Fin m => false) = 0 := by
        simp [productIndicator, hzero]
      rw [hzeroIndicator, sub_zero, abs_of_nonneg hmass_nonneg]
      exact hmass_boundary
    · have hnotmem : ∀ z : Fin m → Bool, z ∉ F := by
        intro z hz
        exact hF ⟨z, hz⟩
      simp [productIndicator, boolBoundaryMass, hnotmem]

open Classical in
/-- The lower-boundary mass (`boolBoundaryMass`) of the middle-block fibers of `F` at inside
trace `a`, weighted by the inside and outside weights. -/
def productBlockBoundaryMass
    {α γ : Type*} [Fintype γ] [DecidableEq α] [DecidableEq γ]
    {m : ℕ} (wInside : α → ℝ) (wMiddle : (Fin m → Bool) → ℝ)
    (wOutside : γ → ℝ) (F : Finset ((α × (Fin m → Bool)) × γ)) (a : α) : ℝ :=
  ∑ c : γ, wOutside c *
    (wInside a *
      boolBoundaryMass wMiddle
        (Finset.univ.filter (fun z : Fin m → Bool => ((a, z), c) ∈ F)))

open Classical in
/-- The coordinate-`i` lower-boundary mass (`boolCoordinateBoundaryMass`) of the middle-block
fibers of `F` at inside trace `a`, weighted by the inside and outside weights. -/
def productBlockCoordinateBoundaryMass
    {α γ : Type*} [Fintype γ] [DecidableEq α] [DecidableEq γ]
    {m : ℕ} (wInside : α → ℝ) (wMiddle : (Fin m → Bool) → ℝ)
    (wOutside : γ → ℝ) (F : Finset ((α × (Fin m → Bool)) × γ))
    (a : α) (i : Fin m) : ℝ :=
  ∑ c : γ, wOutside c *
    (wInside a *
      boolCoordinateBoundaryMass wMiddle
        (Finset.univ.filter (fun z : Fin m → Bool => ((a, z), c) ∈ F)) i)

/-! ### Old/middle/tail coordinate blocks

The enlargement argument works with three coordinate blocks: the old trace, the newly added
coordinates, and the remaining tail. The following equivalences make this reindexing of the
coordinates explicit before any influence sum is compared with the conditional boundary.
-/

/-- A Boolean assignment on `(A ⊕ M) ⊕ G` is the same as its three restrictions to `A`, `M`
and `G`. -/
def nestedSplitPiEquiv {A M G : Type*} :
    ((A ⊕ M) ⊕ G → Bool) ≃
      ((A → Bool) × (M → Bool)) × (G → Bool) where
  toFun f :=
    ((fun a => f (Sum.inl (Sum.inl a)),
      fun m => f (Sum.inl (Sum.inr m))), fun g => f (Sum.inr g))
  invFun z := fun s =>
    match s with
    | Sum.inl (Sum.inl a) => z.1.1 a
    | Sum.inl (Sum.inr m) => z.1.2 m
    | Sum.inr g => z.2 g
  left_inv f := by
    funext s
    cases s with
    | inl s =>
      cases s with
      | inl a => rfl
      | inr m => rfl
    | inr g => rfl
  right_inv z := by
    rcases z with ⟨⟨a, m⟩, g⟩
    rfl

/-- Split an assignment on `Fin n` into its old, middle and tail blocks along the reindexing
`e`. -/
def productAssignmentEquiv {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s) :
    (Fin n → Bool) ≃ ((Fin r → Bool) × (Fin m → Bool)) × (Fin s → Bool) :=
  (Equiv.arrowCongr e (Equiv.refl Bool)).trans nestedSplitPiEquiv

/-! The paper's focus enlargement is a partition of the old and outside
coordinates.  These finite types keep that partition explicit, so later
averages can be transported without expanding the Boolean square. -/

/-- The coordinates belonging to `s`, as a type. -/
abbrev finsetMember (n : ℕ) (s : Finset (Fin n)) :=
  {i : Fin n // i ∈ (s : Set (Fin n))}

/-- The coordinates outside `s`, as a type. -/
abbrev finsetOutside (n : ℕ) (s : Finset (Fin n)) :=
  {i : Fin n // i ∉ (s : Set (Fin n))}

/-- The middle block of the focus enlargement: coordinates outside `pSet` that lie in `dSet`. -/
abbrev focusMiddle (n : ℕ) (pSet dSet : Finset (Fin n)) :=
  {x : finsetOutside n pSet // (x : Fin n) ∈ (dSet : Set (Fin n))}

/-- The tail block of the focus enlargement: coordinates outside both `pSet` and `dSet`. -/
abbrev focusTail (n : ℕ) (pSet dSet : Finset (Fin n)) :=
  {x : finsetOutside n pSet // (x : Fin n) ∉ (dSet : Set (Fin n))}

/-- The coordinates outside `jSet` that lie in `pSet`. -/
abbrev outsideOld (n : ℕ) (jSet pSet : Finset (Fin n)) :=
  {x : finsetOutside n jSet // (x : Fin n) ∈ (pSet : Set (Fin n))}

/-- The middle block seen from outside `jSet`: coordinates outside `jSet` and `pSet` that lie in
`dSet`. -/
abbrev outsideMiddle (n : ℕ) (jSet pSet dSet : Finset (Fin n)) :=
  {x : {y : finsetOutside n jSet // (y : Fin n) ∉ (pSet : Set (Fin n))} //
    (x : Fin n) ∈ (dSet : Set (Fin n))}

/-- The tail block seen from outside `jSet`: coordinates outside `jSet`, `pSet` and `dSet`. -/
abbrev outsideTail (n : ℕ) (jSet pSet dSet : Finset (Fin n)) :=
  {x : {y : finsetOutside n jSet // (y : Fin n) ∉ (pSet : Set (Fin n))} //
    (x : Fin n) ∉ (dSet : Set (Fin n))}

/-- Reassociation of a triple sum type, `A ⊕ (B ⊕ C) ≃ (A ⊕ B) ⊕ C`. -/
def sumAssoc' {A B C : Type*} : A ⊕ (B ⊕ C) ≃ (A ⊕ B) ⊕ C where
  toFun x := match x with
    | Sum.inl a => Sum.inl (Sum.inl a)
    | Sum.inr bc => match bc with
      | Sum.inl b => Sum.inl (Sum.inr b)
      | Sum.inr c => Sum.inr c
  invFun x := match x with
    | Sum.inl ab => match ab with
      | Sum.inl a => Sum.inl a
      | Sum.inr b => Sum.inr (Sum.inl b)
    | Sum.inr c => Sum.inr (Sum.inr c)
  left_inv x := by
    cases x with
    | inl a => rfl
    | inr bc => cases bc <;> rfl
  right_inv x := by
    cases x with
    | inl ab => cases ab <;> rfl
    | inr c => rfl

/-- The partition of `Fin n` into the old block `pSet`, the middle block (`dSet` outside `pSet`)
and the tail. -/
def fullThreeCarrier (n : ℕ) (pSet dSet : Finset (Fin n)) :
    Fin n ≃
      ((finsetMember n pSet ⊕ focusMiddle n pSet dSet) ⊕
        focusTail n pSet dSet) := by
  let ep : Fin n ≃ finsetMember n pSet ⊕ finsetOutside n pSet :=
    (Equiv.Set.sumCompl (pSet : Set (Fin n))).symm
  let ec : finsetOutside n pSet ≃
      focusMiddle n pSet dSet ⊕ focusTail n pSet dSet := by
    exact (Equiv.Set.sumCompl
      ({x : finsetOutside n pSet | (x : Fin n) ∈ (dSet : Set (Fin n))} : Set _)).symm
  let core := ep.trans (Equiv.sumCongr (Equiv.refl _) ec)
  let assoc :
      (finsetMember n pSet ⊕
        (focusMiddle n pSet dSet ⊕ focusTail n pSet dSet)) ≃
      ((finsetMember n pSet ⊕ focusMiddle n pSet dSet) ⊕
        focusTail n pSet dSet) :=
    sumAssoc'
  exact core.trans assoc

/-- The partition of the coordinates outside `jSet` into the part in `pSet`, the middle block
(`dSet` outside `pSet`) and the tail. -/
def outsideThreeCarrier (n : ℕ) (jSet pSet dSet : Finset (Fin n)) :
    finsetOutside n jSet ≃
      ((outsideOld n jSet pSet ⊕ outsideMiddle n jSet pSet dSet) ⊕
        outsideTail n jSet pSet dSet) := by
  let pcomp : Set (finsetOutside n jSet) :=
    {x | (x : Fin n) ∈ (pSet : Set (Fin n))}
  let ep : finsetOutside n jSet ≃
      {x : finsetOutside n jSet // (x : Fin n) ∈ (pSet : Set (Fin n))} ⊕
        {x : finsetOutside n jSet // (x : Fin n) ∉ (pSet : Set (Fin n))} := by
    exact (Equiv.Set.sumCompl (pcomp : Set (finsetOutside n jSet))).symm
  let ec :
      {x : finsetOutside n jSet // (x : Fin n) ∉ (pSet : Set (Fin n))} ≃
        {x : {y : finsetOutside n jSet // (y : Fin n) ∉ (pSet : Set (Fin n))} //
            (x : Fin n) ∈ (dSet : Set (Fin n))} ⊕
        {x : {y : finsetOutside n jSet // (y : Fin n) ∉ (pSet : Set (Fin n))} //
            (x : Fin n) ∉ (dSet : Set (Fin n))} := by
    exact (Equiv.Set.sumCompl
      ({x : {y : finsetOutside n jSet // (y : Fin n) ∉ (pSet : Set (Fin n))} |
        (x : Fin n) ∈ (dSet : Set (Fin n))} : Set _)).symm
  let core := ep.trans (Equiv.sumCongr (Equiv.refl _) ec)
  let assoc :
      ({x : finsetOutside n jSet // (x : Fin n) ∈ (pSet : Set (Fin n))} ⊕
        ({x : {y : finsetOutside n jSet // (y : Fin n) ∉ (pSet : Set (Fin n))} //
            (x : Fin n) ∈ (dSet : Set (Fin n))} ⊕
          {x : {y : finsetOutside n jSet // (y : Fin n) ∉ (pSet : Set (Fin n))} //
            (x : Fin n) ∉ (dSet : Set (Fin n))})) ≃
      ((outsideOld n jSet pSet ⊕ outsideMiddle n jSet pSet dSet) ⊕
        outsideTail n jSet pSet dSet) :=
    sumAssoc'
  exact core.trans assoc

/-- `fullThreeCarrier` with each block enumerated by a `Fin` type. -/
def fullThreeFinEquiv (n : ℕ) (pSet dSet : Finset (Fin n)) :
    Fin n ≃
      ((Fin (Fintype.card (finsetMember n pSet)) ⊕
          Fin (Fintype.card (focusMiddle n pSet dSet))) ⊕
        Fin (Fintype.card (focusTail n pSet dSet))) := by
  let carrier := fullThreeCarrier n pSet dSet
  exact carrier.trans (Equiv.sumCongr
    (Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _))
    (Fintype.equivFin _))

/-- `outsideThreeCarrier` with each block enumerated by a `Fin` type. -/
def outsideThreeFinEquiv (n : ℕ) (jSet pSet dSet : Finset (Fin n)) :
    finsetOutside n jSet ≃
      ((Fin (Fintype.card (outsideOld n jSet pSet)) ⊕
          Fin (Fintype.card (outsideMiddle n jSet pSet dSet))) ⊕
        Fin (Fintype.card (outsideTail n jSet pSet dSet))) := by
  let carrier := outsideThreeCarrier n jSet pSet dSet
  exact carrier.trans (Equiv.sumCongr
    (Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _))
    (Fintype.equivFin _))

/-- Split an assignment on `Fin n` into its old, middle and tail blocks along
`fullThreeFinEquiv`. -/
def fullThreeAssignmentEquiv (n : ℕ) (pSet dSet : Finset (Fin n)) :
    (Fin n → Bool) ≃
      (((Fin (Fintype.card (finsetMember n pSet)) → Bool) ×
          (Fin (Fintype.card (focusMiddle n pSet dSet)) → Bool)) ×
        (Fin (Fintype.card (focusTail n pSet dSet)) → Bool)) :=
  (Equiv.arrowCongr (fullThreeFinEquiv n pSet dSet) (Equiv.refl Bool)).trans
    nestedSplitPiEquiv

/-- Split an assignment on the coordinates outside `jSet` into its three blocks along
`outsideThreeFinEquiv`. -/
def outsideThreeAssignmentEquiv (n : ℕ) (jSet pSet dSet : Finset (Fin n)) :
    (finsetOutside n jSet → Bool) ≃
      (((Fin (Fintype.card (outsideOld n jSet pSet)) → Bool) ×
          (Fin (Fintype.card (outsideMiddle n jSet pSet dSet)) → Bool)) ×
        (Fin (Fintype.card (outsideTail n jSet pSet dSet)) → Bool)) :=
  (Equiv.arrowCongr (outsideThreeFinEquiv n jSet pSet dSet) (Equiv.refl Bool)).trans
    nestedSplitPiEquiv

/-- For `jSet ⊆ pSet`, the middle block outside `pSet` is the same set of coordinates as the
middle block outside `jSet`. -/
def focusMiddleEquivOutsideMiddle
    (n : ℕ) (jSet pSet dSet : Finset (Fin n)) (hJP : jSet ⊆ pSet) :
    focusMiddle n pSet dSet ≃ outsideMiddle n jSet pSet dSet where
  toFun x :=
    ⟨⟨⟨x.1, by
        intro hi
        exact x.1.property (hJP (Finset.mem_coe.mp hi))⟩, x.1.property⟩, x.2⟩
  invFun x := ⟨⟨x.1.1, x.1.2⟩, x.2⟩
  left_inv x := by
    rfl
  right_inv x := by
    rfl

/-- For `jSet ⊆ pSet`, the tail block outside `pSet` is the same set of coordinates as the tail
block outside `jSet`. -/
def focusTailEquivOutsideTail
    (n : ℕ) (jSet pSet dSet : Finset (Fin n)) (hJP : jSet ⊆ pSet) :
    focusTail n pSet dSet ≃ outsideTail n jSet pSet dSet where
  toFun x :=
    ⟨⟨⟨x.1, by
        intro hi
        exact x.1.property (hJP (Finset.mem_coe.mp hi))⟩, x.1.property⟩, x.2⟩
  invFun x := ⟨⟨x.1.1, x.1.2⟩, x.2⟩
  left_inv x := by
    rfl
  right_inv x := by
    rfl

/-- The partition of `Fin n` into old, middle and tail blocks, with the middle and tail blocks
enumerated as in `outsideThreeFinEquiv`, so that it is compatible with the split of the
coordinates outside `jSet`. -/
def fullThreeFinEquivOnOutside
    (n : ℕ) (jSet pSet dSet : Finset (Fin n)) (hJP : jSet ⊆ pSet) :
    Fin n ≃
      ((Fin (Fintype.card (finsetMember n pSet)) ⊕
          Fin (Fintype.card (outsideMiddle n jSet pSet dSet))) ⊕
        Fin (Fintype.card (outsideTail n jSet pSet dSet))) := by
  let eMiddle := focusMiddleEquivOutsideMiddle n jSet pSet dSet hJP
  let eTail := focusTailEquivOutsideTail n jSet pSet dSet hJP
  let eOld : finsetMember n pSet ≃ Fin (Fintype.card (finsetMember n pSet)) :=
    Fintype.equivFin _
  let eM : focusMiddle n pSet dSet ≃
      Fin (Fintype.card (outsideMiddle n jSet pSet dSet)) :=
    eMiddle.trans (Fintype.equivFin _)
  let eT : focusTail n pSet dSet ≃
      Fin (Fintype.card (outsideTail n jSet pSet dSet)) :=
    eTail.trans (Fintype.equivFin _)
  let eBlocks :
      ((finsetMember n pSet ⊕ focusMiddle n pSet dSet) ⊕
        focusTail n pSet dSet) ≃
      ((Fin (Fintype.card (finsetMember n pSet)) ⊕
          Fin (Fintype.card (outsideMiddle n jSet pSet dSet))) ⊕
        Fin (Fintype.card (outsideTail n jSet pSet dSet))) :=
    Equiv.sumCongr (Equiv.sumCongr eOld eM) eT
  exact (fullThreeCarrier n pSet dSet).trans eBlocks

lemma fullThreeFinEquivOnOutside_old_mem
    (n : ℕ) (jSet pSet dSet : Finset (Fin n)) (hJP : jSet ⊆ pSet)
    (i : Fin (Fintype.card (finsetMember n pSet))) :
    (fullThreeFinEquivOnOutside n jSet pSet dSet hJP).symm
        (Sum.inl (Sum.inl i)) ∈ pSet := by
  simp [fullThreeFinEquivOnOutside, fullThreeCarrier, sumAssoc']
  rw [Equiv.Set.sumCompl_apply_inl]
  exact (Fintype.equivFin (finsetMember n pSet)).symm i |>.property

lemma fullThreeFinEquivOnOutside_middle_not_mem
    (n : ℕ) (jSet pSet dSet : Finset (Fin n)) (hJP : jSet ⊆ pSet)
    (i : Fin (Fintype.card (outsideMiddle n jSet pSet dSet))) :
    (fullThreeFinEquivOnOutside n jSet pSet dSet hJP).symm
        (Sum.inl (Sum.inr i)) ∉ pSet := by
  simp [fullThreeFinEquivOnOutside, fullThreeCarrier, sumAssoc']
  rw [Equiv.Set.sumCompl_apply_inr]
  exact (focusMiddleEquivOutsideMiddle n jSet pSet dSet hJP).symm
    ((Fintype.equivFin (outsideMiddle n jSet pSet dSet)).symm i) |>.1.property

lemma fullThreeFinEquivOnOutside_middle_mem
    (n : ℕ) (jSet pSet dSet : Finset (Fin n)) (hJP : jSet ⊆ pSet)
    (i : Fin (Fintype.card (outsideMiddle n jSet pSet dSet))) :
    (fullThreeFinEquivOnOutside n jSet pSet dSet hJP).symm
        (Sum.inl (Sum.inr i)) ∈ dSet := by
  simp [fullThreeFinEquivOnOutside, fullThreeCarrier, sumAssoc']
  rw [Equiv.Set.sumCompl_apply_inr]
  exact (focusMiddleEquivOutsideMiddle n jSet pSet dSet hJP).symm
    ((Fintype.equivFin (outsideMiddle n jSet pSet dSet)).symm i) |>.property

lemma fullThreeFinEquivOnOutside_tail_not_mem
    (n : ℕ) (jSet pSet dSet : Finset (Fin n)) (hJP : jSet ⊆ pSet)
    (i : Fin (Fintype.card (outsideTail n jSet pSet dSet))) :
    (fullThreeFinEquivOnOutside n jSet pSet dSet hJP).symm
        (Sum.inr i) ∉ pSet := by
  simp [fullThreeFinEquivOnOutside, fullThreeCarrier, sumAssoc']
  rw [Equiv.Set.sumCompl_apply_inr]
  exact (focusTailEquivOutsideTail n jSet pSet dSet hJP).symm
    ((Fintype.equivFin (outsideTail n jSet pSet dSet)).symm i) |>.1.property

lemma fullThreeFinEquivOnOutside_tail_not_mem_d
    (n : ℕ) (jSet pSet dSet : Finset (Fin n)) (hJP : jSet ⊆ pSet)
    (i : Fin (Fintype.card (outsideTail n jSet pSet dSet))) :
    (fullThreeFinEquivOnOutside n jSet pSet dSet hJP).symm
        (Sum.inr i) ∉ dSet := by
  simp [fullThreeFinEquivOnOutside, fullThreeCarrier, sumAssoc']
  rw [Equiv.Set.sumCompl_apply_inr]
  exact (focusTailEquivOutsideTail n jSet pSet dSet hJP).symm
    ((Fintype.equivFin (outsideTail n jSet pSet dSet)).symm i) |>.property

lemma outsideThreeAssignmentEquiv_middle_eval
    (n : ℕ) (jSet pSet dSet : Finset (Fin n)) (hJP : jSet ⊆ pSet)
    (y : finsetOutside n jSet → Bool)
    (i : Fin (Fintype.card (outsideMiddle n jSet pSet dSet))) :
    (outsideThreeAssignmentEquiv n jSet pSet dSet y).1.2 i =
      y ⟨(fullThreeFinEquivOnOutside n jSet pSet dSet hJP).symm
          (Sum.inl (Sum.inr i)), by
        intro hi
        exact (fullThreeFinEquivOnOutside_middle_not_mem n jSet pSet dSet hJP i)
          (hJP hi)⟩ := by
  have hcarrier :
      (outsideThreeFinEquiv n jSet pSet dSet).symm
          (Sum.inl (Sum.inr i)) =
        ⟨(fullThreeFinEquivOnOutside n jSet pSet dSet hJP).symm
            (Sum.inl (Sum.inr i)), by
          intro hi
          exact (fullThreeFinEquivOnOutside_middle_not_mem n jSet pSet dSet hJP i)
            (hJP hi)⟩ := by
    apply Subtype.ext
    rfl
  have hE :
      (outsideThreeAssignmentEquiv n jSet pSet dSet y).1.2 i =
        y ((outsideThreeFinEquiv n jSet pSet dSet).symm
          (Sum.inl (Sum.inr i))) := by
    simp [outsideThreeAssignmentEquiv, nestedSplitPiEquiv]
  rw [hE, hcarrier]

lemma outsideThreeAssignmentEquiv_tail_eval
    (n : ℕ) (jSet pSet dSet : Finset (Fin n)) (hJP : jSet ⊆ pSet)
    (y : finsetOutside n jSet → Bool)
    (i : Fin (Fintype.card (outsideTail n jSet pSet dSet))) :
    (outsideThreeAssignmentEquiv n jSet pSet dSet y).2 i =
      y ⟨(fullThreeFinEquivOnOutside n jSet pSet dSet hJP).symm
          (Sum.inr i), by
        intro hi
        exact (fullThreeFinEquivOnOutside_tail_not_mem n jSet pSet dSet hJP i)
          (hJP hi)⟩ := by
  have hcarrier :
      (outsideThreeFinEquiv n jSet pSet dSet).symm (Sum.inr i) =
        ⟨(fullThreeFinEquivOnOutside n jSet pSet dSet hJP).symm
            (Sum.inr i), by
          intro hi
          exact (fullThreeFinEquivOnOutside_tail_not_mem n jSet pSet dSet hJP i)
            (hJP hi)⟩ := by
    apply Subtype.ext
    rfl
  have hE :
      (outsideThreeAssignmentEquiv n jSet pSet dSet y).2 i =
        y ((outsideThreeFinEquiv n jSet pSet dSet).symm (Sum.inr i)) := by
    simp [outsideThreeAssignmentEquiv, nestedSplitPiEquiv]
  rw [hE, hcarrier]

/-- The coordinate of `Fin n` that is the `i`-th coordinate of the middle block of `e`. -/
def middleCoordinate {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s) (i : Fin m) : Fin n :=
  e.symm (Sum.inl (Sum.inr i))

open Classical in
/-- A family of assignments on `Fin n`, transported to block form along `e`. -/
def productFamilyOfGlobal {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s)
    (F : Finset (Fin n → Bool)) :
    Finset (((Fin r → Bool) × (Fin m → Bool)) × (Fin s → Bool)) :=
  F.map (productAssignmentEquiv e).toEmbedding

lemma productAssignmentEquiv_symm_apply_middle
    {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s)
    (a : Fin r → Bool) (z : Fin m → Bool) (c : Fin s → Bool) (i : Fin m) :
    (productAssignmentEquiv e).symm ((a, z), c) (middleCoordinate e i) = z i := by
  simp [productAssignmentEquiv, middleCoordinate, nestedSplitPiEquiv]

lemma productAssignmentEquiv_symm_apply_old
    {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s)
    (a : Fin r → Bool) (z : Fin m → Bool) (c : Fin s → Bool) (j : Fin r) :
    (productAssignmentEquiv e).symm ((a, z), c)
        (e.symm (Sum.inl (Sum.inl j))) = a j := by
  simp [productAssignmentEquiv, nestedSplitPiEquiv]

lemma productAssignmentEquiv_symm_apply_tail
    {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s)
    (a : Fin r → Bool) (z : Fin m → Bool) (c : Fin s → Bool) (j : Fin s) :
    (productAssignmentEquiv e).symm ((a, z), c)
        (e.symm (Sum.inr j)) = c j := by
  simp [productAssignmentEquiv, nestedSplitPiEquiv]

lemma productAssignmentWeight
    {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s)
    (q : ℝ) (a : Fin r → Bool) (z : Fin m → Bool) (c : Fin s → Bool) :
    Boolean.MultilinearPoly.cubeWeight n q
        ((productAssignmentEquiv e).symm ((a, z), c)) =
      Boolean.MultilinearPoly.cubeWeight r q a *
        Boolean.MultilinearPoly.cubeWeight m q z *
        Boolean.MultilinearPoly.cubeWeight s q c := by
  unfold Boolean.MultilinearPoly.cubeWeight
  rw [Fintype.prod_equiv e
    (fun i : Fin n =>
      if ((productAssignmentEquiv e).symm ((a, z), c)) i then q else 1 - q)
    (fun t : (Fin r ⊕ Fin m) ⊕ Fin s =>
      if ((productAssignmentEquiv e).symm ((a, z), c) (e.symm t))
        then q else 1 - q) (by
      intro i
      simp)]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  calc
    (∏ x : Fin r, if
        (productAssignmentEquiv e).symm ((a, z), c)
            (e.symm (Sum.inl (Sum.inl x))) then q else 1 - q) *
        (∏ x : Fin m, if
          (productAssignmentEquiv e).symm ((a, z), c)
              (e.symm (Sum.inl (Sum.inr x))) then q else 1 - q) *
        (∏ x : Fin s, if
          (productAssignmentEquiv e).symm ((a, z), c)
              (e.symm (Sum.inr x)) then q else 1 - q) =
      (∏ x : Fin r, if a x then q else 1 - q) *
        (∏ x : Fin m, if z x then q else 1 - q) *
        (∏ x : Fin s, if c x then q else 1 - q) := by
      congr 1
      · congr 1
        · apply Finset.prod_congr rfl
          intro j _
          rw [productAssignmentEquiv_symm_apply_old]
        · apply Finset.prod_congr rfl
          intro j _
          change (if
            (productAssignmentEquiv e).symm ((a, z), c)
                (middleCoordinate e j) then q else 1 - q) =
            (if z j then q else 1 - q)
          rw [productAssignmentEquiv_symm_apply_middle]
      · apply Finset.prod_congr rfl
        intro j _
        rw [productAssignmentEquiv_symm_apply_tail]

lemma productAssignmentEquiv_flip_middle
    {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s)
    (a : Fin r → Bool) (z : Fin m → Bool) (c : Fin s → Bool) (i : Fin m) :
    productAssignmentEquiv e
        (Boolean.flipCoord (middleCoordinate e i)
          ((productAssignmentEquiv e).symm ((a, z), c))) =
      ((a, Boolean.flipCoord i z), c) := by
  apply (productAssignmentEquiv e).symm.injective
  rw [(productAssignmentEquiv e).symm_apply_apply]
  funext j
  have hj : j = e.symm (e j) := (e.symm_apply_apply j).symm
  rw [hj]
  cases houter : e j with
  | inl t =>
    cases ht : t with
    | inl old =>
      simp [productAssignmentEquiv, nestedSplitPiEquiv, Boolean.flipCoord,
        middleCoordinate]
    | inr mid =>
      by_cases hmid : mid = i
      · subst mid
        simp [productAssignmentEquiv, nestedSplitPiEquiv, Boolean.flipCoord,
          middleCoordinate]
      · simp [productAssignmentEquiv, nestedSplitPiEquiv, Boolean.flipCoord,
          middleCoordinate, hmid]
  | inr tail =>
    simp [productAssignmentEquiv, nestedSplitPiEquiv, Boolean.flipCoord,
      middleCoordinate]

lemma productFamilyOfGlobal_mem_iff
    {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s)
    (F : Finset (Fin n → Bool))
    (a : Fin r → Bool) (z : Fin m → Bool) (c : Fin s → Bool) :
    ((a, z), c) ∈ productFamilyOfGlobal e F ↔
      (productAssignmentEquiv e).symm ((a, z), c) ∈ F := by
  constructor
  · intro h
    obtain ⟨x, hx, hxeq⟩ := Finset.mem_map.1 h
    have hxeq' :
        x = (productAssignmentEquiv e).symm ((a, z), c) := by
      simpa using congrArg (productAssignmentEquiv e).symm hxeq
    rw [← hxeq']
    exact hx
  · intro h
    apply Finset.mem_map.2
    refine ⟨(productAssignmentEquiv e).symm ((a, z), c), h, ?_⟩
    simp

/-- The fiber of `F` over old assignment `a` and middle assignment `z`: the tail assignments
`c` with `((a, z), c)` in the block form of `F`. -/
def productResidualFamily
    {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s)
    (F : Finset (Fin n → Bool))
    (a : Fin r → Bool) (z : Fin m → Bool) :
    Finset (Fin s → Bool) :=
  Finset.univ.filter (fun c => ((a, z), c) ∈ productFamilyOfGlobal e F)

/-- The coordinates in the old or middle block of `e`. -/
def productFocusSet
    {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ∃ u : Fin r ⊕ Fin m, e i = Sum.inl u)

/-- The tail-block index of a coordinate outside `productFocusSet e`. -/
def productTailValue
    {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s)
    (i : Fin n) (hi : i ∉ productFocusSet e) : Fin s :=
  match hmatch : e i with
  | Sum.inl u =>
      False.elim (hi (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨u, hmatch⟩⟩))
  | Sum.inr t => t

lemma productTailValue_eq_of_inr
    {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s)
    (i : Fin n) (hi : i ∉ productFocusSet e) (t : Fin s)
    (h : e i = Sum.inr t) :
    productTailValue e i hi = t := by
  unfold productTailValue
  split <;> simp_all

/-- The coordinates outside `productFocusSet e` are the tail block of `e`. -/
def productTailEquiv
    {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s) :
    {i : Fin n // i ∉ productFocusSet e} ≃ Fin s where
  toFun i := productTailValue e i.1 i.2
  invFun t :=
    ⟨e.symm (Sum.inr t), by
      intro hi
      have hleft : ∃ u : Fin r ⊕ Fin m,
          e (e.symm (Sum.inr t)) = Sum.inl u :=
        (Finset.mem_filter.mp hi).2
      rw [e.apply_symm_apply] at hleft
      simp at hleft⟩
  left_inv i := by
    apply Subtype.ext
    cases h : e i.1 with
    | inl u =>
        have hi : i.1 ∈ productFocusSet e := by
          unfold productFocusSet
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, h⟩⟩
        exact False.elim (i.2 hi)
    | inr t =>
        change e.symm (Sum.inr (productTailValue e i.1 i.2)) = i.1
        rw [productTailValue_eq_of_inr e i.1 i.2 t h]
        rw [← e.symm_apply_apply i.1, h]
  right_inv t := by
    change productTailValue e (e.symm (Sum.inr t)) _ = t
    exact productTailValue_eq_of_inr e (e.symm (Sum.inr t)) _ t
      (e.apply_symm_apply _)

/-- The assignment with old block `a`, middle block `z`, and tail block all `false`. -/
def productFixedAssignment
    {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s)
    (a : Fin r → Bool) (z : Fin m → Bool) : Fin n → Bool :=
  (productAssignmentEquiv e).symm ((a, z), fun _ : Fin s => false)

lemma productResidualAssignment_eq
    {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s)
    (a : Fin r → Bool) (z : Fin m → Bool) (c : Fin s → Bool) :
    KMS.BiasedLongCode.residualAssignment (productFocusSet e)
        (productFixedAssignment e a z)
        ((KMS.BiasedLongCode.residualAssignmentEquiv
          (productTailEquiv e)).symm c) =
      (productAssignmentEquiv e).symm ((a, z), c) := by
  funext i
  cases h : e i with
  | inl u =>
      cases u with
      | inl j =>
          have hi : i ∈ productFocusSet e := by
            unfold productFocusSet
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ⟨Sum.inl j, h⟩⟩
          have hi_eq : i = e.symm (Sum.inl (Sum.inl j)) := by
            apply e.injective
            rw [h, e.apply_symm_apply]
          subst i
          simp [KMS.BiasedLongCode.residualAssignment,
            productFixedAssignment, hi,
            productAssignmentEquiv_symm_apply_old]
      | inr j =>
          have hi : i ∈ productFocusSet e := by
            unfold productFocusSet
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, ⟨Sum.inr j, h⟩⟩
          have hi_eq : i = e.symm (Sum.inl (Sum.inr j)) := by
            apply e.injective
            rw [h, e.apply_symm_apply]
          subst i
          rw [KMS.BiasedLongCode.residualAssignment, dite_eq_left hi]
          unfold productFixedAssignment
          change
            (productAssignmentEquiv e).symm ((a, z), fun _ : Fin s => false)
                (middleCoordinate e j) =
              (productAssignmentEquiv e).symm ((a, z), c)
                (middleCoordinate e j)
          rw [productAssignmentEquiv_symm_apply_middle,
            productAssignmentEquiv_symm_apply_middle]
  | inr j =>
      have hi : i ∉ productFocusSet e := by
        intro hi'
        obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hi').2
        rw [h] at hu
        cases hu
      have hi_eq : i = e.symm (Sum.inr j) := by
        apply e.injective
        rw [h, e.apply_symm_apply]
      have htail : productTailEquiv e ⟨i, hi⟩ = j := by
        change productTailValue e i hi = j
        exact productTailValue_eq_of_inr e i hi j h
      have hres :
          ((KMS.BiasedLongCode.residualAssignmentEquiv
            (productTailEquiv e)).symm c) ⟨i, hi⟩ = c j := by
        simpa [KMS.BiasedLongCode.residualAssignmentEquiv] using congrArg c htail
      rw [KMS.BiasedLongCode.residualAssignment, dite_eq_right hi, hres]
      rw [hi_eq, productAssignmentEquiv_symm_apply_tail]

lemma generalFamilyWeight_productResidualFamily_eq_extensionMass
    {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s)
    (q : ℝ) (F : Finset (Fin n → Bool))
    (a : Fin r → Bool) (z : Fin m → Bool) :
    KMS.BiasedLongCode.generalFamilyWeight q
        (productResidualFamily e F a z) =
      extensionMass (fun c : Fin s → Bool =>
        Boolean.MultilinearPoly.cubeWeight s q c)
        (productFamilyOfGlobal e F) (a, z) := by
  unfold KMS.BiasedLongCode.generalFamilyWeight productResidualFamily
  rw [Finset.sum_filter]
  unfold extensionMass productIndicator Boolean.MultilinearPoly.cubeWeight
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> ring

lemma generalFamilyWeight_residualFamily_eq_productResidualFamily
    {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s)
    (q : ℝ) (F : Finset (Fin n → Bool))
    (a : Fin r → Bool) (z : Fin m → Bool) :
    KMS.BiasedLongCode.generalFamilyWeight q
        (KMS.BiasedLongCode.residualFamily (productFocusSet e)
          (productFixedAssignment e a z) F) =
      KMS.BiasedLongCode.generalFamilyWeight q
        (productResidualFamily e F a z) := by
  classical
  unfold KMS.BiasedLongCode.generalFamilyWeight
  apply Finset.sum_equiv
    (KMS.BiasedLongCode.residualAssignmentEquiv (productTailEquiv e))
  · intro f
    simp only [KMS.BiasedLongCode.residualFamily, productResidualFamily,
      Finset.mem_filter, Finset.mem_univ, true_and]
    have hcompat := productResidualAssignment_eq e a z
      ((KMS.BiasedLongCode.residualAssignmentEquiv
        (productTailEquiv e)) f)
    have hcompat' :
        KMS.BiasedLongCode.residualAssignment (productFocusSet e)
            (productFixedAssignment e a z) f =
          (productAssignmentEquiv e).symm
            ((a, z), (KMS.BiasedLongCode.residualAssignmentEquiv
              (productTailEquiv e)) f) := by
      simpa using hcompat
    rw [hcompat', productFamilyOfGlobal_mem_iff]
  · intro f _
    exact Fintype.prod_equiv (productTailEquiv e)
      (fun i : {i : Fin n // i ∉ productFocusSet e} =>
        if f i then q else 1 - q)
      (fun t : Fin s =>
        if (KMS.BiasedLongCode.residualAssignmentEquiv
            (productTailEquiv e) f) t then q else 1 - q)
      (by
        intro i
        simp [KMS.BiasedLongCode.residualAssignmentEquiv])

lemma productFamilyOfGlobal_monotone
    {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s)
    (F : Finset (Fin n → Bool))
    (hmono : RussoMargulis.monotoneFamily F) :
    ∀ a z₁ z₂ c,
      ((a, z₁), c) ∈ productFamilyOfGlobal e F →
        z₁ ≤ z₂ → ((a, z₂), c) ∈ productFamilyOfGlobal e F := by
  intro a z₁ z₂ c hmem hle
  rw [productFamilyOfGlobal_mem_iff] at hmem ⊢
  apply hmono hmem
  let x := (productAssignmentEquiv e).symm ((a, z₁), c)
  let y := (productAssignmentEquiv e).symm ((a, z₂), c)
  change x ≤ y
  intro i
  cases h : e i with
  | inl u =>
    cases hu : u with
    | inl j =>
      simp [x, y, productAssignmentEquiv, nestedSplitPiEquiv, h, hu]
    | inr j =>
      simpa [x, y, productAssignmentEquiv, nestedSplitPiEquiv, h, hu] using hle j
  | inr j =>
    simp [x, y, productAssignmentEquiv, nestedSplitPiEquiv, h]

/-- Pairs of middle and tail assignments are the assignments on `Fin n` whose old block is
`a`. -/
def fixedTraceAssignmentEquiv {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s) (a : Fin r → Bool) :
    ((Fin m → Bool) × (Fin s → Bool)) ≃
      {x : Fin n → Bool // (productAssignmentEquiv e x).1.1 = a} where
  toFun z :=
    ⟨(productAssignmentEquiv e).symm ((a, z.1), z.2), by simp⟩
  invFun x := ((productAssignmentEquiv e x.1).1.2, (productAssignmentEquiv e x.1).2)
  left_inv z := by
    simp
  right_inv x := by
    apply Subtype.ext
    apply (productAssignmentEquiv e).injective
    rcases hE : productAssignmentEquiv e x.1 with ⟨⟨a', z⟩, c⟩
    have ha : a' = a := by
      simpa [hE] using x.property
    simp [hE, ha]

open Classical in
lemma productBlockBoundary_reindex
    {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s)
    (q : ℝ) (F : Finset (Fin n → Bool))
    (a : Fin r → Bool) (i : Fin m) :
    (∑ z : Fin m → Bool, ∑ c : Fin s → Bool,
        if ((a, z), c) ∈ productFamilyOfGlobal e F ∧
            z i = true ∧
            Boolean.flipCoord i z ∉
              Finset.univ.filter
                (fun y : Fin m → Bool =>
                  ((a, y), c) ∈ productFamilyOfGlobal e F)
          then
            Boolean.MultilinearPoly.cubeWeight s q c *
              (Boolean.MultilinearPoly.cubeWeight r q a *
                Boolean.MultilinearPoly.cubeWeight m q z)
          else 0) =
      ∑ x : {x : Fin n → Bool //
          (productAssignmentEquiv e x).1.1 = a},
        if x.1 ∈ F ∧
            x.1 (middleCoordinate e i) = true ∧
            Boolean.flipCoord (middleCoordinate e i) x.1 ∉ F then
          Boolean.MultilinearPoly.cubeWeight n q x.1
        else 0 := by
  let E := productAssignmentEquiv e
  let A := fixedTraceAssignmentEquiv e a
  calc
    (∑ z : Fin m → Bool, ∑ c : Fin s → Bool,
        if ((a, z), c) ∈ productFamilyOfGlobal e F ∧
            z i = true ∧
            Boolean.flipCoord i z ∉
              Finset.univ.filter
                (fun y : Fin m → Bool =>
                  ((a, y), c) ∈ productFamilyOfGlobal e F)
          then
            Boolean.MultilinearPoly.cubeWeight s q c *
              (Boolean.MultilinearPoly.cubeWeight r q a *
                Boolean.MultilinearPoly.cubeWeight m q z)
          else 0) =
      ∑ p : (Fin m → Bool) × (Fin s → Bool),
        if ((a, p.1), p.2) ∈ productFamilyOfGlobal e F ∧
            p.1 i = true ∧
            Boolean.flipCoord i p.1 ∉
              Finset.univ.filter
                (fun y : Fin m → Bool =>
                  ((a, y), p.2) ∈ productFamilyOfGlobal e F)
          then
            Boolean.MultilinearPoly.cubeWeight s q p.2 *
              (Boolean.MultilinearPoly.cubeWeight r q a *
                Boolean.MultilinearPoly.cubeWeight m q p.1)
          else 0 := by
      exact (Fintype.sum_prod_type'
        (fun z c =>
          if ((a, z), c) ∈ productFamilyOfGlobal e F ∧
              z i = true ∧
              Boolean.flipCoord i z ∉
                Finset.univ.filter
                  (fun y : Fin m → Bool =>
                    ((a, y), c) ∈ productFamilyOfGlobal e F)
            then
              Boolean.MultilinearPoly.cubeWeight s q c *
                (Boolean.MultilinearPoly.cubeWeight r q a *
                  Boolean.MultilinearPoly.cubeWeight m q z)
            else 0)).symm
    _ = ∑ x : {x : Fin n → Bool // (E x).1.1 = a},
          if x.1 ∈ F ∧ x.1 (middleCoordinate e i) = true ∧
              Boolean.flipCoord (middleCoordinate e i) x.1 ∉ F then
            Boolean.MultilinearPoly.cubeWeight n q x.1
          else 0 := by
        apply Fintype.sum_equiv A
        intro p
        let x := A p
        have hx : x.1 = E.symm ((a, p.1), p.2) := by
          rfl
        have hmem :
            ((a, p.1), p.2) ∈ productFamilyOfGlobal e F ↔ x.1 ∈ F := by
          rw [hx]
          simpa [E] using (productFamilyOfGlobal_mem_iff e F a p.1 p.2)
        have hflip' :
            Boolean.flipCoord (middleCoordinate e i)
                (E.symm ((a, p.1), p.2)) =
              E.symm ((a, Boolean.flipCoord i p.1), p.2) := by
          apply E.injective
          rw [E.apply_symm_apply]
          simpa [E] using
            (productAssignmentEquiv_flip_middle e a p.1 p.2 i)
        have hflip :
            Boolean.flipCoord (middleCoordinate e i) x.1 =
              E.symm ((a, Boolean.flipCoord i p.1), p.2) := by
          rw [hx]
          exact hflip'
        have hmiddle :
            x.1 (middleCoordinate e i) = p.1 i := by
          rw [hx]
          simpa [E] using
            (productAssignmentEquiv_symm_apply_middle e a p.1 p.2 i)
        have hflipmem :
            Boolean.flipCoord i p.1 ∉
                Finset.univ.filter
                  (fun y : Fin m → Bool =>
                    ((a, y), p.2) ∈ productFamilyOfGlobal e F) ↔
              Boolean.flipCoord (middleCoordinate e i) x.1 ∉ F := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [productFamilyOfGlobal_mem_iff]
          change E.symm ((a, Boolean.flipCoord i p.1), p.2) ∉ F ↔ _
          rw [← hflip]
        have hcond :
            (((a, p.1), p.2) ∈ productFamilyOfGlobal e F ∧
                p.1 i = true ∧
                Boolean.flipCoord i p.1 ∉
                  Finset.univ.filter
                    (fun y : Fin m → Bool =>
                      ((a, y), p.2) ∈ productFamilyOfGlobal e F)) ↔
              (x.1 ∈ F ∧ x.1 (middleCoordinate e i) = true ∧
                Boolean.flipCoord (middleCoordinate e i) x.1 ∉ F) := by
          rw [hmem, ← hmiddle, hflipmem]
        have hweight :
            Boolean.MultilinearPoly.cubeWeight s q p.2 *
                (Boolean.MultilinearPoly.cubeWeight r q a *
                  Boolean.MultilinearPoly.cubeWeight m q p.1) =
              Boolean.MultilinearPoly.cubeWeight n q x.1 := by
          calc
            _ = Boolean.MultilinearPoly.cubeWeight r q a *
                Boolean.MultilinearPoly.cubeWeight m q p.1 *
                Boolean.MultilinearPoly.cubeWeight s q p.2 := by ring
            _ = Boolean.MultilinearPoly.cubeWeight n q
                ((productAssignmentEquiv e).symm ((a, p.1), p.2)) :=
              (productAssignmentWeight e q a p.1 p.2).symm
            _ = Boolean.MultilinearPoly.cubeWeight n q x.1 := by
              rw [hx]
        change
          (if
              ((a, p.1), p.2) ∈ productFamilyOfGlobal e F ∧
                p.1 i = true ∧
                Boolean.flipCoord i p.1 ∉
                  Finset.univ.filter
                    (fun y : Fin m → Bool =>
                      ((a, y), p.2) ∈ productFamilyOfGlobal e F)
            then
              Boolean.MultilinearPoly.cubeWeight s q p.2 *
                (Boolean.MultilinearPoly.cubeWeight r q a *
                  Boolean.MultilinearPoly.cubeWeight m q p.1)
            else 0) =
          (if x.1 ∈ F ∧ x.1 (middleCoordinate e i) = true ∧
                Boolean.flipCoord (middleCoordinate e i) x.1 ∉ F
            then Boolean.MultilinearPoly.cubeWeight n q x.1 else 0)
        by_cases hleft :
            ((a, p.1), p.2) ∈ productFamilyOfGlobal e F ∧
              p.1 i = true ∧
              Boolean.flipCoord i p.1 ∉
                Finset.univ.filter
                  (fun y : Fin m → Bool =>
                    ((a, y), p.2) ∈ productFamilyOfGlobal e F)
        · have hright := hcond.mp hleft
          rw [ite_eq_left hleft, ite_eq_left hright, hweight]
        · have hright := fun h => hleft (hcond.mpr h)
          rw [ite_eq_right hleft, ite_eq_right hright]

open Classical in
lemma productBlockCoordinateBoundaryMass_le_coordinateInfluence
    {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s)
    (q : ℝ) (F : Finset (Fin n → Bool))
    (a : Fin r → Bool) (i : Fin m)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    productBlockCoordinateBoundaryMass
        (fun a => Boolean.MultilinearPoly.cubeWeight r q a)
        (Boolean.MultilinearPoly.cubeWeight m q)
        (Boolean.MultilinearPoly.cubeWeight s q)
        (productFamilyOfGlobal e F) a i ≤
      RussoMargulis.coordinateInfluence n q F (middleCoordinate e i) := by
  unfold productBlockCoordinateBoundaryMass boolCoordinateBoundaryMass
  calc
    ∑ c : Fin s → Bool,
        Boolean.MultilinearPoly.cubeWeight s q c *
          (Boolean.MultilinearPoly.cubeWeight r q a *
            ∑ z : Fin m → Bool,
              if z ∈ Finset.univ.filter
                    (fun y : Fin m → Bool => ((a, y), c) ∈
                      productFamilyOfGlobal e F) ∧
                  z i = true ∧
                  Boolean.flipCoord i z ∉ Finset.univ.filter
                    (fun y : Fin m → Bool => ((a, y), c) ∈
                      productFamilyOfGlobal e F) then
                Boolean.MultilinearPoly.cubeWeight m q z else 0) =
      ∑ z : Fin m → Bool, ∑ c : Fin s → Bool,
        if ((a, z), c) ∈ productFamilyOfGlobal e F ∧
            z i = true ∧
            Boolean.flipCoord i z ∉ Finset.univ.filter
              (fun y : Fin m → Bool => ((a, y), c) ∈
                productFamilyOfGlobal e F) then
          Boolean.MultilinearPoly.cubeWeight s q c *
            (Boolean.MultilinearPoly.cubeWeight r q a *
              Boolean.MultilinearPoly.cubeWeight m q z)
        else 0 := by
      calc
        _ = ∑ c : Fin s → Bool, ∑ z : Fin m → Bool,
            Boolean.MultilinearPoly.cubeWeight s q c *
              (Boolean.MultilinearPoly.cubeWeight r q a *
                (if z ∈ Finset.univ.filter
                      (fun y : Fin m → Bool => ((a, y), c) ∈
                        productFamilyOfGlobal e F) ∧
                    z i = true ∧
                    Boolean.flipCoord i z ∉ Finset.univ.filter
                      (fun y : Fin m → Bool => ((a, y), c) ∈
                        productFamilyOfGlobal e F) then
                  Boolean.MultilinearPoly.cubeWeight m q z else 0)) := by
              apply Finset.sum_congr rfl
              intro c _
              rw [Finset.mul_sum, Finset.mul_sum]
        _ = ∑ c : Fin s → Bool, ∑ z : Fin m → Bool,
            if ((a, z), c) ∈ productFamilyOfGlobal e F ∧
                z i = true ∧
                Boolean.flipCoord i z ∉ Finset.univ.filter
                  (fun y : Fin m → Bool => ((a, y), c) ∈
                    productFamilyOfGlobal e F) then
              Boolean.MultilinearPoly.cubeWeight s q c *
                (Boolean.MultilinearPoly.cubeWeight r q a *
                  Boolean.MultilinearPoly.cubeWeight m q z)
            else 0 := by
              apply Finset.sum_congr rfl
              intro c _
              apply Finset.sum_congr rfl
              intro z _
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hboundary :
                  ((a, z), c) ∈ productFamilyOfGlobal e F ∧
                    z i = true ∧
                    Boolean.flipCoord i z ∉ Finset.univ.filter
                      (fun y : Fin m → Bool => ((a, y), c) ∈
                        productFamilyOfGlobal e F)
              · simp [hboundary]
              · simp
        _ = ∑ z : Fin m → Bool, ∑ c : Fin s → Bool,
            if ((a, z), c) ∈ productFamilyOfGlobal e F ∧
                z i = true ∧
                Boolean.flipCoord i z ∉ Finset.univ.filter
                  (fun y : Fin m → Bool => ((a, y), c) ∈
                    productFamilyOfGlobal e F) then
              Boolean.MultilinearPoly.cubeWeight s q c *
                (Boolean.MultilinearPoly.cubeWeight r q a *
                  Boolean.MultilinearPoly.cubeWeight m q z)
            else 0 := by
              rw [Finset.sum_comm]
    _ = ∑ x : {x : Fin n → Bool //
          (productAssignmentEquiv e x).1.1 = a},
          if x.1 ∈ F ∧ x.1 (middleCoordinate e i) = true ∧
              Boolean.flipCoord (middleCoordinate e i) x.1 ∉ F then
            Boolean.MultilinearPoly.cubeWeight n q x.1
          else 0 := productBlockBoundary_reindex e q F a i
    _ ≤ ∑ x : Fin n → Bool,
          if x ∈ F ∧ x (middleCoordinate e i) = true ∧
              Boolean.flipCoord (middleCoordinate e i) x ∉ F then
            Boolean.MultilinearPoly.cubeWeight n q x else 0 := by
      let S : Finset (Fin n → Bool) :=
        Finset.univ.filter (fun x => (productAssignmentEquiv e x).1.1 = a)
      have hsum :
          (∑ x : {x : Fin n → Bool //
              (productAssignmentEquiv e x).1.1 = a},
            if x.1 ∈ F ∧ x.1 (middleCoordinate e i) = true ∧
                Boolean.flipCoord (middleCoordinate e i) x.1 ∉ F then
              Boolean.MultilinearPoly.cubeWeight n q x.1 else 0) =
            ∑ x ∈ S,
              if x ∈ F ∧ x (middleCoordinate e i) = true ∧
                  Boolean.flipCoord (middleCoordinate e i) x ∉ F then
                Boolean.MultilinearPoly.cubeWeight n q x else 0 := by
        symm
        exact Finset.sum_subtype S (by
          intro x
          simp [S]) (fun x =>
            if x ∈ F ∧ x (middleCoordinate e i) = true ∧
                Boolean.flipCoord (middleCoordinate e i) x ∉ F then
              Boolean.MultilinearPoly.cubeWeight n q x else 0)
      rw [hsum]
      exact Finset.sum_le_univ_sum_of_nonneg (by
        intro x
        split_ifs
        · exact Boolean.MultilinearPoly.cubeWeight_nonneg n hq0 hq1 x
        · exact le_rfl)
    _ ≤ RussoMargulis.coordinateInfluence n q F (middleCoordinate e i) := by
      unfold RussoMargulis.coordinateInfluence
      apply Finset.sum_le_sum
      intro x _
      by_cases hboundary :
          x ∈ F ∧ x (middleCoordinate e i) = true ∧
            Boolean.flipCoord (middleCoordinate e i) x ∉ F
      · have hexact : RussoMargulis.exactlyOneMembership F x
            (Boolean.flipCoord (middleCoordinate e i) x) :=
          Or.inl ⟨hboundary.1, hboundary.2.2⟩
        simp [hboundary, hexact]
      · have hweight : 0 ≤ Boolean.MultilinearPoly.cubeWeight n q x :=
          Boolean.MultilinearPoly.cubeWeight_nonneg n hq0 hq1 x
        by_cases hexact : RussoMargulis.exactlyOneMembership F x
            (Boolean.flipCoord (middleCoordinate e i) x)
        · simp [hboundary, hexact, hweight]
        · simp [hboundary, hexact]

open Classical in
lemma productBlockBoundaryMass_le_sum_coordinateBoundaryMass
    {α γ : Type*} [Fintype γ] [DecidableEq α] [DecidableEq γ]
    {m : ℕ} (wInside : α → ℝ) (wMiddle : (Fin m → Bool) → ℝ)
    (wOutside : γ → ℝ)
    (hMiddle : ∀ z, 0 ≤ wMiddle z)
    (hOutside : ∀ c, 0 ≤ wOutside c)
    (F : Finset ((α × (Fin m → Bool)) × γ)) (a : α)
    (hInside : 0 ≤ wInside a) :
    productBlockBoundaryMass wInside wMiddle wOutside F a ≤
      ∑ i : Fin m,
        productBlockCoordinateBoundaryMass wInside wMiddle wOutside F a i := by
  have hfiber : ∀ c : γ,
      boolBoundaryMass wMiddle
          (Finset.univ.filter (fun z : Fin m → Bool => ((a, z), c) ∈ F)) ≤
        ∑ i : Fin m,
          boolCoordinateBoundaryMass wMiddle
            (Finset.univ.filter (fun z : Fin m → Bool => ((a, z), c) ∈ F)) i := by
    intro c
    exact boolBoundaryMass_le_sum_coordinateBoundaryMass wMiddle hMiddle
      (Finset.univ.filter (fun z : Fin m → Bool => ((a, z), c) ∈ F))
  unfold productBlockBoundaryMass productBlockCoordinateBoundaryMass
  calc
    ∑ c : γ, wOutside c *
        (wInside a * boolBoundaryMass wMiddle
          (Finset.univ.filter (fun z : Fin m → Bool => ((a, z), c) ∈ F))) ≤
      ∑ c : γ, wOutside c *
        (wInside a * ∑ i : Fin m,
          boolCoordinateBoundaryMass wMiddle
            (Finset.univ.filter (fun z : Fin m → Bool => ((a, z), c) ∈ F)) i) := by
      apply Finset.sum_le_sum
      intro c _
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hfiber c) hInside) (hOutside c)
    _ = ∑ c : γ, ∑ i : Fin m, wOutside c *
        (wInside a * boolCoordinateBoundaryMass wMiddle
          (Finset.univ.filter (fun z : Fin m → Bool => ((a, z), c) ∈ F)) i) := by
      apply Finset.sum_congr rfl
      intro c _
      calc
        wOutside c * (wInside a * ∑ i : Fin m,
            boolCoordinateBoundaryMass wMiddle
              (Finset.univ.filter (fun z : Fin m → Bool => ((a, z), c) ∈ F)) i) =
          ∑ i : Fin m, wOutside c *
            (wInside a * boolCoordinateBoundaryMass wMiddle
              (Finset.univ.filter
                (fun z : Fin m → Bool => ((a, z), c) ∈ F)) i) := by
              rw [Finset.mul_sum, Finset.mul_sum]
        _ = _ := rfl
    _ = ∑ i : Fin m, ∑ c : γ, wOutside c *
        (wInside a * boolCoordinateBoundaryMass wMiddle
          (Finset.univ.filter (fun z : Fin m → Bool => ((a, z), c) ∈ F)) i) := by
      rw [Finset.sum_comm]

    _ = ∑ i : Fin m,
        productBlockCoordinateBoundaryMass wInside wMiddle wOutside F a i := by
      unfold productBlockCoordinateBoundaryMass
      rfl

open Classical in
lemma productBlockBoundaryMass_le_sum_middleCoordinateInfluence
    {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s)
    (q : ℝ) (F : Finset (Fin n → Bool))
    (a : Fin r → Bool)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    productBlockBoundaryMass
        (fun a => Boolean.MultilinearPoly.cubeWeight r q a)
        (Boolean.MultilinearPoly.cubeWeight m q)
        (Boolean.MultilinearPoly.cubeWeight s q)
        (productFamilyOfGlobal e F) a ≤
      ∑ i : Fin m,
        RussoMargulis.coordinateInfluence n q F (middleCoordinate e i) := by
  have hInside :
      0 ≤ Boolean.MultilinearPoly.cubeWeight r q a :=
    Boolean.MultilinearPoly.cubeWeight_nonneg r hq0 hq1 a
  have hMiddle : ∀ z : Fin m → Bool,
      0 ≤ Boolean.MultilinearPoly.cubeWeight m q z := by
    intro z
    exact Boolean.MultilinearPoly.cubeWeight_nonneg m hq0 hq1 z
  have hOutside : ∀ c : Fin s → Bool,
      0 ≤ Boolean.MultilinearPoly.cubeWeight s q c := by
    intro c
    exact Boolean.MultilinearPoly.cubeWeight_nonneg s hq0 hq1 c
  calc
    productBlockBoundaryMass
        (fun a => Boolean.MultilinearPoly.cubeWeight r q a)
        (Boolean.MultilinearPoly.cubeWeight m q)
        (Boolean.MultilinearPoly.cubeWeight s q)
        (productFamilyOfGlobal e F) a ≤
      ∑ i : Fin m,
        productBlockCoordinateBoundaryMass
          (fun a => Boolean.MultilinearPoly.cubeWeight r q a)
          (Boolean.MultilinearPoly.cubeWeight m q)
          (Boolean.MultilinearPoly.cubeWeight s q)
          (productFamilyOfGlobal e F) a i := by
      exact productBlockBoundaryMass_le_sum_coordinateBoundaryMass
        (fun a => Boolean.MultilinearPoly.cubeWeight r q a)
        (Boolean.MultilinearPoly.cubeWeight m q)
        (Boolean.MultilinearPoly.cubeWeight s q)
        hMiddle hOutside (productFamilyOfGlobal e F) a hInside
    _ ≤ ∑ i : Fin m,
        RussoMargulis.coordinateInfluence n q F (middleCoordinate e i) := by
      apply Finset.sum_le_sum
      intro i _
      exact productBlockCoordinateBoundaryMass_le_coordinateInfluence
        e q F a i hq0 hq1

open Classical in
lemma productBlockBoundaryMass_le_middleInfluenceThreshold
    {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s)
    (q : ℝ) (F : Finset (Fin n → Bool))
    (a : Fin r → Bool) (τ : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hInfl : ∀ i : Fin m,
      RussoMargulis.coordinateInfluence n q F (middleCoordinate e i) < τ) :
    productBlockBoundaryMass
        (fun a => Boolean.MultilinearPoly.cubeWeight r q a)
        (Boolean.MultilinearPoly.cubeWeight m q)
        (Boolean.MultilinearPoly.cubeWeight s q)
        (productFamilyOfGlobal e F) a ≤
      (m : ℝ) * τ := by
  calc
    productBlockBoundaryMass
        (fun a => Boolean.MultilinearPoly.cubeWeight r q a)
        (Boolean.MultilinearPoly.cubeWeight m q)
        (Boolean.MultilinearPoly.cubeWeight s q)
        (productFamilyOfGlobal e F) a ≤
      ∑ i : Fin m,
        RussoMargulis.coordinateInfluence n q F (middleCoordinate e i) :=
      productBlockBoundaryMass_le_sum_middleCoordinateInfluence
        e q F a hq0 hq1
    _ ≤ ∑ i : Fin m, τ := by
      apply Finset.sum_le_sum
      intro i _
      exact le_of_lt (hInfl i)
    _ = (m : ℝ) * τ := by
      simp [nsmul_eq_mul]

open Classical in
lemma productBlockBoundaryMass_le_twoK_influenceThreshold
    {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s)
    (q : ℝ) (F : Finset (Fin n → Bool))
    (a : Fin r → Bool) (k : ℕ)
    (hm : m ≤ 2 * k)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hInfl : ∀ i : Fin m,
      RussoMargulis.coordinateInfluence n q F (middleCoordinate e i) <
        ((2 : ℝ) ^ (10 * k))⁻¹) :
    productBlockBoundaryMass
        (fun a => Boolean.MultilinearPoly.cubeWeight r q a)
        (Boolean.MultilinearPoly.cubeWeight m q)
        (Boolean.MultilinearPoly.cubeWeight s q)
        (productFamilyOfGlobal e F) a ≤
      ((2 * k : ℕ) : ℝ) * ((2 : ℝ) ^ (10 * k))⁻¹ := by
  have hτ : 0 ≤ ((2 : ℝ) ^ (10 * k))⁻¹ := by
    positivity
  calc
    productBlockBoundaryMass
        (fun a => Boolean.MultilinearPoly.cubeWeight r q a)
        (Boolean.MultilinearPoly.cubeWeight m q)
        (Boolean.MultilinearPoly.cubeWeight s q)
        (productFamilyOfGlobal e F) a ≤
      (m : ℝ) * ((2 : ℝ) ^ (10 * k))⁻¹ :=
      productBlockBoundaryMass_le_middleInfluenceThreshold
        e q F a ((2 : ℝ) ^ (10 * k))⁻¹ hq0 hq1 hInfl
    _ ≤ ((2 * k : ℕ) : ℝ) * ((2 : ℝ) ^ (10 * k))⁻¹ := by
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hτ

open Classical in
lemma extensionMass_block_sub_false_abs_le_boundary_div
    {α γ : Type*} [Fintype γ] [DecidableEq α] [DecidableEq γ]
    {m : ℕ} (wInside : α → ℝ) (wMiddle : (Fin m → Bool) → ℝ)
    (wOutside : γ → ℝ)
    (hMiddle : ∀ z, 0 ≤ wMiddle z)
    (hMiddle_sum : ∑ z : Fin m → Bool, wMiddle z = 1)
    (wmin : ℝ) (hwmin_pos : 0 < wmin)
    (hwmin : ∀ z, wmin ≤ wMiddle z)
    (hOutside : ∀ c, 0 ≤ wOutside c)
    (F : Finset ((α × (Fin m → Bool)) × γ)) (a : α)
    (hInside : 0 < wInside a)
    (hmono : ∀ a z₁ z₂ c,
      ((a, z₁), c) ∈ F → z₁ ≤ z₂ → ((a, z₂), c) ∈ F) :
    |(∑ z : Fin m → Bool, wMiddle z * extensionMass wOutside F (a, z)) -
        extensionMass wOutside F (a, fun _ : Fin m => false)| ≤
      productBlockBoundaryMass wInside wMiddle wOutside F a /
        (wInside a * wmin) := by
  have hscalar : ∀ c : γ,
      |(∑ z : Fin m → Bool,
          wMiddle z * productIndicator
            (Finset.univ.filter
              (fun z : Fin m → Bool => ((a, z), c) ∈ F)) z) -
        productIndicator
          (Finset.univ.filter
            (fun z : Fin m → Bool => ((a, z), c) ∈ F))
          (fun _ : Fin m => false)| ≤
        boolBoundaryMass wMiddle
            (Finset.univ.filter
              (fun z : Fin m → Bool => ((a, z), c) ∈ F)) / wmin := by
    intro c
    apply weightedBoolMass_sub_false_le_boundary_div
      wMiddle hMiddle hMiddle_sum wmin hwmin_pos hwmin
    intro z₁ z₂ hz₁ hle
    have hz₁F : ((a, z₁), c) ∈ F := by
      simpa using hz₁
    have hz₂F := hmono a z₁ z₂ c hz₁F hle
    simpa using hz₂F
  have hdiff :
      (∑ z : Fin m → Bool, wMiddle z * extensionMass wOutside F (a, z)) -
          extensionMass wOutside F (a, fun _ : Fin m => false) =
        ∑ c : γ, wOutside c *
          ((∑ z : Fin m → Bool,
              wMiddle z * productIndicator
                (Finset.univ.filter
                  (fun z : Fin m → Bool => ((a, z), c) ∈ F)) z) -
            productIndicator
              (Finset.univ.filter
                (fun z : Fin m → Bool => ((a, z), c) ∈ F))
              (fun _ : Fin m => false)) := by
    have hindicator (z : Fin m → Bool) (c : γ) :
        productIndicator F ((a, z), c) =
          productIndicator
            (Finset.univ.filter
              (fun z : Fin m → Bool => ((a, z), c) ∈ F)) z := by
      by_cases hmem : ((a, z), c) ∈ F <;>
        simp [productIndicator, hmem]
    unfold extensionMass
    simp_rw [Finset.mul_sum]
    calc
      (∑ z : Fin m → Bool, ∑ c : γ,
          wMiddle z * (productIndicator F ((a, z), c) * wOutside c)) -
          ∑ c : γ, productIndicator F ((a, fun _ : Fin m => false), c) *
            wOutside c =
        (∑ c : γ, ∑ z : Fin m → Bool,
          wOutside c * (wMiddle z * productIndicator F ((a, z), c))) -
          ∑ c : γ, wOutside c *
            productIndicator F ((a, fun _ : Fin m => false), c) := by
        congr 1
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro c _
          apply Finset.sum_congr rfl
          intro z _
          ring
        · apply Finset.sum_congr rfl
          intro c _
          ring
      _ = ∑ c : γ, wOutside c *
          ((∑ z : Fin m → Bool,
            wMiddle z * productIndicator F ((a, z), c)) -
            productIndicator F ((a, fun _ : Fin m => false), c)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro c _
        calc
          (∑ z : Fin m → Bool,
              wOutside c * (wMiddle z * productIndicator F ((a, z), c))) -
              wOutside c * productIndicator F ((a, fun _ : Fin m => false), c) =
            wOutside c * (∑ z : Fin m → Bool,
              wMiddle z * productIndicator F ((a, z), c)) -
              wOutside c * productIndicator F ((a, fun _ : Fin m => false), c) := by
                rw [← Finset.mul_sum]
          _ = wOutside c *
              ((∑ z : Fin m → Bool,
                wMiddle z * productIndicator F ((a, z), c)) -
                productIndicator F ((a, fun _ : Fin m => false), c)) := by
                ring
      _ = _ := by
        simp_rw [hindicator]
  rw [hdiff]
  calc
    |∑ c : γ, wOutside c *
        ((∑ z : Fin m → Bool,
            wMiddle z * productIndicator
              (Finset.univ.filter
                (fun z : Fin m → Bool => ((a, z), c) ∈ F)) z) -
          productIndicator
            (Finset.univ.filter
              (fun z : Fin m → Bool => ((a, z), c) ∈ F))
            (fun _ : Fin m => false))| ≤
        ∑ c : γ, |wOutside c *
          ((∑ z : Fin m → Bool,
              wMiddle z * productIndicator
                (Finset.univ.filter
                  (fun z : Fin m → Bool => ((a, z), c) ∈ F)) z) -
            productIndicator
              (Finset.univ.filter
                (fun z : Fin m → Bool => ((a, z), c) ∈ F))
              (fun _ : Fin m => false))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ c : γ, wOutside c *
          |(∑ z : Fin m → Bool,
              wMiddle z * productIndicator
                (Finset.univ.filter
                  (fun z : Fin m → Bool => ((a, z), c) ∈ F)) z) -
            productIndicator
              (Finset.univ.filter
                (fun z : Fin m → Bool => ((a, z), c) ∈ F))
              (fun _ : Fin m => false)| := by
      apply Finset.sum_congr rfl
      intro c _
      rw [abs_mul, abs_of_nonneg (hOutside c)]
    _ ≤ ∑ c : γ, wOutside c *
          (boolBoundaryMass wMiddle
            (Finset.univ.filter
              (fun z : Fin m → Bool => ((a, z), c) ∈ F)) / wmin) := by
      apply Finset.sum_le_sum
      intro c _
      exact mul_le_mul_of_nonneg_left (hscalar c) (hOutside c)
    _ = productBlockBoundaryMass wInside wMiddle wOutside F a /
        (wInside a * wmin) := by
      unfold productBlockBoundaryMass
      have hInside_ne : wInside a ≠ 0 := ne_of_gt hInside
      have hwmin_ne : wmin ≠ 0 := ne_of_gt hwmin_pos
      calc
        ∑ c : γ, wOutside c *
            (boolBoundaryMass wMiddle
              (Finset.univ.filter
                (fun z : Fin m → Bool => ((a, z), c) ∈ F)) / wmin) =
            ∑ c : γ,
              (wOutside c * boolBoundaryMass wMiddle
                (Finset.univ.filter
                  (fun z : Fin m → Bool => ((a, z), c) ∈ F))) / wmin := by
              apply Finset.sum_congr rfl
              intro c _
              ring

        _ = (∑ c : γ, wOutside c * boolBoundaryMass wMiddle
              (Finset.univ.filter
                (fun z : Fin m → Bool => ((a, z), c) ∈ F))) / wmin := by
              rw [← Finset.sum_div]
        _ = (∑ c : γ, wOutside c *
              (wInside a * boolBoundaryMass wMiddle
                (Finset.univ.filter
                  (fun z : Fin m → Bool => ((a, z), c) ∈ F)))) /
              (wInside a * wmin) := by
              field_simp
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro c _
              ring

open Classical in
lemma extensionMass_block_sub_false_abs_le_twoK_influenceThreshold
    {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s)
    (q : ℝ) (F : Finset (Fin n → Bool))
    (a : Fin r → Bool) (k : ℕ) (hm : m ≤ 2 * k)
    (hq0 : 0 < q) (hq1 : q < 1)
    (wmin : ℝ) (hwmin_pos : 0 < wmin)
    (hwmin : ∀ z : Fin m → Bool,
      wmin ≤ Boolean.MultilinearPoly.cubeWeight m q z)
    (hInfl : ∀ i : Fin m,
      RussoMargulis.coordinateInfluence n q F (middleCoordinate e i) <
        ((2 : ℝ) ^ (10 * k))⁻¹)
    (hmono : RussoMargulis.monotoneFamily F) :
    |(∑ z : Fin m → Bool,
        Boolean.MultilinearPoly.cubeWeight m q z *
          extensionMass (fun c : Fin s → Bool =>
            Boolean.MultilinearPoly.cubeWeight s q c)
            (productFamilyOfGlobal e F) (a, z)) -
        extensionMass (fun c : Fin s → Bool =>
          Boolean.MultilinearPoly.cubeWeight s q c)
          (productFamilyOfGlobal e F)
          (a, fun _ : Fin m => false)| ≤
      (((2 * k : ℕ) : ℝ) * ((2 : ℝ) ^ (10 * k))⁻¹) /
        (Boolean.MultilinearPoly.cubeWeight r q a * wmin) := by
  have hq0' : 0 ≤ q := le_of_lt hq0
  have hq1' : q ≤ 1 := le_of_lt hq1
  have hInside : 0 < Boolean.MultilinearPoly.cubeWeight r q a := by
    unfold Boolean.MultilinearPoly.cubeWeight
    apply Finset.prod_pos
    intro i _
    cases a i <;> simp [hq0, sub_pos.mpr hq1]
  have hMiddle : ∀ z : Fin m → Bool,
      0 ≤ Boolean.MultilinearPoly.cubeWeight m q z := by
    intro z
    exact Boolean.MultilinearPoly.cubeWeight_nonneg m hq0' hq1' z
  have hMiddle_sum :
      ∑ z : Fin m → Bool, Boolean.MultilinearPoly.cubeWeight m q z = 1 :=
    Boolean.MultilinearPoly.sum_cubeWeight_eq_one m q
  have hOutside : ∀ c : Fin s → Bool,
      0 ≤ Boolean.MultilinearPoly.cubeWeight s q c := by
    intro c
    exact Boolean.MultilinearPoly.cubeWeight_nonneg s hq0' hq1' c
  have hboundary := productBlockBoundaryMass_le_twoK_influenceThreshold
    e q F a k hm hq0' hq1' hInfl
  have hloss := extensionMass_block_sub_false_abs_le_boundary_div
    (fun a => Boolean.MultilinearPoly.cubeWeight r q a)
    (Boolean.MultilinearPoly.cubeWeight m q)
    (fun c => Boolean.MultilinearPoly.cubeWeight s q c)
    hMiddle hMiddle_sum wmin hwmin_pos hwmin hOutside
    (productFamilyOfGlobal e F) a hInside
    (productFamilyOfGlobal_monotone e F hmono)
  calc
    |(∑ z : Fin m → Bool,
        Boolean.MultilinearPoly.cubeWeight m q z *
          extensionMass (fun c : Fin s → Bool =>
            Boolean.MultilinearPoly.cubeWeight s q c)
            (productFamilyOfGlobal e F) (a, z)) -
        extensionMass (fun c : Fin s → Bool =>
          Boolean.MultilinearPoly.cubeWeight s q c)
          (productFamilyOfGlobal e F)
          (a, fun _ : Fin m => false)| ≤
      productBlockBoundaryMass
        (fun a => Boolean.MultilinearPoly.cubeWeight r q a)
        (Boolean.MultilinearPoly.cubeWeight m q)
        (fun c : Fin s → Bool => Boolean.MultilinearPoly.cubeWeight s q c)
        (productFamilyOfGlobal e F) a /
          (Boolean.MultilinearPoly.cubeWeight r q a * wmin) := hloss
    _ ≤ (((2 * k : ℕ) : ℝ) * ((2 : ℝ) ^ (10 * k))⁻¹) /
        (Boolean.MultilinearPoly.cubeWeight r q a * wmin) := by
      exact div_le_div_of_nonneg_right hboundary
        (le_of_lt (mul_pos hInside hwmin_pos))

/-- A monotone family has at least as much extension mass after fixing an
additional block to its top assignment. -/
lemma extensionMass_weighted_le_of_monotone
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [LE β]
    (wMiddle : β → ℝ) (wOutside : γ → ℝ)
    (hMiddle : ∀ b, 0 ≤ wMiddle b)
    (hMiddle_sum : ∑ b, wMiddle b = 1)
    (hOutside : ∀ c, 0 ≤ wOutside c)
    (F : Finset ((α × β) × γ))
    (hmono : ∀ a b₁ b₂ c,
      ((a, b₁), c) ∈ F → b₁ ≤ b₂ → ((a, b₂), c) ∈ F)
    (btop : β) (htop : ∀ b, b ≤ btop) (a : α) :
    ∑ b, wMiddle b * extensionMass wOutside F (a, b) ≤
      extensionMass wOutside F (a, btop) := by
  unfold extensionMass
  calc
    (∑ b, wMiddle b *
        ∑ c, productIndicator F ((a, b), c) * wOutside c) =
        ∑ b, ∑ c, wMiddle b *
          (productIndicator F ((a, b), c) * wOutside c) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
    _ ≤ ∑ b, ∑ c, wMiddle b *
          (productIndicator F ((a, btop), c) * wOutside c) := by
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro c _
      have hind :
          productIndicator F ((a, b), c) ≤
            productIndicator F ((a, btop), c) := by
        by_cases hmem : ((a, b), c) ∈ F
        · have htopmem := hmono a b btop c hmem (htop b)
          simp [productIndicator, hmem, htopmem]
        · simp only [productIndicator, hmem, ite_false]
          split <;> norm_num
      have hmul :
          productIndicator F ((a, b), c) * wOutside c ≤
            productIndicator F ((a, btop), c) * wOutside c :=
        mul_le_mul_of_nonneg_right hind (hOutside c)
      exact mul_le_mul_of_nonneg_left hmul (hMiddle b)
    _ = (∑ b, wMiddle b) *
          (∑ c, productIndicator F ((a, btop), c) * wOutside c) := by
      rw [Fintype.sum_mul_sum]
    _ = _ := by
      rw [hMiddle_sum]
      simp

/-- The threshold family of `F` at level `θ`: the pairs `(a, b)` whose trace `a` has extension
mass `extensionMass wOutside F a` greater than `θ`. -/
def thresholdFamily {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (wOutside : β → ℝ) (F : Finset (α × β)) (θ : ℝ) : Finset (α × β) :=
  Finset.univ.filter (fun z => θ < extensionMass wOutside F z.1)

lemma productFamilyMass_eq_sum_extensionMass
    {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (wInside : α → ℝ) (wOutside : β → ℝ)
    (F : Finset (α × β)) :
    productFamilyMass wInside wOutside F =
      ∑ a : α, wInside a * extensionMass wOutside F a := by
  unfold productFamilyMass extensionMass
  apply Finset.sum_congr rfl
  intro a _
  calc
    (∑ b : β,
        productIndicator F (a, b) * (wInside a * wOutside b)) =
        ∑ b : β,
          wInside a * (productIndicator F (a, b) * wOutside b) := by
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = wInside a * ∑ b : β,
        productIndicator F (a, b) * wOutside b := by
      rw [Finset.mul_sum]

lemma thresholdFamily_mem
    {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (wOutside : β → ℝ) (F : Finset (α × β)) (θ : ℝ)
    (a : α) (b : β) :
    (a, b) ∈ thresholdFamily wOutside F θ ↔
      θ < extensionMass wOutside F a := by
  simp [thresholdFamily]

lemma productFamilyMass_symmDiff_le_add
    {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (wInside : α → ℝ) (wOutside : β → ℝ)
    (hweight : ∀ a b, 0 ≤ wInside a * wOutside b)
    (A B C : Finset (α × β)) :
    productFamilyMass wInside wOutside (A ∆ C) ≤
      productFamilyMass wInside wOutside (A ∆ B) +
        productFamilyMass wInside wOutside (B ∆ C) := by
  unfold productFamilyMass
  calc
    (∑ a : α, ∑ b : β,
        productIndicator (A ∆ C) (a, b) * (wInside a * wOutside b)) ≤
        ∑ a : α,
          ((∑ b : β,
              productIndicator (A ∆ B) (a, b) *
                (wInside a * wOutside b)) +
            ∑ b : β,
              productIndicator (B ∆ C) (a, b) *
                (wInside a * wOutside b)) := by
      apply Finset.sum_le_sum
      intro a _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro b _
      have hpoint :
          (if (a, b) ∈ A ∆ C then (1 : ℝ) else 0) ≤
            (if (a, b) ∈ A ∆ B then (1 : ℝ) else 0) +
              (if (a, b) ∈ B ∆ C then (1 : ℝ) else 0) := by
        by_cases hA : (a, b) ∈ A <;>
          by_cases hB : (a, b) ∈ B <;>
          by_cases hC : (a, b) ∈ C <;>
          simp [Finset.mem_symmDiff, hA, hB, hC]
      have hpoint' :
          productIndicator (A ∆ C) (a, b) ≤
            productIndicator (A ∆ B) (a, b) +
              productIndicator (B ∆ C) (a, b) := by
        simpa [productIndicator] using hpoint
      calc
        productIndicator (A ∆ C) (a, b) *
              (wInside a * wOutside b) ≤
            (productIndicator (A ∆ B) (a, b) +
              productIndicator (B ∆ C) (a, b)) *
              (wInside a * wOutside b) :=
          mul_le_mul_of_nonneg_right hpoint' (hweight a b)
        _ = productIndicator (A ∆ B) (a, b) *
              (wInside a * wOutside b) +
            productIndicator (B ∆ C) (a, b) *
              (wInside a * wOutside b) := by ring
    _ = (∑ a : α, ∑ b : β,
          productIndicator (A ∆ B) (a, b) *
            (wInside a * wOutside b)) +
        ∑ a : α, ∑ b : β,
          productIndicator (B ∆ C) (a, b) *
            (wInside a * wOutside b) := by
      rw [Finset.sum_add_distrib]

lemma extensionMass_symmDiff_complement
    {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (wOutside : β → ℝ) (hweight : ∑ b : β, wOutside b = 1)
    (F : Finset (α × β)) (a : α) (θ : ℝ)
    (hθ : θ < extensionMass wOutside F a) :
    (∑ b : β,
      productIndicator (F ∆ thresholdFamily wOutside F θ) (a, b) *
        wOutside b) =
      1 - extensionMass wOutside F a := by
  have hmem : ∀ b : β, (a, b) ∈ thresholdFamily wOutside F θ := by
    intro b
    exact (thresholdFamily_mem wOutside F θ a b).2 hθ
  calc
    (∑ b : β,
        productIndicator (F ∆ thresholdFamily wOutside F θ) (a, b) *
          wOutside b) =
        ∑ b : β, (1 - productIndicator F (a, b)) * wOutside b := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases hF : (a, b) ∈ F
      · simp [productIndicator, Finset.mem_symmDiff, hF, hmem b]
      · simp [productIndicator, Finset.mem_symmDiff, hF, hmem b]
    _ = ∑ b : β,
        (wOutside b - productIndicator F (a, b) * wOutside b) := by
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = (∑ b : β, wOutside b) -
        ∑ b : β, productIndicator F (a, b) * wOutside b := by
      rw [Finset.sum_sub_distrib]
    _ = 1 - extensionMass wOutside F a := by
      rw [hweight]
      rfl

lemma extensionMass_symmDiff_all
    {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (wOutside : β → ℝ) (hweight : ∑ b : β, wOutside b = 1)
    (F : Finset (α × β)) (a : α) (θ₁ θ₂ : ℝ)
    (hθ₁ : θ₁ < extensionMass wOutside F a)
    (hθ₂ : ¬ θ₂ < extensionMass wOutside F a) :
    (∑ b : β,
      productIndicator
        (thresholdFamily wOutside F θ₁ ∆ thresholdFamily wOutside F θ₂)
        (a, b) * wOutside b) = 1 := by
  have hmem₁ : ∀ b : β, (a, b) ∈ thresholdFamily wOutside F θ₁ := by
    intro b
    exact (thresholdFamily_mem wOutside F θ₁ a b).2 hθ₁
  have hmem₂ : ∀ b : β, (a, b) ∉ thresholdFamily wOutside F θ₂ := by
    intro b hmem
    exact hθ₂ ((thresholdFamily_mem wOutside F θ₂ a b).1 hmem)
  calc
    (∑ b : β,
        productIndicator
          (thresholdFamily wOutside F θ₁ ∆ thresholdFamily wOutside F θ₂)
          (a, b) * wOutside b) =
        ∑ b : β, wOutside b := by
      apply Finset.sum_congr rfl
      intro b _
      simp [productIndicator, Finset.mem_symmDiff, hmem₁ b, hmem₂ b]
    _ = 1 := hweight

lemma extensionMass_symmDiff_zero_of_threshold_agree
    {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (wOutside : β → ℝ) (F : Finset (α × β)) (a : α)
    (θ₁ θ₂ : ℝ)
    (hagrees : (θ₁ < extensionMass wOutside F a) ↔
      (θ₂ < extensionMass wOutside F a)) :
    (∑ b : β,
      productIndicator
        (thresholdFamily wOutside F θ₁ ∆ thresholdFamily wOutside F θ₂)
        (a, b) * wOutside b) = 0 := by
  have hmem : ∀ b : β,
      ((a, b) ∈ thresholdFamily wOutside F θ₁) ↔
        (a, b) ∈ thresholdFamily wOutside F θ₂ := by
    intro b
    rw [thresholdFamily_mem, thresholdFamily_mem, hagrees]
  apply Finset.sum_eq_zero
  intro b _
  simp [productIndicator, Finset.mem_symmDiff, hmem b]

lemma extensionMass_nonneg
    {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (wOutside : β → ℝ) (hweight : ∀ b, 0 ≤ wOutside b)
    (F : Finset (α × β)) (a : α) :
    0 ≤ extensionMass wOutside F a := by
  unfold extensionMass
  apply Finset.sum_nonneg
  intro b _
  by_cases h : (a, b) ∈ F
  · simp [productIndicator, h, hweight b]
  · simp [productIndicator, h]

/-- The `1/2`-conditional majority is the closest family to `F`, in product mass of the
symmetric difference, among families `G` that are constant on each outside fiber. -/
theorem productFamilyMass_symmDiff_thresholdFamily_le
    {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (wInside : α → ℝ) (wOutside : β → ℝ)
    (hInside : ∀ a, 0 ≤ wInside a)
    (hOutside_sum : ∑ b : β, wOutside b = 1)
    (F G : Finset (α × β))
    (hG : ∀ a b₁ b₂, ((a, b₁) ∈ G ↔ (a, b₂) ∈ G)) :
    productFamilyMass wInside wOutside
        (F ∆ thresholdFamily wOutside F (1 / 2 : ℝ)) ≤
      productFamilyMass wInside wOutside (F ∆ G) := by
  classical
  have hfiber : ∀ a : α,
      extensionMass wOutside
          (F ∆ thresholdFamily wOutside F (1 / 2 : ℝ)) a ≤
        extensionMass wOutside (F ∆ G) a := by
    intro a
    have hThreshold_comp :
        ∀ hmajor : (1 / 2 : ℝ) < extensionMass wOutside F a,
          extensionMass wOutside
              (F ∆ thresholdFamily wOutside F (1 / 2 : ℝ)) a =
            1 - extensionMass wOutside F a := by
      intro hmajor
      have hTcomp := extensionMass_symmDiff_complement
        wOutside hOutside_sum F a (1 / 2 : ℝ) hmajor
      simpa [extensionMass] using hTcomp
    have hThreshold_same :
        ∀ hmajor : ¬ (1 / 2 : ℝ) < extensionMass wOutside F a,
          extensionMass wOutside
              (F ∆ thresholdFamily wOutside F (1 / 2 : ℝ)) a =
            extensionMass wOutside F a := by
      intro hmajor
      have hTnone : ∀ b : β,
          (a, b) ∉ thresholdFamily wOutside F (1 / 2 : ℝ) := by
        intro b hb
        exact hmajor ((thresholdFamily_mem wOutside F
          (1 / 2 : ℝ) a b).1 hb)
      unfold extensionMass
      apply Finset.sum_congr rfl
      intro b _
      have hT : (a, b) ∉ thresholdFamily wOutside F (1 / 2 : ℝ) :=
        hTnone b
      by_cases hF : (a, b) ∈ F
      · have hsymm : (a, b) ∈
            F ∆ thresholdFamily wOutside F (1 / 2 : ℝ) :=
          Finset.mem_symmDiff.mpr (Or.inl ⟨hF, hT⟩)
        have hsymm' :
            productIndicator
                (F ∆ thresholdFamily wOutside F (1 / 2 : ℝ)) (a, b) = 1 := by
          unfold productIndicator
          rw [ite_eq_left hsymm]
        have hF' : productIndicator F (a, b) = 1 := by
          simp [productIndicator, hF]
        rw [hsymm', hF']
      · have hsymm : (a, b) ∉
            F ∆ thresholdFamily wOutside F (1 / 2 : ℝ) := by
          intro h
          rcases Finset.mem_symmDiff.mp h with h' | h'
          · exact hF h'.1
          · exact hT h'.1
        have hsymm' :
            productIndicator
                (F ∆ thresholdFamily wOutside F (1 / 2 : ℝ)) (a, b) = 0 := by
          unfold productIndicator
          rw [ite_eq_right hsymm]
        have hF' : productIndicator F (a, b) = 0 := by
          simp [productIndicator, hF]
        rw [hsymm', hF']
    by_cases hGexists : ∃ b : β, (a, b) ∈ G
    · obtain ⟨b₀, hb₀⟩ := hGexists
      have hGall : ∀ b : β, (a, b) ∈ G := by
        intro b
        exact (hG a b₀ b).mp hb₀
      have hGcomp :
          extensionMass wOutside (F ∆ G) a =
            1 - extensionMass wOutside F a := by
        unfold extensionMass
        calc
          (∑ b : β,
              productIndicator (F ∆ G) (a, b) * wOutside b) =
              ∑ b : β, (1 - productIndicator F (a, b)) * wOutside b := by
            apply Finset.sum_congr rfl
            intro b _
            by_cases hF : (a, b) ∈ F
            · simp [productIndicator, Finset.mem_symmDiff, hF, hGall b]
            · simp [productIndicator, Finset.mem_symmDiff, hF, hGall b]
          _ = ∑ b : β,
              (wOutside b - productIndicator F (a, b) * wOutside b) := by
            apply Finset.sum_congr rfl
            intro b _
            ring
          _ = (∑ b : β, wOutside b) -
              ∑ b : β, productIndicator F (a, b) * wOutside b := by
            rw [Finset.sum_sub_distrib]
          _ = 1 - extensionMass wOutside F a := by
            rw [hOutside_sum]
            rfl
      by_cases hmajor : (1 / 2 : ℝ) < extensionMass wOutside F a
      · rw [hThreshold_comp hmajor, hGcomp]
      · rw [hThreshold_same hmajor, hGcomp]
        have hm : extensionMass wOutside F a ≤ (1 / 2 : ℝ) :=
          le_of_not_gt hmajor
        linarith
    · have hGnone : ∀ b : β, (a, b) ∉ G := by
        intro b hb
        exact hGexists ⟨b, hb⟩
      have hGsame :
          extensionMass wOutside (F ∆ G) a =
            extensionMass wOutside F a := by
        unfold extensionMass
        apply Finset.sum_congr rfl
        intro b _
        have hG' : (a, b) ∉ G := hGnone b
        by_cases hF : (a, b) ∈ F
        · have hsymm : (a, b) ∈ F ∆ G :=
            Finset.mem_symmDiff.mpr (Or.inl ⟨hF, hG'⟩)
          have hsymm' : productIndicator (F ∆ G) (a, b) = 1 := by
            unfold productIndicator
            rw [ite_eq_left hsymm]
          have hF' : productIndicator F (a, b) = 1 := by
            simp [productIndicator, hF]
          rw [hsymm', hF']
        · have hsymm : (a, b) ∉ F ∆ G := by
            intro h
            rcases Finset.mem_symmDiff.mp h with h' | h'
            · exact hF h'.1
            · exact hG' h'.1
          have hsymm' : productIndicator (F ∆ G) (a, b) = 0 := by
            unfold productIndicator
            rw [ite_eq_right hsymm]
          have hF' : productIndicator F (a, b) = 0 := by
            simp [productIndicator, hF]
          rw [hsymm', hF']
      by_cases hmajor : (1 / 2 : ℝ) < extensionMass wOutside F a
      · rw [hThreshold_comp hmajor, hGsame]
        linarith
      · rw [hThreshold_same hmajor, hGsame]
  rw [productFamilyMass_eq_sum_extensionMass,
    productFamilyMass_eq_sum_extensionMass]
  apply Finset.sum_le_sum
  intro a _
  exact mul_le_mul_of_nonneg_left (hfiber a) (hInside a)

lemma threshold_between_le_four_mul
    {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (wInside : α → ℝ) (wOutside : β → ℝ)
    (hInside : ∀ a, 0 ≤ wInside a)
    (hOutside : ∀ b, 0 ≤ wOutside b)
    (hOutside_sum : ∑ b : β, wOutside b = 1)
    (F : Finset (α × β)) :
    productFamilyMass wInside wOutside
        (thresholdFamily wOutside F (1 / 2 : ℝ) ∆
          thresholdFamily wOutside F (3 / 4 : ℝ)) ≤
      4 * productFamilyMass wInside wOutside
        (F ∆ thresholdFamily wOutside F (1 / 2 : ℝ)) := by
  rw [productFamilyMass_eq_sum_extensionMass,
    productFamilyMass_eq_sum_extensionMass]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  let m := extensionMass wOutside F a
  by_cases hhalf : (1 / 2 : ℝ) < m
  · by_cases hthree : (3 / 4 : ℝ) < m
    · have hhalf' : (1 / 2 : ℝ) < extensionMass wOutside F a := by
        simpa [m] using hhalf
      have hthree' : (3 / 4 : ℝ) < extensionMass wOutside F a := by
        simpa [m] using hthree
      have hagree :
          ((1 / 2 : ℝ) < extensionMass wOutside F a) ↔
            ((3 / 4 : ℝ) < extensionMass wOutside F a) :=
        ⟨fun _ => hthree', fun _ => hhalf'⟩
      have hzero := extensionMass_symmDiff_zero_of_threshold_agree
        wOutside F a (1 / 2 : ℝ) (3 / 4 : ℝ) hagree
      have hzero' : extensionMass wOutside
          (thresholdFamily wOutside F (1 / 2 : ℝ) ∆
            thresholdFamily wOutside F (3 / 4 : ℝ)) a = 0 := by
        simpa [extensionMass] using hzero
      have hright : 0 ≤ 4 * (wInside a *
          extensionMass wOutside
            (F ∆ thresholdFamily wOutside F (1 / 2 : ℝ)) a) := by
        have hnonneg₀ := extensionMass_nonneg wOutside hOutside
          (thresholdFamily wOutside F (1 / 2 : ℝ) ∆ F) a
        have hnonneg : 0 ≤ extensionMass wOutside
            (F ∆ thresholdFamily wOutside F (1 / 2 : ℝ)) a := by
          simpa only [symmDiff_comm] using hnonneg₀
        exact mul_nonneg (by norm_num)
          (mul_nonneg (hInside a) hnonneg)
      rw [hzero']
      nlinarith [hright]
    · have hhalf' : (1 / 2 : ℝ) < extensionMass wOutside F a := by
        simpa [m] using hhalf
      have hthree' : ¬ (3 / 4 : ℝ) < extensionMass wOutside F a := by
        simpa [m] using hthree
      have hall := extensionMass_symmDiff_all wOutside hOutside_sum F a
        (1 / 2 : ℝ) (3 / 4 : ℝ) hhalf' hthree'
      have hcomp := extensionMass_symmDiff_complement wOutside hOutside_sum F a
        (1 / 2 : ℝ) hhalf'
      have hall' : extensionMass wOutside
          (thresholdFamily wOutside F (1 / 2 : ℝ) ∆
            thresholdFamily wOutside F (3 / 4 : ℝ)) a = 1 := by
        simpa [extensionMass] using hall
      have hcomp' : extensionMass wOutside
          (F ∆ thresholdFamily wOutside F (1 / 2 : ℝ)) a =
            1 - extensionMass wOutside F a := by
        simpa [extensionMass] using hcomp
      have hone : (1 : ℝ) ≤ 4 * (1 - extensionMass wOutside F a) := by
        linarith
      have hmul := mul_le_mul_of_nonneg_left hone (hInside a)
      calc
        wInside a * (extensionMass wOutside
            (thresholdFamily wOutside F (1 / 2 : ℝ) ∆
              thresholdFamily wOutside F (3 / 4 : ℝ)) a) =
            wInside a * 1 := by rw [hall']
        _ ≤ wInside a * (4 * (1 - extensionMass wOutside F a)) := hmul
        _ = 4 * (wInside a * extensionMass wOutside
            (F ∆ thresholdFamily wOutside F (1 / 2 : ℝ)) a) := by
          rw [hcomp']
          ring
  · have hhalf' : ¬ (1 / 2 : ℝ) < extensionMass wOutside F a := by
      simpa [m] using hhalf
    have hthree' : ¬ (3 / 4 : ℝ) < extensionMass wOutside F a := by
      intro h
      exact hhalf' (by linarith)
    have hagree :
        ((1 / 2 : ℝ) < extensionMass wOutside F a) ↔
          ((3 / 4 : ℝ) < extensionMass wOutside F a) :=
      ⟨fun h => False.elim (hhalf' h), fun h => False.elim (hthree' h)⟩
    have hzero := extensionMass_symmDiff_zero_of_threshold_agree
      wOutside F a (1 / 2 : ℝ) (3 / 4 : ℝ) hagree
    have hzero' : extensionMass wOutside
        (thresholdFamily wOutside F (1 / 2 : ℝ) ∆
          thresholdFamily wOutside F (3 / 4 : ℝ)) a = 0 := by
      simpa [extensionMass] using hzero
    have hright : 0 ≤ 4 * (wInside a *
        extensionMass wOutside
          (F ∆ thresholdFamily wOutside F (1 / 2 : ℝ)) a) := by
      have hnonneg₀ := extensionMass_nonneg wOutside hOutside
        (thresholdFamily wOutside F (1 / 2 : ℝ) ∆ F) a
      have hnonneg : 0 ≤ extensionMass wOutside
          (F ∆ thresholdFamily wOutside F (1 / 2 : ℝ)) a := by
        simpa only [symmDiff_comm] using hnonneg₀
      exact mul_nonneg (by norm_num)
        (mul_nonneg (hInside a) hnonneg)
    rw [hzero']
    nlinarith [hright]

/-- The paper's `(1/2)`-to-`(3/4)` majority rounding estimate: if `F` is `η`-close to its
`1/2`-threshold family, it is `5η`-close to its `3/4`-threshold family. -/
theorem majorityThreeQuarter_close
    {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (wInside : α → ℝ) (wOutside : β → ℝ)
    (hInside : ∀ a, 0 ≤ wInside a)
    (hOutside : ∀ b, 0 ≤ wOutside b)
    (hOutside_sum : ∑ b : β, wOutside b = 1)
    (F : Finset (α × β)) (η : ℝ)
    (hhalf : productFamilyMass wInside wOutside
        (F ∆ thresholdFamily wOutside F (1 / 2 : ℝ)) ≤ η) :
    productFamilyMass wInside wOutside
        (F ∆ thresholdFamily wOutside F (3 / 4 : ℝ)) ≤ 5 * η := by
  have hweight : ∀ a b, 0 ≤ wInside a * wOutside b := by
    intro a b
    exact mul_nonneg (hInside a) (hOutside b)
  have htriangle := productFamilyMass_symmDiff_le_add
    wInside wOutside hweight F
      (thresholdFamily wOutside F (1 / 2 : ℝ))
      (thresholdFamily wOutside F (3 / 4 : ℝ))
  have hbetween := threshold_between_le_four_mul
    wInside wOutside hInside hOutside hOutside_sum F
  calc
    productFamilyMass wInside wOutside
        (F ∆ thresholdFamily wOutside F (3 / 4 : ℝ)) ≤
        productFamilyMass wInside wOutside
            (F ∆ thresholdFamily wOutside F (1 / 2 : ℝ)) +
          productFamilyMass wInside wOutside
            (thresholdFamily wOutside F (1 / 2 : ℝ) ∆
              thresholdFamily wOutside F (3 / 4 : ℝ)) := htriangle
    _ ≤ productFamilyMass wInside wOutside
          (F ∆ thresholdFamily wOutside F (1 / 2 : ℝ)) +
        4 * productFamilyMass wInside wOutside
          (F ∆ thresholdFamily wOutside F (1 / 2 : ℝ)) := by
      calc
        _ = productFamilyMass wInside wOutside
              (thresholdFamily wOutside F (1 / 2 : ℝ) ∆
                thresholdFamily wOutside F (3 / 4 : ℝ)) +
            productFamilyMass wInside wOutside
              (F ∆ thresholdFamily wOutside F (1 / 2 : ℝ)) := by ring
        _ ≤ 4 * productFamilyMass wInside wOutside
              (F ∆ thresholdFamily wOutside F (1 / 2 : ℝ)) +
            productFamilyMass wInside wOutside
              (F ∆ thresholdFamily wOutside F (1 / 2 : ℝ)) :=
          add_le_add_left hbetween _
        _ = _ := by ring
    _ = 5 * productFamilyMass wInside wOutside
        (F ∆ thresholdFamily wOutside F (1 / 2 : ℝ)) := by ring
    _ ≤ 5 * η :=
      mul_le_mul_of_nonneg_left hhalf (by norm_num)

/-- Positive remaining mass forces the (3/4)-threshold family to be nonempty. -/
theorem majorityThreeQuarter_nonempty
    {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (wInside : α → ℝ) (wOutside : β → ℝ)
    (hInside : ∀ a, 0 ≤ wInside a)
    (hOutside : ∀ b, 0 ≤ wOutside b)
    (hOutside_sum : ∑ b : β, wOutside b = 1)
    (F : Finset (α × β)) (η : ℝ)
    (hF : 5 * η < productFamilyMass wInside wOutside F)
    (hhalf : productFamilyMass wInside wOutside
        (F ∆ thresholdFamily wOutside F (1 / 2 : ℝ)) ≤ η) :
    (thresholdFamily wOutside F (3 / 4 : ℝ)).Nonempty := by
  classical
  have hclose := majorityThreeQuarter_close wInside wOutside
    hInside hOutside hOutside_sum F η hhalf
  by_contra hnonempty
  have hempty : thresholdFamily wOutside F (3 / 4 : ℝ) = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp hnonempty
  have hsymmDiff_empty : F ∆ (∅ : Finset (α × β)) = F := by
    ext z
    simp [Finset.mem_symmDiff]
  rw [hempty, hsymmDiff_empty] at hclose
  have hmass : productFamilyMass wInside wOutside F ≤ 5 * η := by
    exact hclose
  exact (not_lt_of_ge hmass) hF

/-- The paper's claim that the `3/4`-threshold family is nonempty, with `η = ε / 20`: a family of
mass at least `ε / 2` that is `ε / 20`-close to its `1/2`-majority has a trace of conditional
mass above `3/4`. -/
theorem majorityThreeQuarter_nonempty_of_mass
    {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (wInside : α → ℝ) (wOutside : β → ℝ)
    (hInside : ∀ a, 0 ≤ wInside a)
    (hOutside : ∀ b, 0 ≤ wOutside b)
    (hOutside_sum : ∑ b : β, wOutside b = 1)
    (F : Finset (α × β)) (ε : ℝ) (hε : 0 < ε)
    (hF : ε / 2 ≤ productFamilyMass wInside wOutside F)
    (hhalf : productFamilyMass wInside wOutside
        (F ∆ thresholdFamily wOutside F (1 / 2 : ℝ)) ≤ ε / 20) :
    (thresholdFamily wOutside F (3 / 4 : ℝ)).Nonempty := by
  classical
  apply majorityThreeQuarter_nonempty wInside wOutside
    hInside hOutside hOutside_sum F (ε / 20)
  · nlinarith
  · exact hhalf

/-! ## The Boolean-cube trace/complement realization -/

/-- The coordinates in `J`, as a type. -/
abbrev cubeInsideIndex (n : ℕ) (J : Finset (Fin n)) :=
  {i // i ∈ (↑J : Set (Fin n))}

/-- The old-block assignment that agrees with the trace `aJ` on `jSet` and is `true` on
`pSet \ jSet`. -/
def fullOldAssignment
    (n : ℕ) (jSet pSet dSet : Finset (Fin n)) (hJP : jSet ⊆ pSet)
    (aJ : cubeInsideIndex n jSet → Bool) :
    Fin (Fintype.card (finsetMember n pSet)) → Bool :=
  let e := fullThreeFinEquivOnOutside n jSet pSet dSet hJP
  fun i =>
    if hi : (e.symm (Sum.inl (Sum.inl i)) : Fin n) ∈ jSet then
      aJ ⟨e.symm (Sum.inl (Sum.inl i)), Finset.mem_coe.mpr hi⟩
    else true

/-- The coordinates outside `J`, as a type. -/
abbrev cubeOutsideIndex (n : ℕ) (J : Finset (Fin n)) :=
  {i // i ∈ (↑J : Set (Fin n))ᶜ}

/-- Split a function on a disjoint sum into its two restrictions. -/
def splitPiEquiv {α β γ : Type*} :
    (α ⊕ β → γ) ≃ ((α → γ) × (β → γ)) where
  toFun f := (fun a => f (Sum.inl a), fun b => f (Sum.inr b))
  invFun z := Sum.elim z.1 z.2
  left_inv f := by
    funext x
    cases x <;> rfl
  right_inv z := by
    rcases z with ⟨a, b⟩
    rfl

/-- The Boolean-cube equivalence exposing a trace on `J` and on `Jᶜ`. -/
def cubeSplitEquiv (n : ℕ) (J : Finset (Fin n)) :
    Boolean.BooleanCube n ≃
      ((cubeInsideIndex n J → Bool) × (cubeOutsideIndex n J → Bool)) :=
  (Equiv.arrowCongr
    (Equiv.Set.sumCompl (↑J : Set (Fin n))).symm
    (Equiv.refl Bool)).trans splitPiEquiv

/-- Transport a Boolean family to its trace/complement product. -/
def cubeSplitFamily (n : ℕ) (J : Finset (Fin n))
    (F : Finset (Boolean.BooleanCube n)) :
    Finset ((cubeInsideIndex n J → Bool) × (cubeOutsideIndex n J → Bool)) :=
  F.map (cubeSplitEquiv n J).toEmbedding

/-- Transport a trace/complement family back to the Boolean cube. -/
def cubeSplitFamilyBack (n : ℕ) (J : Finset (Fin n))
    (F : Finset ((cubeInsideIndex n J → Bool) × (cubeOutsideIndex n J → Bool))) :
    Finset (Boolean.BooleanCube n) :=
  F.map (cubeSplitEquiv n J).symm.toEmbedding

lemma mem_cubeSplitFamily
    (n : ℕ) (J : Finset (Fin n)) (F : Finset (Boolean.BooleanCube n))
    (x : Boolean.BooleanCube n) :
    cubeSplitEquiv n J x ∈ cubeSplitFamily n J F ↔ x ∈ F := by
  simp [cubeSplitFamily]

lemma cubeSplitFamily_symmDiff
    (n : ℕ) (J : Finset (Fin n))
    (F G : Finset (Boolean.BooleanCube n)) :
    cubeSplitFamily n J (F ∆ G) =
      cubeSplitFamily n J F ∆ cubeSplitFamily n J G := by
  classical
  ext z
  simp [cubeSplitFamily, Finset.mem_symmDiff]

lemma cubeSplitFamilyBack_split
    (n : ℕ) (J : Finset (Fin n))
    (F : Finset ((cubeInsideIndex n J → Bool) × (cubeOutsideIndex n J → Bool))) :
    cubeSplitFamily n J (cubeSplitFamilyBack n J F) = F := by
  classical
  ext z
  simp [cubeSplitFamily, cubeSplitFamilyBack]

lemma cubeSplitFamilyBack_symmDiff
    (n : ℕ) (J : Finset (Fin n))
    (F G : Finset ((cubeInsideIndex n J → Bool) × (cubeOutsideIndex n J → Bool))) :
    cubeSplitFamilyBack n J (F ∆ G) =
      cubeSplitFamilyBack n J F ∆ cubeSplitFamilyBack n J G := by
  classical
  ext x
  simp [cubeSplitFamilyBack, Finset.mem_symmDiff]

lemma split_sumCompl_mem
    (n : ℕ) (J : Finset (Fin n)) (i : Fin n) (hi : i ∈ J) :
    (Equiv.Set.sumCompl (↑J : Set (Fin n))).symm i =
      Sum.inl ⟨i, Finset.mem_coe.mpr hi⟩ := by
  apply (Equiv.Set.sumCompl (↑J : Set (Fin n))).injective
  calc
    (Equiv.Set.sumCompl (↑J : Set (Fin n)))
        ((Equiv.Set.sumCompl (↑J : Set (Fin n))).symm i) = i :=
      (Equiv.Set.sumCompl (↑J : Set (Fin n))).apply_symm_apply i
    _ = (↑(⟨i, Finset.mem_coe.mpr hi⟩ : cubeInsideIndex n J) : Fin n) := rfl
    _ = (Equiv.Set.sumCompl (↑J : Set (Fin n)))
        (Sum.inl ⟨i, Finset.mem_coe.mpr hi⟩) :=
      (Equiv.Set.sumCompl_apply_inl (↑J : Set (Fin n))
        ⟨i, Finset.mem_coe.mpr hi⟩).symm

lemma split_sumCompl_not_mem
    (n : ℕ) (J : Finset (Fin n)) (i : Fin n) (hi : i ∉ J) :
    (Equiv.Set.sumCompl (↑J : Set (Fin n))).symm i =
      Sum.inr ⟨i, (Set.mem_compl_iff (↑J : Set (Fin n)) i).2
        (fun h => hi (Finset.mem_coe.mp h))⟩ := by
  apply (Equiv.Set.sumCompl (↑J : Set (Fin n))).injective
  calc
    (Equiv.Set.sumCompl (↑J : Set (Fin n)))
        ((Equiv.Set.sumCompl (↑J : Set (Fin n))).symm i) = i :=
      (Equiv.Set.sumCompl (↑J : Set (Fin n))).apply_symm_apply i
    _ = (↑(⟨i, (Set.mem_compl_iff (↑J : Set (Fin n)) i).2
        (fun h => hi (Finset.mem_coe.mp h))⟩ : cubeOutsideIndex n J) : Fin n) := rfl
    _ = (Equiv.Set.sumCompl (↑J : Set (Fin n)))
        (Sum.inr ⟨i, (Set.mem_compl_iff (↑J : Set (Fin n)) i).2
          (fun h => hi (Finset.mem_coe.mp h))⟩) :=
      (Equiv.Set.sumCompl_apply_inr (↑J : Set (Fin n))
        ⟨i, (Set.mem_compl_iff (↑J : Set (Fin n)) i).2
          (fun h => hi (Finset.mem_coe.mp h))⟩).symm

lemma cubeSplitEquiv_symm_apply_mem
    (n : ℕ) (J : Finset (Fin n))
    (a : cubeInsideIndex n J → Bool)
    (b : cubeOutsideIndex n J → Bool)
    (i : Fin n) (hi : i ∈ J) :
    (cubeSplitEquiv n J).symm (a, b) i = a ⟨i, Finset.mem_coe.mpr hi⟩ := by
  change Sum.elim a b ((Equiv.Set.sumCompl (↑J : Set (Fin n))).symm i) =
    a ⟨i, Finset.mem_coe.mpr hi⟩
  rw [split_sumCompl_mem n J i hi]
  congr

lemma cubeSplitEquiv_symm_apply_not_mem
    (n : ℕ) (J : Finset (Fin n))
    (a : cubeInsideIndex n J → Bool)
    (b : cubeOutsideIndex n J → Bool)
    (i : Fin n) (hi : i ∉ J) :
    (cubeSplitEquiv n J).symm (a, b) i = b ⟨i,
      (Set.mem_compl_iff (↑J : Set (Fin n)) i).2
        (fun h => hi (Finset.mem_coe.mp h))⟩ := by
  change Sum.elim a b ((Equiv.Set.sumCompl (↑J : Set (Fin n))).symm i) =
    b ⟨i, (Set.mem_compl_iff (↑J : Set (Fin n)) i).2
      (fun h => hi (Finset.mem_coe.mp h))⟩
  rw [split_sumCompl_not_mem n J i hi]
  congr

lemma fullThree_hpoint
    (n : ℕ) (jSet pSet dSet : Finset (Fin n)) (hJP : jSet ⊆ pSet)
    (aJ : cubeInsideIndex n jSet → Bool)
    (y : finsetOutside n jSet → Bool) :
    (cubeSplitEquiv n jSet).symm (aJ, y) ≤
      (productAssignmentEquiv (fullThreeFinEquivOnOutside n jSet pSet dSet hJP)).symm
        ((fullOldAssignment n jSet pSet dSet hJP aJ,
          (outsideThreeAssignmentEquiv n jSet pSet dSet y).1.2),
          (outsideThreeAssignmentEquiv n jSet pSet dSet y).2) := by
  let e := fullThreeFinEquivOnOutside n jSet pSet dSet hJP
  intro i
  have hi_eq : i = e.symm (e i) := (e.symm_apply_apply i).symm
  rw [hi_eq]
  cases hblock : e i with
  | inl b =>
    cases hb : b with
    | inl old =>
      by_cases hiJ : e.symm (Sum.inl (Sum.inl old)) ∈ jSet
      · rw [cubeSplitEquiv_symm_apply_mem n jSet aJ y _ hiJ]
        rw [productAssignmentEquiv_symm_apply_old]
        unfold fullOldAssignment
        change _ ≤ if h : e.symm (Sum.inl (Sum.inl old)) ∈ jSet then
          aJ ⟨e.symm (Sum.inl (Sum.inl old)), h⟩ else true
        (split_ifs; simp)
      · rw [cubeSplitEquiv_symm_apply_not_mem n jSet aJ y _ hiJ]
        rw [productAssignmentEquiv_symm_apply_old]
        unfold fullOldAssignment
        change _ ≤ if h : e.symm (Sum.inl (Sum.inl old)) ∈ jSet then
          aJ ⟨e.symm (Sum.inl (Sum.inl old)), h⟩ else true
        (split_ifs; simp)
    | inr middle =>
      have hmemP : e.symm (Sum.inl (Sum.inr middle)) ∉ pSet :=
        fullThreeFinEquivOnOutside_middle_not_mem n jSet pSet dSet hJP middle
      have hmemJ : e.symm (Sum.inl (Sum.inr middle)) ∉ jSet := by
        intro hiJ
        exact hmemP (hJP hiJ)
      rw [cubeSplitEquiv_symm_apply_not_mem n jSet aJ y _ hmemJ]
      change _ ≤ (productAssignmentEquiv e).symm
        ((fullOldAssignment n jSet pSet dSet hJP aJ,
            (outsideThreeAssignmentEquiv n jSet pSet dSet y).1.2),
          (outsideThreeAssignmentEquiv n jSet pSet dSet y).2)
        (middleCoordinate e middle)
      rw [productAssignmentEquiv_symm_apply_middle]
      rw [outsideThreeAssignmentEquiv_middle_eval n jSet pSet dSet hJP y middle]
  | inr tail =>
    have hmemP : e.symm (Sum.inr tail) ∉ pSet :=
      fullThreeFinEquivOnOutside_tail_not_mem n jSet pSet dSet hJP tail
    have hmemJ : e.symm (Sum.inr tail) ∉ jSet := by
      intro hiJ
      exact hmemP (hJP hiJ)
    rw [cubeSplitEquiv_symm_apply_not_mem n jSet aJ y _ hmemJ]
    change _ ≤ (productAssignmentEquiv e).symm
      ((fullOldAssignment n jSet pSet dSet hJP aJ,
          (outsideThreeAssignmentEquiv n jSet pSet dSet y).1.2),
        (outsideThreeAssignmentEquiv n jSet pSet dSet y).2)
      (e.symm (Sum.inr tail))
    rw [productAssignmentEquiv_symm_apply_tail]
    rw [outsideThreeAssignmentEquiv_tail_eval n jSet pSet dSet hJP y tail]

/-- The `q`-biased weight of one bit: `q` for `true`, `1 - q` for `false`. -/
def cubeBitWeight (q : ℝ) (b : Bool) : ℝ :=
  if b then q else 1 - q

/-- The `q`-biased weight of an assignment to the coordinates in `J`. -/
def cubeInsideWeight (n : ℕ) (J : Finset (Fin n)) (q : ℝ)
    (a : cubeInsideIndex n J → Bool) : ℝ :=
  ∏ i, cubeBitWeight q (a i)

/-- The `q`-biased weight of an assignment to the coordinates outside `J`. -/
def cubeOutsideWeight (n : ℕ) (J : Finset (Fin n)) (q : ℝ)
    (b : cubeOutsideIndex n J → Bool) : ℝ :=
  ∏ i, cubeBitWeight q (b i)

lemma outsideThreeWeight
    (n : ℕ) (jSet pSet dSet : Finset (Fin n)) (q : ℝ)
    (y : finsetOutside n jSet → Bool) :
    cubeOutsideWeight n jSet q y =
      Boolean.MultilinearPoly.cubeWeight
          (Fintype.card (outsideOld n jSet pSet)) q
          (outsideThreeAssignmentEquiv n jSet pSet dSet y).1.1 *
        Boolean.MultilinearPoly.cubeWeight
          (Fintype.card (outsideMiddle n jSet pSet dSet)) q
          (outsideThreeAssignmentEquiv n jSet pSet dSet y).1.2 *
        Boolean.MultilinearPoly.cubeWeight
          (Fintype.card (outsideTail n jSet pSet dSet)) q
          (outsideThreeAssignmentEquiv n jSet pSet dSet y).2 := by
  unfold cubeOutsideWeight cubeBitWeight
  change (∏ i, if y i then q else 1 - q) =
    (∏ i, if (outsideThreeAssignmentEquiv n jSet pSet dSet y).1.1 i then
      q else 1 - q) *
      (∏ i, if (outsideThreeAssignmentEquiv n jSet pSet dSet y).1.2 i then
        q else 1 - q) *
      (∏ i, if (outsideThreeAssignmentEquiv n jSet pSet dSet y).2 i then
        q else 1 - q)
  let e := outsideThreeFinEquiv n jSet pSet dSet
  rw [Fintype.prod_equiv e
    (fun x => if y x then q else 1 - q)
    (fun v => if y (e.symm v) then q else 1 - q)
    (by intro x; simp [e])]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp [outsideThreeAssignmentEquiv, e, nestedSplitPiEquiv]

lemma cubeWeight_split
    (n : ℕ) (J : Finset (Fin n)) (q : ℝ)
    (a : cubeInsideIndex n J → Bool)
    (b : cubeOutsideIndex n J → Bool) :
    Boolean.MultilinearPoly.cubeWeight n q ((cubeSplitEquiv n J).symm (a, b)) =
      cubeInsideWeight n J q a * cubeOutsideWeight n J q b := by
  unfold Boolean.MultilinearPoly.cubeWeight cubeInsideWeight cubeOutsideWeight
    cubeBitWeight
  rw [Fintype.prod_equiv
    (Equiv.Set.sumCompl (↑J : Set (Fin n))).symm
      (fun i : Fin n =>
        if ((cubeSplitEquiv n J).symm (a, b)) i then q else 1 - q)
      (fun s : cubeInsideIndex n J ⊕ cubeOutsideIndex n J =>
        if ((cubeSplitEquiv n J).symm (a, b)
            ((Equiv.Set.sumCompl (↑J : Set (Fin n))) s)) then q else 1 - q) (by
        intro i
        simp)]
  rw [Fintype.prod_sum_type]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro i _
    have hmem : (i : Fin n) ∈ J := Finset.mem_coe.mp i.property
    rw [Equiv.Set.sumCompl_apply_inl]
    rw [cubeSplitEquiv_symm_apply_mem n J (a := a) (b := b) i hmem]
  · apply Finset.prod_congr rfl
    intro i _
    have hmem : (i : Fin n) ∉ J :=
      fun h => (Set.mem_compl_iff (↑J : Set (Fin n)) (i : Fin n)).1
        i.property (Finset.mem_coe.mpr h)
    rw [Equiv.Set.sumCompl_apply_inr]
    rw [cubeSplitEquiv_symm_apply_not_mem n J (a := a) (b := b) i hmem]

lemma cubeInsideWeight_nonneg
    (n : ℕ) (J : Finset (Fin n)) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a : cubeInsideIndex n J → Bool) :
    0 ≤ cubeInsideWeight n J q a := by
  unfold cubeInsideWeight cubeBitWeight
  apply Finset.prod_nonneg
  intro i _
  by_cases hi : a i
  · simp [hi, hq0]
  · simp [hi, sub_nonneg.mpr hq1]

lemma cubeOutsideWeight_nonneg
    (n : ℕ) (J : Finset (Fin n)) (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b : cubeOutsideIndex n J → Bool) :
    0 ≤ cubeOutsideWeight n J q b := by
  unfold cubeOutsideWeight cubeBitWeight
  apply Finset.prod_nonneg
  intro i _
  by_cases hi : b i
  · simp [hi, hq0]
  · simp [hi, sub_nonneg.mpr hq1]

lemma cubeOutsideWeight_sum
    (n : ℕ) (J : Finset (Fin n)) (q : ℝ) :
    ∑ b : cubeOutsideIndex n J → Bool, cubeOutsideWeight n J q b = 1 := by
  unfold cubeOutsideWeight cubeBitWeight
  rw [← Fintype.piFinset_univ]
  let g : cubeOutsideIndex n J → Bool → ℝ :=
    fun _ b => if b then q else 1 - q
  have hg :
      (fun b : cubeOutsideIndex n J → Bool =>
        ∏ i, if b i then q else 1 - q) =
      fun b => ∏ i, g i (b i) := by
    rfl
  simp_rw [hg]
  rw [Finset.sum_prod_piFinset]
  simp [g]

open Classical in
/-- The assignments on the coordinates where `y` is `false` correspond to the assignments
`z ≥ y`, by setting the coordinates where `y` is `true` to `true`. -/
def boolUpwardConeEquiv {m : ℕ} (y : Fin m → Bool) :
    (cubeOutsideIndex m (Finset.univ.filter (fun i => y i = true)) → Bool) ≃
      {z : Fin m → Bool // y ≤ z} where
  toFun b :=
    ⟨(cubeSplitEquiv m (Finset.univ.filter (fun i => y i = true))).symm
        ((fun _ => true), b), by
      intro i
      by_cases hi : i ∈ Finset.univ.filter (fun i => y i = true)
      · have hy : y i = true := (Finset.mem_filter.mp hi).2
        rw [cubeSplitEquiv_symm_apply_mem m
          (Finset.univ.filter (fun i => y i = true)) _ _ i hi]
        simp [hy]
      · have hy : y i = false := by
          cases hyi : y i with
          | false => rfl
          | true =>
              exact False.elim
                (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hyi⟩))
        simp [hy]
    ⟩
  invFun z :=
    (cubeSplitEquiv m (Finset.univ.filter (fun i => y i = true)) z.1).2
  left_inv b := by
    simp
  right_inv z := by
    apply Subtype.ext
    apply (cubeSplitEquiv m
      (Finset.univ.filter (fun i => y i = true))).injective
    rw [(cubeSplitEquiv m
      (Finset.univ.filter (fun i => y i = true))).apply_symm_apply]
    have hz :
        (cubeSplitEquiv m (Finset.univ.filter (fun i => y i = true)) z.1).1 =
          (fun _ => true) := by
      funext i
      have hi : (i : Fin m) ∈
          Finset.univ.filter (fun i => y i = true) := i.property
      have hy : y (i : Fin m) = true := (Finset.mem_filter.mp hi).2
      have hztrue : z.1 (i : Fin m) = true := by
        have hle := z.2 (i : Fin m)
        cases hzi : z.1 (i : Fin m) with
        | false =>
            exact False.elim ((by decide : ¬ (true : Bool) ≤ false) (by
              simpa [hzi, hy] using hle))
        | true => rfl
      have hsymm :
          z.1 =
            (cubeSplitEquiv m
              (Finset.univ.filter (fun i => y i = true))).symm
              (cubeSplitEquiv m
                (Finset.univ.filter (fun i => y i = true)) z.1) :=
        ((cubeSplitEquiv m
          (Finset.univ.filter (fun i => y i = true))).symm_apply_apply z.1).symm
      have hval := cubeSplitEquiv_symm_apply_mem m
        (Finset.univ.filter (fun i => y i = true))
        (cubeSplitEquiv m (Finset.univ.filter (fun i => y i = true)) z.1).1
        (cubeSplitEquiv m (Finset.univ.filter (fun i => y i = true)) z.1).2
        (i : Fin m) hi
      rw [hsymm] at hztrue
      rw [hval] at hztrue
      exact hztrue
    apply Prod.ext
    · exact hz.symm
    · rfl

open Classical in
lemma boolUpwardConeMass {m : ℕ} (q : ℝ) (y : Fin m → Bool) :
    (∑ z : Fin m → Bool, if y ≤ z then
        Boolean.MultilinearPoly.cubeWeight m q z else 0) =
      cubeInsideWeight m (Finset.univ.filter (fun i => y i = true)) q
        (fun _ => true) := by
  let E := boolUpwardConeEquiv y
  calc
    (∑ z : Fin m → Bool, if y ≤ z then
        Boolean.MultilinearPoly.cubeWeight m q z else 0) =
        ∑ z ∈ (Finset.univ.filter (fun z : Fin m → Bool => y ≤ z)),
          Boolean.MultilinearPoly.cubeWeight m q z := by
      rw [Finset.sum_filter]
    _ = ∑ z : {z : Fin m → Bool // y ≤ z},
          Boolean.MultilinearPoly.cubeWeight m q z.1 := by
      exact Finset.sum_subtype
        (Finset.univ.filter (fun z : Fin m → Bool => y ≤ z))
        (by intro z; simp)
        (fun z => Boolean.MultilinearPoly.cubeWeight m q z)
    _ = ∑ b : cubeOutsideIndex m
          (Finset.univ.filter (fun i => y i = true)) → Bool,
          Boolean.MultilinearPoly.cubeWeight m q (E b).1 := by
      exact (Fintype.sum_equiv E
        (fun b => Boolean.MultilinearPoly.cubeWeight m q (E b).1)
        (fun z : {z : Fin m → Bool // y ≤ z} =>
          Boolean.MultilinearPoly.cubeWeight m q z.1)
        (by intro b; rfl)).symm
    _ = ∑ b : cubeOutsideIndex m
          (Finset.univ.filter (fun i => y i = true)) → Bool,
          cubeInsideWeight m (Finset.univ.filter (fun i => y i = true)) q
              (fun _ => true) *
            cubeOutsideWeight m (Finset.univ.filter (fun i => y i = true)) q b := by
      apply Finset.sum_congr rfl
      intro b _
      exact cubeWeight_split m
        (Finset.univ.filter (fun i => y i = true)) q (fun _ => true) b
    _ = cubeInsideWeight m (Finset.univ.filter (fun i => y i = true)) q
          (fun _ => true) := by
      rw [← Finset.mul_sum]
      rw [cubeOutsideWeight_sum]
      ring

open Classical in
lemma boolUpwardConeMass_le {m : ℕ} (q : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (y : Fin m → Bool)
    (hy : ∃ i, y i = true) :
    (∑ z : Fin m → Bool, if y ≤ z then
        Boolean.MultilinearPoly.cubeWeight m q z else 0) ≤
      Boolean.MultilinearPoly.cubeWeight m q y / (1 - q) ^ (m - 1) := by
  let S : Finset (Fin m) := Finset.univ.filter (fun i => y i = true)
  have hS_nonempty : S.Nonempty := by
    obtain ⟨i, hi⟩ := hy
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hS_card_pos : 0 < S.card := Finset.card_pos.mpr hS_nonempty
  have hS_card_le : S.card ≤ m := by
    simpa [S] using (Finset.card_filter_le
      (Finset.univ : Finset (Fin m)) (fun i => y i = true))
  have hdegree : m - S.card ≤ m - 1 := by omega
  have hcone :
      (∑ z : Fin m → Bool, if y ≤ z then
          Boolean.MultilinearPoly.cubeWeight m q z else 0) =
        cubeInsideWeight m S q (fun _ => true) := by
    simpa [S] using boolUpwardConeMass q y
  have hinside_y :
      (cubeSplitEquiv m S y).1 = (fun _ => true) := by
    funext i
    have hi : (i : Fin m) ∈ S := i.property
    have hy' : y (i : Fin m) = true := (Finset.mem_filter.mp hi).2
    change y (i : Fin m) = true
    exact hy'
  have houtside_y :
      (cubeSplitEquiv m S y).2 = (fun _ => false) := by
    funext i
    have hi : (i : Fin m) ∉ (↑S : Set (Fin m)) := i.property
    have hy' : y (i : Fin m) = false := by
      cases h : y (i : Fin m) with
      | false => rfl
      | true =>
          exact False.elim (hi (Finset.mem_coe.mpr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
    change y (i : Fin m) = false
    exact hy'
  have hy_weight :
      Boolean.MultilinearPoly.cubeWeight m q y =
        cubeInsideWeight m S q (fun _ => true) *
          cubeOutsideWeight m S q (fun _ => false) := by
    calc
      Boolean.MultilinearPoly.cubeWeight m q y =
          Boolean.MultilinearPoly.cubeWeight m q
            ((cubeSplitEquiv m S).symm (cubeSplitEquiv m S y)) := by
              rw [(cubeSplitEquiv m S).symm_apply_apply]
      _ = cubeInsideWeight m S q (cubeSplitEquiv m S y).1 *
          cubeOutsideWeight m S q (cubeSplitEquiv m S y).2 :=
        cubeWeight_split m S q (cubeSplitEquiv m S y).1
          (cubeSplitEquiv m S y).2
      _ = cubeInsideWeight m S q (fun _ => true) *
          cubeOutsideWeight m S q (fun _ => false) := by
        rw [hinside_y, houtside_y]
  have houtside_weight :
      cubeOutsideWeight m S q (fun _ => false) =
        (1 - q) ^ (m - S.card) := by
    unfold cubeOutsideWeight cubeBitWeight
    rw [Finset.prod_const]
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.card_univ]
    have hcard :
        Fintype.card (cubeOutsideIndex m S) = m - S.card := by
      have hcard' := Fintype.card_subtype_compl
        (α := Fin m) (p := fun i => i ∈ (↑S : Set (Fin m)))
      simp [cubeOutsideIndex, Fintype.card_coe] at hcard' ⊢
    rw [hcard]
  have hbase_nonneg :
      0 ≤ cubeInsideWeight m S q (fun _ => true) := by
    exact cubeInsideWeight_nonneg m S q (le_of_lt hq0) (le_of_lt hq1) _
  have hden_pos : 0 < (1 - q) ^ (m - 1) :=
    pow_pos (sub_pos.mpr hq1) _
  have ha0 : 0 ≤ 1 - q := by linarith
  have ha1 : 1 - q ≤ 1 := by linarith
  have hpow :
      (1 - q) ^ (m - 1) ≤ (1 - q) ^ (m - S.card) :=
    pow_le_pow_of_le_one ha0 ha1 hdegree
  rw [hcone, hy_weight, houtside_weight]
  apply (le_div_iff₀ hden_pos).2
  exact mul_le_mul_of_nonneg_left hpow hbase_nonneg

open Classical in
lemma weightedBoolMass_sub_false_le_boundary_cone_div
    {m : ℕ} (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (F : Finset (Fin m → Bool))
    (hmono : ∀ ⦃z₁ z₂ : Fin m → Bool⦄, z₁ ∈ F → z₁ ≤ z₂ → z₂ ∈ F) :
    |(∑ z : Fin m → Bool,
        Boolean.MultilinearPoly.cubeWeight m q z * productIndicator F z) -
        productIndicator F (fun _ : Fin m => false)| ≤
      boolBoundaryMass (fun z => Boolean.MultilinearPoly.cubeWeight m q z) F /
        (1 - q) ^ (m - 1) := by
  let zero : Fin m → Bool := fun _ => false
  have hweight_nonneg : ∀ z : Fin m → Bool,
      0 ≤ Boolean.MultilinearPoly.cubeWeight m q z :=
    fun z => Boolean.MultilinearPoly.cubeWeight_nonneg m (le_of_lt hq0)
      (le_of_lt hq1) z
  have hden_pos : 0 < (1 - q) ^ (m - 1) :=
    pow_pos (sub_pos.mpr hq1) _
  by_cases hzero : zero ∈ F
  · have hall : ∀ z : Fin m → Bool, z ∈ F := by
      intro z
      apply hmono hzero
      intro i
      cases z i <;> simp [zero]
    have hmass :
        ∑ z : Fin m → Bool,
            Boolean.MultilinearPoly.cubeWeight m q z * productIndicator F z =
          ∑ z : Fin m → Bool, Boolean.MultilinearPoly.cubeWeight m q z := by
      apply Finset.sum_congr rfl
      intro z _
      simp [productIndicator, hall z]
    have hzero_indicator : productIndicator F zero = 1 := by
      simp [productIndicator, hzero]
    have hboundary_nonneg :
        0 ≤ boolBoundaryMass
          (fun z => Boolean.MultilinearPoly.cubeWeight m q z) F := by
      unfold boolBoundaryMass
      apply Finset.sum_nonneg
      intro z _
      split_ifs
      · exact hweight_nonneg z
      · exact le_rfl
    rw [hmass, Boolean.MultilinearPoly.sum_cubeWeight_eq_one,
      hzero_indicator, sub_self, abs_zero]
    exact div_nonneg hboundary_nonneg (le_of_lt hden_pos)
  · have hmass_nonneg :
        0 ≤ ∑ z : Fin m → Bool,
            Boolean.MultilinearPoly.cubeWeight m q z * productIndicator F z := by
      apply Finset.sum_nonneg
      intro z _
      by_cases hzF : z ∈ F
      · simp [productIndicator, hzF, hweight_nonneg z]
      · simp [productIndicator, hzF]
    have hpoint :
        ∀ z : Fin m → Bool,
          (if z ∈ F then Boolean.MultilinearPoly.cubeWeight m q z else 0) ≤
            ∑ y : Fin m → Bool,
              if y ∈ F ∧ (∃ i : Fin m, y i = true ∧
                  Boolean.flipCoord i y ∉ F) ∧ y ≤ z then
                Boolean.MultilinearPoly.cubeWeight m q z else 0 := by
      intro z
      by_cases hzF : z ∈ F
      · obtain ⟨y, hyF, hyz, i, hi, hflip⟩ :=
          exists_boolBoundary_below F hzero z hzF
        have hcond :
            y ∈ F ∧ (∃ i : Fin m, y i = true ∧
              Boolean.flipCoord i y ∉ F) ∧ y ≤ z :=
          ⟨hyF, ⟨i, hi, hflip⟩, hyz⟩
        have hsingle :
            Boolean.MultilinearPoly.cubeWeight m q z ≤
              ∑ y' : Fin m → Bool,
                if y' ∈ F ∧ (∃ i : Fin m, y' i = true ∧
                    Boolean.flipCoord i y' ∉ F) ∧ y' ≤ z then
                  Boolean.MultilinearPoly.cubeWeight m q z else 0 := by
          calc
            Boolean.MultilinearPoly.cubeWeight m q z =
                (if y ∈ F ∧ (∃ i : Fin m, y i = true ∧
                    Boolean.flipCoord i y ∉ F) ∧ y ≤ z then
                  Boolean.MultilinearPoly.cubeWeight m q z else 0) := by
                    rw [ite_eq_left hcond]
            _ ≤ ∑ y' : Fin m → Bool,
                if y' ∈ F ∧ (∃ i : Fin m, y' i = true ∧
                    Boolean.flipCoord i y' ∉ F) ∧ y' ≤ z then
                  Boolean.MultilinearPoly.cubeWeight m q z else 0 := by
              refine Finset.single_le_sum
                (s := (Finset.univ : Finset (Fin m → Bool)))
                (f := fun y' : Fin m → Bool =>
                  if y' ∈ F ∧ (∃ i : Fin m, y' i = true ∧
                    Boolean.flipCoord i y' ∉ F) ∧ y' ≤ z then
                    Boolean.MultilinearPoly.cubeWeight m q z else 0) ?_
                (Finset.mem_univ y)
              intro y' _
              split_ifs
              · exact hweight_nonneg z
              · exact le_rfl
        simpa [productIndicator, hzF] using hsingle
      · have hnonneg :
            0 ≤ ∑ y : Fin m → Bool,
              if y ∈ F ∧ (∃ i : Fin m, y i = true ∧
                  Boolean.flipCoord i y ∉ F) ∧ y ≤ z then
                Boolean.MultilinearPoly.cubeWeight m q z else 0 := by
          apply Finset.sum_nonneg
          intro y _
          split_ifs
          · exact hweight_nonneg z
          · exact le_rfl
        simp [hzF, hnonneg]
    have hmass_bound :
        (∑ z : Fin m → Bool,
            Boolean.MultilinearPoly.cubeWeight m q z * productIndicator F z) ≤
          ∑ z : Fin m → Bool, ∑ y : Fin m → Bool,
            if y ∈ F ∧ (∃ i : Fin m, y i = true ∧
                Boolean.flipCoord i y ∉ F) ∧ y ≤ z then
              Boolean.MultilinearPoly.cubeWeight m q z else 0 := by
      apply Finset.sum_le_sum
      intro z _
      simpa [productIndicator] using hpoint z
    have hswap :
        (∑ z : Fin m → Bool, ∑ y : Fin m → Bool,
            if y ∈ F ∧ (∃ i : Fin m, y i = true ∧
                Boolean.flipCoord i y ∉ F) ∧ y ≤ z then
              Boolean.MultilinearPoly.cubeWeight m q z else 0) =
          ∑ y : Fin m → Bool, if y ∈ F ∧ (∃ i : Fin m, y i = true ∧
              Boolean.flipCoord i y ∉ F) then
            ∑ z : Fin m → Bool, if y ≤ z then
              Boolean.MultilinearPoly.cubeWeight m q z else 0 else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : y ∈ F ∧ ∃ i : Fin m, y i = true ∧
          Boolean.flipCoord i y ∉ F
      · have hcond : ∀ z : Fin m → Bool,
            (y ∈ F ∧ (∃ i : Fin m, y i = true ∧
              Boolean.flipCoord i y ∉ F) ∧ y ≤ z) ↔ y ≤ z := by
          intro z
          constructor
          · exact fun h => h.2.2
          · exact fun h => ⟨hy.1, hy.2, h⟩
        rw [ite_eq_left hy]
        apply Finset.sum_congr rfl
        intro z _
        have hleft :
            (if y ∈ F ∧ (∃ i : Fin m, y i = true ∧
                Boolean.flipCoord i y ∉ F) ∧ y ≤ z then
              Boolean.MultilinearPoly.cubeWeight m q z else 0) =
            (if y ≤ z then Boolean.MultilinearPoly.cubeWeight m q z else 0) := by
          rw [if_congr (hcond z) rfl rfl]
        exact hleft
      · have hcond : ∀ z : Fin m → Bool,
            ¬ (y ∈ F ∧ (∃ i : Fin m, y i = true ∧
              Boolean.flipCoord i y ∉ F) ∧ y ≤ z) := by
          intro z hz
          exact hy ⟨hz.1, hz.2.1⟩
        simp [hcond, hy]
    have hcone_sum :
        (∑ y : Fin m → Bool, if y ∈ F ∧ (∃ i : Fin m, y i = true ∧
              Boolean.flipCoord i y ∉ F) then
            ∑ z : Fin m → Bool, if y ≤ z then
              Boolean.MultilinearPoly.cubeWeight m q z else 0 else 0) ≤
          ∑ y : Fin m → Bool, if y ∈ F ∧ (∃ i : Fin m, y i = true ∧
              Boolean.flipCoord i y ∉ F) then
            Boolean.MultilinearPoly.cubeWeight m q y / (1 - q) ^ (m - 1) else 0 := by
      apply Finset.sum_le_sum
      intro y _
      by_cases hy : y ∈ F ∧ ∃ i : Fin m, y i = true ∧
          Boolean.flipCoord i y ∉ F
      · have hyi : ∃ i : Fin m, y i = true := by
          exact ⟨hy.2.choose, hy.2.choose_spec.1⟩
        obtain ⟨i, hi⟩ := hyi
        simp only [hy]
        exact boolUpwardConeMass_le q hq0 hq1 y ⟨i, hi⟩
      · simp [hy]
    have hboundary_div :
        (∑ y : Fin m → Bool, if y ∈ F ∧ (∃ i : Fin m, y i = true ∧
              Boolean.flipCoord i y ∉ F) then
            Boolean.MultilinearPoly.cubeWeight m q y / (1 - q) ^ (m - 1) else 0) =
          boolBoundaryMass (fun z => Boolean.MultilinearPoly.cubeWeight m q z) F /
            (1 - q) ^ (m - 1) := by
      unfold boolBoundaryMass
      calc
        (∑ y : Fin m → Bool, if y ∈ F ∧ (∃ i : Fin m, y i = true ∧
              Boolean.flipCoord i y ∉ F) then
            Boolean.MultilinearPoly.cubeWeight m q y / (1 - q) ^ (m - 1) else 0) =
          ∑ y : Fin m → Bool,
            (if y ∈ F ∧ (∃ i : Fin m, y i = true ∧
              Boolean.flipCoord i y ∉ F) then
              Boolean.MultilinearPoly.cubeWeight m q y else 0) /
              (1 - q) ^ (m - 1) := by
                apply Finset.sum_congr rfl
                intro y _
                by_cases hy : y ∈ F ∧ ∃ i : Fin m, y i = true ∧
                    Boolean.flipCoord i y ∉ F <;> simp [hy]
        _ = ((∑ y : Fin m → Bool,
            (if y ∈ F ∧ (∃ i : Fin m, y i = true ∧
              Boolean.flipCoord i y ∉ F) then
              Boolean.MultilinearPoly.cubeWeight m q y else 0)) /
              (1 - q) ^ (m - 1)) := by
                exact (Finset.sum_div (s := (Finset.univ : Finset (Fin m → Bool)))
                  (fun y => if y ∈ F ∧ (∃ i : Fin m, y i = true ∧
                    Boolean.flipCoord i y ∉ F) then
                    Boolean.MultilinearPoly.cubeWeight m q y else 0)
                  ((1 - q) ^ (m - 1))).symm
    have hzero_indicator : productIndicator F zero = 0 := by
      simp [productIndicator, hzero]
    rw [hzero_indicator, sub_zero, abs_of_nonneg hmass_nonneg]
    calc
      (∑ z : Fin m → Bool,
          Boolean.MultilinearPoly.cubeWeight m q z * productIndicator F z) ≤
        ∑ z : Fin m → Bool, ∑ y : Fin m → Bool,
          if y ∈ F ∧ (∃ i : Fin m, y i = true ∧
              Boolean.flipCoord i y ∉ F) ∧ y ≤ z then
            Boolean.MultilinearPoly.cubeWeight m q z else 0 := hmass_bound
      _ = ∑ y : Fin m → Bool, if y ∈ F ∧ (∃ i : Fin m, y i = true ∧
            Boolean.flipCoord i y ∉ F) then
          ∑ z : Fin m → Bool, if y ≤ z then
            Boolean.MultilinearPoly.cubeWeight m q z else 0 else 0 := hswap
      _ ≤ ∑ y : Fin m → Bool, if y ∈ F ∧ (∃ i : Fin m, y i = true ∧
            Boolean.flipCoord i y ∉ F) then
          Boolean.MultilinearPoly.cubeWeight m q y / (1 - q) ^ (m - 1) else 0 :=
        hcone_sum
      _ = boolBoundaryMass (fun z => Boolean.MultilinearPoly.cubeWeight m q z) F /
          (1 - q) ^ (m - 1) := hboundary_div

open Classical in
lemma extensionMass_block_sub_false_abs_le_boundary_cone_div
    {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s)
    (q : ℝ) (F : Finset (Fin n → Bool))
    (a : Fin r → Bool) (hq0 : 0 < q) (hq1 : q < 1)
    (hmono : RussoMargulis.monotoneFamily F) :
    |(∑ z : Fin m → Bool,
        Boolean.MultilinearPoly.cubeWeight m q z *
          extensionMass (fun c : Fin s → Bool =>
            Boolean.MultilinearPoly.cubeWeight s q c)
            (productFamilyOfGlobal e F) (a, z)) -
        extensionMass (fun c : Fin s → Bool =>
          Boolean.MultilinearPoly.cubeWeight s q c)
          (productFamilyOfGlobal e F)
          (a, fun _ : Fin m => false)| ≤
      productBlockBoundaryMass
        (fun a => Boolean.MultilinearPoly.cubeWeight r q a)
        (Boolean.MultilinearPoly.cubeWeight m q)
        (fun c : Fin s → Bool => Boolean.MultilinearPoly.cubeWeight s q c)
        (productFamilyOfGlobal e F) a /
        (Boolean.MultilinearPoly.cubeWeight r q a * (1 - q) ^ (m - 1)) := by
  have hq0' : 0 ≤ q := le_of_lt hq0
  have hq1' : q ≤ 1 := le_of_lt hq1
  have hInside : 0 < Boolean.MultilinearPoly.cubeWeight r q a := by
    unfold Boolean.MultilinearPoly.cubeWeight
    apply Finset.prod_pos
    intro i _
    cases a i <;> simp [hq0, sub_pos.mpr hq1]
  have hOutside : ∀ c : Fin s → Bool,
      0 ≤ Boolean.MultilinearPoly.cubeWeight s q c := by
    intro c
    exact Boolean.MultilinearPoly.cubeWeight_nonneg s hq0' hq1' c
  have hscalar : ∀ c : Fin s → Bool,
      |(∑ z : Fin m → Bool,
          Boolean.MultilinearPoly.cubeWeight m q z * productIndicator
            (Finset.univ.filter
              (fun z : Fin m → Bool => ((a, z), c) ∈
                productFamilyOfGlobal e F)) z) -
        productIndicator
          (Finset.univ.filter
            (fun z : Fin m → Bool => ((a, z), c) ∈
              productFamilyOfGlobal e F))
          (fun _ : Fin m => false)| ≤
      boolBoundaryMass (fun z => Boolean.MultilinearPoly.cubeWeight m q z)
        (Finset.univ.filter
          (fun z : Fin m → Bool => ((a, z), c) ∈
            productFamilyOfGlobal e F)) /
        (1 - q) ^ (m - 1) := by
    intro c
    apply weightedBoolMass_sub_false_le_boundary_cone_div q hq0 hq1
    intro z₁ z₂ hz₁ hle
    have hz₁F : ((a, z₁), c) ∈ productFamilyOfGlobal e F := by
      simpa using hz₁
    have hz₂F := productFamilyOfGlobal_monotone e F hmono a z₁ z₂ c hz₁F hle
    simpa using hz₂F
  have hdiff :
      (∑ z : Fin m → Bool,
          Boolean.MultilinearPoly.cubeWeight m q z *
            extensionMass (fun c : Fin s → Bool =>
              Boolean.MultilinearPoly.cubeWeight s q c)
              (productFamilyOfGlobal e F) (a, z)) -
          extensionMass (fun c : Fin s → Bool =>
            Boolean.MultilinearPoly.cubeWeight s q c)
            (productFamilyOfGlobal e F)
            (a, fun _ : Fin m => false) =
        ∑ c : Fin s → Bool, Boolean.MultilinearPoly.cubeWeight s q c *
          ((∑ z : Fin m → Bool,
              Boolean.MultilinearPoly.cubeWeight m q z * productIndicator
                (Finset.univ.filter
                  (fun z : Fin m → Bool => ((a, z), c) ∈
                    productFamilyOfGlobal e F)) z) -
            productIndicator
              (Finset.univ.filter
                (fun z : Fin m → Bool => ((a, z), c) ∈
                  productFamilyOfGlobal e F))
              (fun _ : Fin m => false)) := by
    have hindicator (z : Fin m → Bool) (c : Fin s → Bool) :
        productIndicator (productFamilyOfGlobal e F) ((a, z), c) =
          productIndicator
            (Finset.univ.filter
              (fun z : Fin m → Bool => ((a, z), c) ∈
                productFamilyOfGlobal e F)) z := by
      by_cases hmem : ((a, z), c) ∈ productFamilyOfGlobal e F <;>
        simp [productIndicator, hmem]
    unfold extensionMass
    simp_rw [Finset.mul_sum]
    calc
      (∑ z : Fin m → Bool, ∑ c : Fin s → Bool,
          Boolean.MultilinearPoly.cubeWeight m q z *
            (productIndicator (productFamilyOfGlobal e F) ((a, z), c) *
              Boolean.MultilinearPoly.cubeWeight s q c)) -
          ∑ c : Fin s → Bool,
            productIndicator (productFamilyOfGlobal e F)
              ((a, fun _ : Fin m => false), c) *
              Boolean.MultilinearPoly.cubeWeight s q c =
        (∑ c : Fin s → Bool, ∑ z : Fin m → Bool,
          Boolean.MultilinearPoly.cubeWeight s q c *
            (Boolean.MultilinearPoly.cubeWeight m q z *
              productIndicator (productFamilyOfGlobal e F) ((a, z), c))) -
          ∑ c : Fin s → Bool,
            Boolean.MultilinearPoly.cubeWeight s q c *
              productIndicator (productFamilyOfGlobal e F)
                ((a, fun _ : Fin m => false), c) := by
        congr 1
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro c _
          apply Finset.sum_congr rfl
          intro z _
          ring
        · apply Finset.sum_congr rfl
          intro c _
          ring
      _ = ∑ c : Fin s → Bool, Boolean.MultilinearPoly.cubeWeight s q c *
          ((∑ z : Fin m → Bool,
            Boolean.MultilinearPoly.cubeWeight m q z *
              productIndicator (productFamilyOfGlobal e F) ((a, z), c)) -
            productIndicator (productFamilyOfGlobal e F)
              ((a, fun _ : Fin m => false), c)) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro c _
        calc
          (∑ z : Fin m → Bool,
              Boolean.MultilinearPoly.cubeWeight s q c *
                (Boolean.MultilinearPoly.cubeWeight m q z *
                  productIndicator (productFamilyOfGlobal e F) ((a, z), c))) -
              Boolean.MultilinearPoly.cubeWeight s q c *
                productIndicator (productFamilyOfGlobal e F)
                  ((a, fun _ : Fin m => false), c) =
            Boolean.MultilinearPoly.cubeWeight s q c *
              (∑ z : Fin m → Bool,
                Boolean.MultilinearPoly.cubeWeight m q z *
                  productIndicator (productFamilyOfGlobal e F) ((a, z), c)) -
              Boolean.MultilinearPoly.cubeWeight s q c *
                productIndicator (productFamilyOfGlobal e F)
                  ((a, fun _ : Fin m => false), c) := by
                rw [← Finset.mul_sum]
          _ = Boolean.MultilinearPoly.cubeWeight s q c *
              ((∑ z : Fin m → Bool,
                Boolean.MultilinearPoly.cubeWeight m q z *
                  productIndicator (productFamilyOfGlobal e F) ((a, z), c)) -
                productIndicator (productFamilyOfGlobal e F)
                  ((a, fun _ : Fin m => false), c)) := by
                ring
      _ = _ := by
        simp_rw [hindicator]
  have hden_pos : 0 < (1 - q) ^ (m - 1) :=
    pow_pos (sub_pos.mpr hq1) _
  rw [hdiff]
  calc
    |∑ c : Fin s → Bool, Boolean.MultilinearPoly.cubeWeight s q c *
        ((∑ z : Fin m → Bool,
            Boolean.MultilinearPoly.cubeWeight m q z * productIndicator
              (Finset.univ.filter
                (fun z : Fin m → Bool => ((a, z), c) ∈
                  productFamilyOfGlobal e F)) z) -
          productIndicator
            (Finset.univ.filter
              (fun z : Fin m → Bool => ((a, z), c) ∈
                productFamilyOfGlobal e F))
            (fun _ : Fin m => false))| ≤
      ∑ c : Fin s → Bool,
        |Boolean.MultilinearPoly.cubeWeight s q c *
          ((∑ z : Fin m → Bool,
              Boolean.MultilinearPoly.cubeWeight m q z * productIndicator
                (Finset.univ.filter
                  (fun z : Fin m → Bool => ((a, z), c) ∈
                    productFamilyOfGlobal e F)) z) -
            productIndicator
              (Finset.univ.filter
                (fun z : Fin m → Bool => ((a, z), c) ∈
                  productFamilyOfGlobal e F))
              (fun _ : Fin m => false))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ c : Fin s → Bool, Boolean.MultilinearPoly.cubeWeight s q c *
        |(∑ z : Fin m → Bool,
            Boolean.MultilinearPoly.cubeWeight m q z * productIndicator
              (Finset.univ.filter
                (fun z : Fin m → Bool => ((a, z), c) ∈
                  productFamilyOfGlobal e F)) z) -
          productIndicator
            (Finset.univ.filter
              (fun z : Fin m → Bool => ((a, z), c) ∈
                productFamilyOfGlobal e F))
            (fun _ : Fin m => false)| := by
      apply Finset.sum_congr rfl
      intro c _
      rw [abs_mul, abs_of_nonneg (hOutside c)]
    _ ≤ ∑ c : Fin s → Bool, Boolean.MultilinearPoly.cubeWeight s q c *
        (boolBoundaryMass (fun z => Boolean.MultilinearPoly.cubeWeight m q z)
          (Finset.univ.filter
            (fun z : Fin m → Bool => ((a, z), c) ∈
              productFamilyOfGlobal e F)) /
          (1 - q) ^ (m - 1)) := by
      apply Finset.sum_le_sum
      intro c _
      exact mul_le_mul_of_nonneg_left (hscalar c) (hOutside c)
    _ = productBlockBoundaryMass
          (fun a => Boolean.MultilinearPoly.cubeWeight r q a)
          (Boolean.MultilinearPoly.cubeWeight m q)
          (fun c : Fin s → Bool => Boolean.MultilinearPoly.cubeWeight s q c)
          (productFamilyOfGlobal e F) a /
        (Boolean.MultilinearPoly.cubeWeight r q a * (1 - q) ^ (m - 1)) := by
      unfold productBlockBoundaryMass
      have hInside_ne :
          Boolean.MultilinearPoly.cubeWeight r q a ≠ 0 := ne_of_gt hInside
      have hden_ne : (1 - q) ^ (m - 1) ≠ 0 := ne_of_gt hden_pos
      calc
        ∑ c : Fin s → Bool, Boolean.MultilinearPoly.cubeWeight s q c *
            (boolBoundaryMass (fun z => Boolean.MultilinearPoly.cubeWeight m q z)
              (Finset.univ.filter
                (fun z : Fin m → Bool => ((a, z), c) ∈
                  productFamilyOfGlobal e F)) /
              (1 - q) ^ (m - 1)) =
          ∑ c : Fin s → Bool,
            (Boolean.MultilinearPoly.cubeWeight s q c *
              boolBoundaryMass (fun z => Boolean.MultilinearPoly.cubeWeight m q z)
                (Finset.univ.filter
                  (fun z : Fin m → Bool => ((a, z), c) ∈
                    productFamilyOfGlobal e F))) /
              (1 - q) ^ (m - 1) := by
                apply Finset.sum_congr rfl
                intro c _
                ring
        _ = (∑ c : Fin s → Bool,
            Boolean.MultilinearPoly.cubeWeight s q c *
              boolBoundaryMass (fun z => Boolean.MultilinearPoly.cubeWeight m q z)
                (Finset.univ.filter
                  (fun z : Fin m → Bool => ((a, z), c) ∈
                    productFamilyOfGlobal e F))) /
              (1 - q) ^ (m - 1) := by
                rw [← Finset.sum_div]
        _ = (∑ c : Fin s → Bool,
            Boolean.MultilinearPoly.cubeWeight s q c *
              (Boolean.MultilinearPoly.cubeWeight r q a *
                boolBoundaryMass (fun z => Boolean.MultilinearPoly.cubeWeight m q z)
                  (Finset.univ.filter
                    (fun z : Fin m → Bool => ((a, z), c) ∈
                      productFamilyOfGlobal e F)))) /
              (Boolean.MultilinearPoly.cubeWeight r q a * (1 - q) ^ (m - 1)) := by
                field_simp
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro c _
                ring

open Classical in
lemma extensionMass_block_sub_false_abs_le_cone_twoK_influenceThreshold
    {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s)
    (q : ℝ) (F : Finset (Fin n → Bool))
    (a : Fin r → Bool) (k : ℕ) (hm : m ≤ 2 * k)
    (hq0 : 0 < q) (hq1 : q < 1)
    (hInfl : ∀ i : Fin m,
      RussoMargulis.coordinateInfluence n q F (middleCoordinate e i) <
        ((2 : ℝ) ^ (10 * k))⁻¹)
    (hmono : RussoMargulis.monotoneFamily F) :
    |(∑ z : Fin m → Bool,
        Boolean.MultilinearPoly.cubeWeight m q z *
          extensionMass (fun c : Fin s → Bool =>
            Boolean.MultilinearPoly.cubeWeight s q c)
            (productFamilyOfGlobal e F) (a, z)) -
        extensionMass (fun c : Fin s → Bool =>
          Boolean.MultilinearPoly.cubeWeight s q c)
          (productFamilyOfGlobal e F)
          (a, fun _ : Fin m => false)| ≤
      (((2 * k : ℕ) : ℝ) * ((2 : ℝ) ^ (10 * k))⁻¹) /
        (Boolean.MultilinearPoly.cubeWeight r q a * (1 - q) ^ (m - 1)) := by
  have hq0' : 0 ≤ q := le_of_lt hq0
  have hq1' : q ≤ 1 := le_of_lt hq1
  have hInside : 0 < Boolean.MultilinearPoly.cubeWeight r q a := by
    unfold Boolean.MultilinearPoly.cubeWeight
    apply Finset.prod_pos
    intro i _
    cases a i <;> simp [hq0, sub_pos.mpr hq1]
  have hden_pos : 0 <
      Boolean.MultilinearPoly.cubeWeight r q a * (1 - q) ^ (m - 1) := by
    exact mul_pos hInside (pow_pos (sub_pos.mpr hq1) _)
  have hboundary := productBlockBoundaryMass_le_twoK_influenceThreshold
    e q F a k hm hq0' hq1' hInfl
  have hloss := extensionMass_block_sub_false_abs_le_boundary_cone_div
    e q F a hq0 hq1 hmono
  calc
    |(∑ z : Fin m → Bool,
        Boolean.MultilinearPoly.cubeWeight m q z *
          extensionMass (fun c : Fin s → Bool =>
            Boolean.MultilinearPoly.cubeWeight s q c)
            (productFamilyOfGlobal e F) (a, z)) -
        extensionMass (fun c : Fin s → Bool =>
          Boolean.MultilinearPoly.cubeWeight s q c)
          (productFamilyOfGlobal e F)
          (a, fun _ : Fin m => false)| ≤
      productBlockBoundaryMass
        (fun a => Boolean.MultilinearPoly.cubeWeight r q a)
        (Boolean.MultilinearPoly.cubeWeight m q)
        (fun c : Fin s → Bool => Boolean.MultilinearPoly.cubeWeight s q c)
        (productFamilyOfGlobal e F) a /
        (Boolean.MultilinearPoly.cubeWeight r q a * (1 - q) ^ (m - 1)) := hloss
    _ ≤ (((2 * k : ℕ) : ℝ) * ((2 : ℝ) ^ (10 * k))⁻¹) /
        (Boolean.MultilinearPoly.cubeWeight r q a * (1 - q) ^ (m - 1)) := by
      exact div_le_div_of_nonneg_right hboundary (le_of_lt hden_pos)

open Classical in
/-- The cone form of the conditional-loss estimate: for `r, m ≤ 2k`, `1/4 ≤ q ≤ 1/2` and
`2 ≤ k`, `3/4 - 2k · 2^(-10k) / (μ_q(a) · (1 - q)^(m - 1)) ≥ 5/8`, where `μ_q(a)` is the
`q`-biased weight of the trace `a`. -/
lemma paperConditionalLossConeEndpoint
    {r m : ℕ} (q : ℝ) (k : ℕ) (a : Fin r → Bool)
    (hr : r ≤ 2 * k) (hm : m ≤ 2 * k)
    (hq_lower : (1 : ℝ) / 4 ≤ q)
    (hq_upper : q ≤ (1 : ℝ) / 2)
    (hk : 2 ≤ k) :
    (3 : ℝ) / 4 -
        (((2 * k : ℕ) : ℝ) * ((2 : ℝ) ^ (10 * k))⁻¹) /
          (Boolean.MultilinearPoly.cubeWeight r q a * (1 - q) ^ (m - 1)) ≥
      (5 : ℝ) / 8 := by
  have hq_pos : 0 < q := lt_of_lt_of_le (by norm_num) hq_lower
  have hq_lt_one : q < 1 := lt_of_le_of_lt hq_upper (by norm_num)
  have hprod_pos : 0 < q * (1 - q) :=
    mul_pos hq_pos (sub_pos.mpr hq_lt_one)
  have hweight_lower :
      ((1 : ℝ) / 8) ^ r ≤
        Boolean.MultilinearPoly.cubeWeight r q a := by
    calc
      ((1 : ℝ) / 8) ^ r ≤ (q * (1 - q)) ^ r := by
        apply pow_le_pow_left₀ (by norm_num)
        have hq_factor : (1 : ℝ) / 8 ≤ q * (1 - q) := by
          nlinarith [sq_nonneg (q - (1 / 2 : ℝ))]
        exact hq_factor
      _ ≤ Boolean.MultilinearPoly.cubeWeight r q a :=
        RussoMargulis.cubeWeight_ge_probProduct_pow r q a
          (le_of_lt hq_pos) (le_of_lt hq_lt_one)
  have hweight_r :
      ((1 : ℝ) / 8) ^ (2 * k) ≤
        Boolean.MultilinearPoly.cubeWeight r q a := by
    have hpow := pow_le_pow_of_le_one (by norm_num : 0 ≤ (1 : ℝ) / 8)
      (by norm_num : (1 : ℝ) / 8 ≤ 1) hr
    exact hpow.trans hweight_lower
  have htail_lower :
      ((1 : ℝ) / 2) ^ (m - 1) ≤ (1 - q) ^ (m - 1) := by
    apply pow_le_pow_left₀ (by norm_num)
    linarith
  have htail_m :
      ((1 : ℝ) / 2) ^ (2 * k - 1) ≤ (1 - q) ^ (m - 1) := by
    have hexp : m - 1 ≤ 2 * k - 1 := by omega
    exact (pow_le_pow_of_le_one (by norm_num : 0 ≤ (1 : ℝ) / 2)
      (by norm_num : (1 : ℝ) / 2 ≤ 1) hexp).trans htail_lower
  have hden_lower :
      ((1 : ℝ) / 8) ^ (2 * k) * ((1 : ℝ) / 2) ^ (2 * k - 1) ≤
        Boolean.MultilinearPoly.cubeWeight r q a * (1 - q) ^ (m - 1) := by
    have hweight_pos : 0 < Boolean.MultilinearPoly.cubeWeight r q a := by
      unfold Boolean.MultilinearPoly.cubeWeight
      apply Finset.prod_pos
      intro i _
      cases a i <;> simp [hq_pos, sub_pos.mpr hq_lt_one]
    exact mul_le_mul hweight_r htail_m
      (by positivity) (le_of_lt hweight_pos)
  have hden_pos : 0 <
      Boolean.MultilinearPoly.cubeWeight r q a * (1 - q) ^ (m - 1) := by
    exact mul_pos
      (by
        unfold Boolean.MultilinearPoly.cubeWeight
        apply Finset.prod_pos
        intro i _
        cases a i <;> simp [hq_pos, sub_pos.mpr hq_lt_one])
      (pow_pos (sub_pos.mpr hq_lt_one) _)
  have hpower :
      (((2 * k : ℕ) : ℝ) * ((2 : ℝ) ^ (10 * k))⁻¹) /
          (Boolean.MultilinearPoly.cubeWeight r q a * (1 - q) ^ (m - 1)) ≤
        (1 : ℝ) / 8 := by
    have hbase :
        ((1 : ℝ) / 8) ^ (2 * k) * ((1 : ℝ) / 2) ^ (2 * k - 1) =
          ((2 : ℝ) ^ (8 * k - 1))⁻¹ := by
      calc
        ((1 : ℝ) / 8) ^ (2 * k) * ((1 : ℝ) / 2) ^ (2 * k - 1) =
            ((2 : ℝ)⁻¹) ^ (3 * (2 * k)) *
              ((2 : ℝ)⁻¹) ^ (2 * k - 1) := by
                rw [show (1 : ℝ) / 8 = (2 : ℝ)⁻¹ ^ 3 by norm_num,
                  show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num, ← pow_mul]
        _ = ((2 : ℝ)⁻¹) ^ (3 * (2 * k) + (2 * k - 1)) := by
              rw [← pow_add]
        _ = ((2 : ℝ)⁻¹) ^ (8 * k - 1) := by
              congr 1
              omega
        _ = ((2 : ℝ) ^ (8 * k - 1))⁻¹ := by
              rw [inv_pow]
    have hden : 0 < ((1 : ℝ) / 8) ^ (2 * k) *
        ((1 : ℝ) / 2) ^ (2 * k - 1) := by positivity
    have hquot := div_le_div_of_nonneg_left
      (show 0 ≤ ((2 * k : ℕ) : ℝ) * ((2 : ℝ) ^ (10 * k))⁻¹ by positivity)
      hden hden_lower
    have hpow2 :
        (((2 * k : ℕ) : ℝ) * ((2 : ℝ) ^ (10 * k))⁻¹) /
            (((2 : ℝ) ^ (8 * k - 1))⁻¹) ≤ (1 : ℝ) / 8 := by
      rw [div_inv_eq_mul]
      have hexp : 10 * k = (8 * k - 1) + (2 * k + 1) := by omega
      have hfactor :
          (2 : ℝ) ^ (10 * k) =
            (2 : ℝ) ^ (8 * k - 1) * (2 : ℝ) ^ (2 * k + 1) := by
        rw [hexp, pow_add]
      have hlin : 16 * (k : ℝ) ≤ (2 : ℝ) ^ (2 * k + 1) := by
        have hlin' : ∀ j : ℕ, 2 ≤ j →
            16 * (j : ℝ) ≤ (2 : ℝ) ^ (2 * j + 1) := by
          intro j hj
          induction j, hj using Nat.le_induction with
          | base => norm_num
          | succ j hj ih =>
              rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega,
                pow_add]
              norm_num [Nat.cast_add] at ⊢
              have hj' : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
              nlinarith [ih, (show 0 ≤ (2 : ℝ) ^ (2 * j + 1) by positivity)]
        exact hlin' k hk
      rw [hfactor]
      rw [mul_inv_rev]
      have hcancel :
          ((2 : ℝ) ^ (8 * k - 1))⁻¹ * (2 : ℝ) ^ (8 * k - 1) = 1 := by
        exact inv_mul_cancel₀ (by positivity)
      calc
        ((2 * k : ℕ) : ℝ) *
              (((2 : ℝ) ^ (2 * k + 1))⁻¹ *
                ((2 : ℝ) ^ (8 * k - 1))⁻¹) *
              (2 : ℝ) ^ (8 * k - 1) =
            ((2 * k : ℕ) : ℝ) *
              ((2 : ℝ) ^ (2 * k + 1))⁻¹ := by
                calc
                  ((2 * k : ℕ) : ℝ) *
                        (((2 : ℝ) ^ (2 * k + 1))⁻¹ *
                          ((2 : ℝ) ^ (8 * k - 1))⁻¹) *
                        (2 : ℝ) ^ (8 * k - 1) =
                      ((2 * k : ℕ) : ℝ) *
                        ((2 : ℝ) ^ (2 * k + 1))⁻¹ *
                        (((2 : ℝ) ^ (8 * k - 1))⁻¹ *
                          (2 : ℝ) ^ (8 * k - 1)) := by ring
                  _ = ((2 * k : ℕ) : ℝ) *
                        ((2 : ℝ) ^ (2 * k + 1))⁻¹ := by
                    rw [hcancel, mul_one]
        _ ≤ (1 : ℝ) / 8 := by
              rw [← div_eq_mul_inv]
              apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ (2 * k + 1))).2
              norm_num [Nat.cast_mul]
              nlinarith [hlin]
    rw [hbase] at hquot
    exact hquot.trans hpow2
  nlinarith [hpower]

open Classical in
lemma extensionMass_block_ge_five_eighths_of_three_quarter
    {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s)
    (q : ℝ) (F : Finset (Fin n → Bool))
    (a : Fin r → Bool) (k : ℕ)
    (hr : r ≤ 2 * k) (hm : m ≤ 2 * k)
    (hq_lower : (1 : ℝ) / 4 ≤ q)
    (hq_upper : q ≤ (1 : ℝ) / 2)
    (hk : 2 ≤ k)
    (hInfl : ∀ i : Fin m,
      RussoMargulis.coordinateInfluence n q F (middleCoordinate e i) <
        ((2 : ℝ) ^ (10 * k))⁻¹)
    (hmono : RussoMargulis.monotoneFamily F)
    (hthree : (3 : ℝ) / 4 ≤
      ∑ z : Fin m → Bool,
        Boolean.MultilinearPoly.cubeWeight m q z *
          extensionMass (fun c : Fin s → Bool =>
            Boolean.MultilinearPoly.cubeWeight s q c)
            (productFamilyOfGlobal e F) (a, z)) :
    (5 : ℝ) / 8 ≤
      extensionMass (fun c : Fin s → Bool =>
        Boolean.MultilinearPoly.cubeWeight s q c)
        (productFamilyOfGlobal e F)
        (a, fun _ : Fin m => false) := by
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) hq_lower
  have hq1 : q < 1 := lt_of_le_of_lt hq_upper (by norm_num)
  have hloss := extensionMass_block_sub_false_abs_le_cone_twoK_influenceThreshold
    e q F a k hm hq0 hq1 hInfl hmono
  have hend := paperConditionalLossConeEndpoint q k a hr hm hq_lower hq_upper hk
  have hdiff := (abs_le.mp hloss).2
  nlinarith [hend, hdiff, hthree]

open Classical in
/-- Fixing low-influence coordinates to `false` keeps conditional mass: if a monotone family `F`
has conditional mass at least `3/4` at old assignment `a` averaged over the middle block, and
every middle coordinate has influence below `2^(-10k)`, then the residual family obtained by
fixing the old block to `a` and the middle block to `false` has biased weight at least `5/8`. -/
lemma residualFamily_ge_five_eighths_of_three_quarter
    {n r m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s)
    (q : ℝ) (F : Finset (Fin n → Bool))
    (a : Fin r → Bool) (k : ℕ)
    (hr : r ≤ 2 * k) (hm : m ≤ 2 * k)
    (hq_lower : (1 : ℝ) / 4 ≤ q)
    (hq_upper : q ≤ (1 : ℝ) / 2)
    (hk : 2 ≤ k)
    (hInfl : ∀ i : Fin m,
      RussoMargulis.coordinateInfluence n q F (middleCoordinate e i) <
        ((2 : ℝ) ^ (10 * k))⁻¹)
    (hmono : RussoMargulis.monotoneFamily F)
    (hthree : (3 : ℝ) / 4 ≤
      ∑ z : Fin m → Bool,
        Boolean.MultilinearPoly.cubeWeight m q z *
          extensionMass (fun c : Fin s → Bool =>
            Boolean.MultilinearPoly.cubeWeight s q c)
            (productFamilyOfGlobal e F) (a, z)) :
    (5 : ℝ) / 8 ≤
      KMS.BiasedLongCode.generalFamilyWeight q
        (KMS.BiasedLongCode.residualFamily (productFocusSet e)
          (productFixedAssignment e a (fun _ : Fin m => false)) F) := by
  have htail := extensionMass_block_ge_five_eighths_of_three_quarter
    e q F a k hr hm hq_lower hq_upper hk hInfl hmono hthree
  rw [generalFamilyWeight_residualFamily_eq_productResidualFamily
    e q F a (fun _ : Fin m => false),
    generalFamilyWeight_productResidualFamily_eq_extensionMass
      e q F a (fun _ : Fin m => false)]
  exact htail

lemma biasedFamilyWeight_eq_productFamilyMass
    (n : ℕ) (J : Finset (Fin n)) (q : ℝ)
    (F : Finset (Boolean.BooleanCube n)) :
    Boolean.RussoMargulis.biasedFamilyWeight n q F =
      productFamilyMass (cubeInsideWeight n J q) (cubeOutsideWeight n J q)
        (cubeSplitFamily n J F) := by
  classical
  unfold Boolean.RussoMargulis.biasedFamilyWeight productFamilyMass
  have hprod :
      (∑ a : cubeInsideIndex n J → Bool,
        ∑ b : cubeOutsideIndex n J → Bool,
          productIndicator (cubeSplitFamily n J F) (a, b) *
            (cubeInsideWeight n J q a * cubeOutsideWeight n J q b)) =
        ∑ z : (cubeInsideIndex n J → Bool) × (cubeOutsideIndex n J → Bool),
          productIndicator (cubeSplitFamily n J F) z *
            (cubeInsideWeight n J q z.1 * cubeOutsideWeight n J q z.2) := by
    exact (Fintype.sum_prod_type
      (fun z => productIndicator (cubeSplitFamily n J F) z *
        (cubeInsideWeight n J q z.1 * cubeOutsideWeight n J q z.2))).symm
  rw [hprod]
  exact Fintype.sum_equiv (cubeSplitEquiv n J)
    (fun x : Boolean.BooleanCube n =>
      Boolean.RussoMargulis.familyIndicator F x *
        Boolean.MultilinearPoly.cubeWeight n q x)
    (fun z => productIndicator (cubeSplitFamily n J F) z *
      (cubeInsideWeight n J q z.1 * cubeOutsideWeight n J q z.2)) (by
      intro x
      have hmem :
          Boolean.RussoMargulis.familyIndicator F x =
            productIndicator (cubeSplitFamily n J F) (cubeSplitEquiv n J x) := by
        have hm := mem_cubeSplitFamily n J F x
        by_cases hx : x ∈ F
        · simp [Boolean.RussoMargulis.familyIndicator, productIndicator, hx, hm]
        · simp [Boolean.RussoMargulis.familyIndicator, productIndicator, hx, hm]
      have hweight :
          Boolean.MultilinearPoly.cubeWeight n q x =
            cubeInsideWeight n J q (cubeSplitEquiv n J x).1 *
              cubeOutsideWeight n J q (cubeSplitEquiv n J x).2 := by
        rw [← cubeWeight_split n J q
          (cubeSplitEquiv n J x).1 (cubeSplitEquiv n J x).2]
        simp
      rw [hmem, hweight]
      )

/-- The conditional-majority family on the Boolean cube, pulled back from the
trace/complement product. -/
def cubeThresholdFamily
    (n : ℕ) (J : Finset (Fin n)) (q : ℝ)
    (F : Finset (Boolean.BooleanCube n)) (θ : ℝ) :
    Finset (Boolean.BooleanCube n) :=
  cubeSplitFamilyBack n J
    (thresholdFamily (cubeOutsideWeight n J q) (cubeSplitFamily n J F) θ)

lemma cubeSplitFamily_cubeThresholdFamily
    (n : ℕ) (J : Finset (Fin n)) (q : ℝ)
    (F : Finset (Boolean.BooleanCube n)) (θ : ℝ) :
    cubeSplitFamily n J (cubeThresholdFamily n J q F θ) =
      thresholdFamily (cubeOutsideWeight n J q) (cubeSplitFamily n J F) θ := by
  exact cubeSplitFamilyBack_split n J _

/-- A nonempty `3/4`-threshold family on `J` provides a trace `aJ` on `J` whose extension mass
is at least `3/4`. -/
lemma exists_thresholdTrace_extensionMass_ge_three_quarter
    (n : ℕ) (J : Finset (Fin n)) (q : ℝ)
    (F : Finset (Boolean.BooleanCube n))
    (h : (cubeThresholdFamily n J q F (3 / 4 : ℝ)).Nonempty) :
    ∃ aJ : cubeInsideIndex n J → Bool,
      (3 : ℝ) / 4 ≤
        extensionMass (cubeOutsideWeight n J q)
          (cubeSplitFamily n J F) aJ := by
  obtain ⟨x, hx⟩ := h
  let aJ := (cubeSplitEquiv n J x).1
  have hmem := mem_cubeSplitFamily n J
    (cubeThresholdFamily n J q F (3 / 4 : ℝ)) x
  rw [cubeSplitFamily_cubeThresholdFamily] at hmem
  have hthreshold :
      cubeSplitEquiv n J x ∈
        thresholdFamily (cubeOutsideWeight n J q)
          (cubeSplitFamily n J F) (3 / 4 : ℝ) :=
    hmem.mpr hx
  have hstrict :
      (3 : ℝ) / 4 <
        extensionMass (cubeOutsideWeight n J q)
          (cubeSplitFamily n J F) aJ :=
    (thresholdFamily_mem (cubeOutsideWeight n J q)
      (cubeSplitFamily n J F) (3 / 4 : ℝ) aJ
      (cubeSplitEquiv n J x).2).mp hthreshold
  exact ⟨aJ, le_of_lt hstrict⟩

lemma biasedFamilyWeight_symmDiff_cubeThreshold_eq_productFamilyMass
    (n : ℕ) (J : Finset (Fin n)) (q : ℝ)
    (F : Finset (Boolean.BooleanCube n)) (θ : ℝ) :
    Boolean.RussoMargulis.biasedFamilyWeight n q
        (F ∆ cubeThresholdFamily n J q F θ) =
      productFamilyMass (cubeInsideWeight n J q) (cubeOutsideWeight n J q)
        (cubeSplitFamily n J F ∆
          thresholdFamily (cubeOutsideWeight n J q) (cubeSplitFamily n J F) θ) := by
  rw [biasedFamilyWeight_eq_productFamilyMass n J q
    (F ∆ cubeThresholdFamily n J q F θ)]
  rw [cubeSplitFamily_symmDiff]
  rw [cubeSplitFamily_cubeThresholdFamily]

/-- The Boolean-cube form of `productFamilyMass_symmDiff_thresholdFamily_le`: under the
`q`-biased measure, the `1/2`-majority on the trace `J` is at least as close to `F` as any family
`G` depending only on the coordinates in `J`. -/
theorem biasedFamilyWeight_symmDiff_cubeThreshold_le_of_junta
    (n : ℕ) (J : Finset (Fin n)) (q : ℝ)
    (F G : Finset (Boolean.BooleanCube n))
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hG : ∀ x y, (∀ i ∈ J, x i = y i) → (x ∈ G ↔ y ∈ G)) :
    Boolean.RussoMargulis.biasedFamilyWeight n q
        (F ∆ cubeThresholdFamily n J q F (1 / 2 : ℝ)) ≤
      Boolean.RussoMargulis.biasedFamilyWeight n q (F ∆ G) := by
  have hGsplit :
      ∀ a b₁ b₂,
        ((a, b₁) ∈ cubeSplitFamily n J G ↔
          (a, b₂) ∈ cubeSplitFamily n J G) := by
    intro a b₁ b₂
    have hxy := hG
      ((cubeSplitEquiv n J).symm (a, b₁))
      ((cubeSplitEquiv n J).symm (a, b₂)) (by
        intro i hi
        rw [cubeSplitEquiv_symm_apply_mem n J
          (a := a) (b := b₁) i hi,
          cubeSplitEquiv_symm_apply_mem n J
            (a := a) (b := b₂) i hi])
    have hmem₁ :
        (a, b₁) ∈ cubeSplitFamily n J G ↔
          (cubeSplitEquiv n J).symm (a, b₁) ∈ G := by
      simpa using
        (mem_cubeSplitFamily n J G
          ((cubeSplitEquiv n J).symm (a, b₁)))
    have hmem₂ :
        (a, b₂) ∈ cubeSplitFamily n J G ↔
          (cubeSplitEquiv n J).symm (a, b₂) ∈ G := by
      simpa using
        (mem_cubeSplitFamily n J G
          ((cubeSplitEquiv n J).symm (a, b₂)))
    rw [hmem₁, hmem₂]
    exact hxy
  rw [biasedFamilyWeight_symmDiff_cubeThreshold_eq_productFamilyMass n J q F
    (1 / 2 : ℝ)]
  rw [biasedFamilyWeight_eq_productFamilyMass n J q (F ∆ G)]
  rw [cubeSplitFamily_symmDiff]
  exact productFamilyMass_symmDiff_thresholdFamily_le
    (cubeInsideWeight n J q) (cubeOutsideWeight n J q)
    (fun a => cubeInsideWeight_nonneg n J q hq0 hq1 a)
    (cubeOutsideWeight_sum n J q)
    (cubeSplitFamily n J F) (cubeSplitFamily n J G) hGsplit

/-- The paper's `(1/2)`-to-`(3/4)` rounding claim on the Boolean cube, under the `q`-biased
measure. -/
theorem majorityThreeQuarter_close_cube
    (n : ℕ) (J : Finset (Fin n)) (q : ℝ)
    (F : Finset (Boolean.BooleanCube n)) (η : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hhalf : Boolean.RussoMargulis.biasedFamilyWeight n q
        (F ∆ cubeThresholdFamily n J q F (1 / 2 : ℝ)) ≤ η) :
    Boolean.RussoMargulis.biasedFamilyWeight n q
        (F ∆ cubeThresholdFamily n J q F (3 / 4 : ℝ)) ≤ 5 * η := by
  have hInside : ∀ a, 0 ≤ cubeInsideWeight n J q a := by
    intro a
    exact cubeInsideWeight_nonneg n J q hq0 hq1 a
  have hOutside : ∀ b, 0 ≤ cubeOutsideWeight n J q b := by
    intro b
    exact cubeOutsideWeight_nonneg n J q hq0 hq1 b
  have hhalf' := hhalf
  rw [biasedFamilyWeight_symmDiff_cubeThreshold_eq_productFamilyMass n J q F
    (1 / 2 : ℝ)] at hhalf'
  have hclose := majorityThreeQuarter_close
    (cubeInsideWeight n J q) (cubeOutsideWeight n J q)
    hInside hOutside (cubeOutsideWeight_sum n J q)
    (cubeSplitFamily n J F) η hhalf'
  rw [biasedFamilyWeight_symmDiff_cubeThreshold_eq_productFamilyMass n J q F
    (3 / 4 : ℝ)]
  exact hclose

/-- The Boolean-cube form of `majorityThreeQuarter_nonempty_of_mass`: the `3/4`-threshold
family on `J` is nonempty when `F` has biased weight at least `ε / 2` and is `ε / 20`-close to
its `1/2`-majority. -/
theorem majorityThreeQuarter_nonempty_cube
    (n : ℕ) (J : Finset (Fin n)) (q : ℝ)
    (F : Finset (Boolean.BooleanCube n)) (ε : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hε : 0 < ε)
    (hF : ε / 2 ≤ Boolean.RussoMargulis.biasedFamilyWeight n q F)
    (hhalf : Boolean.RussoMargulis.biasedFamilyWeight n q
        (F ∆ cubeThresholdFamily n J q F (1 / 2 : ℝ)) ≤ ε / 20) :
    (cubeThresholdFamily n J q F (3 / 4 : ℝ)).Nonempty := by
  classical
  have hInside : ∀ a, 0 ≤ cubeInsideWeight n J q a := by
    intro a
    exact cubeInsideWeight_nonneg n J q hq0 hq1 a
  have hOutside : ∀ b, 0 ≤ cubeOutsideWeight n J q b := by
    intro b
    exact cubeOutsideWeight_nonneg n J q hq0 hq1 b
  have hF' := hF
  rw [biasedFamilyWeight_eq_productFamilyMass n J q F] at hF'
  have hhalf' := hhalf
  rw [biasedFamilyWeight_symmDiff_cubeThreshold_eq_productFamilyMass n J q F
    (1 / 2 : ℝ)] at hhalf'
  have hnonempty := majorityThreeQuarter_nonempty_of_mass
    (cubeInsideWeight n J q) (cubeOutsideWeight n J q)
    hInside hOutside (cubeOutsideWeight_sum n J q)
    (cubeSplitFamily n J F) ε hε hF' hhalf'
  unfold cubeThresholdFamily
  exact Finset.Nonempty.map hnonempty

open Classical in
lemma extensionMass_block_ge_three_quarter_of_monotone_enlargement
    {n r u m s : ℕ}
    (e : Fin n ≃ (Fin r ⊕ Fin m) ⊕ Fin s)
    (q : ℝ) (F : Finset (Fin n → Bool)) (J : Finset (Fin n))
    (aJ : cubeInsideIndex n J → Bool) (a : Fin r → Bool)
    (E : (cubeOutsideIndex n J → Bool) ≃
      ((Fin u → Bool) × (Fin m → Bool)) × (Fin s → Bool))
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hsource : (3 : ℝ) / 4 ≤ extensionMass (cubeOutsideWeight n J q)
      (cubeSplitFamily n J F) aJ)
    (hweight : ∀ y : cubeOutsideIndex n J → Bool,
      cubeOutsideWeight n J q y =
        Boolean.MultilinearPoly.cubeWeight u q (E y).1.1 *
          Boolean.MultilinearPoly.cubeWeight m q (E y).1.2 *
          Boolean.MultilinearPoly.cubeWeight s q (E y).2)
    (hpoint : ∀ y : cubeOutsideIndex n J → Bool,
      (cubeSplitEquiv n J).symm (aJ, y) ≤
        (productAssignmentEquiv e).symm
          ((a, (E y).1.2), (E y).2))
    (hmono : RussoMargulis.monotoneFamily F) :
    (3 : ℝ) / 4 ≤ ∑ z : Fin m → Bool,
      Boolean.MultilinearPoly.cubeWeight m q z *
        extensionMass (fun c : Fin s → Bool => Boolean.MultilinearPoly.cubeWeight s q c)
          (productFamilyOfGlobal e F) (a, z) := by
  let G : (((Fin u → Bool) × (Fin m → Bool)) × (Fin s → Bool)) → ℝ :=
    fun v => Boolean.MultilinearPoly.cubeWeight u q v.1.1 *
      (productIndicator (productFamilyOfGlobal e F) ((a, v.1.2), v.2) *
        (Boolean.MultilinearPoly.cubeWeight m q v.1.2 *
          Boolean.MultilinearPoly.cubeWeight s q v.2))
  let Gsmall : ((Fin m → Bool) × (Fin s → Bool)) → ℝ :=
    fun p => productIndicator (productFamilyOfGlobal e F) ((a, p.1), p.2) *
      (Boolean.MultilinearPoly.cubeWeight m q p.1 *
        Boolean.MultilinearPoly.cubeWeight s q p.2)
  have htarget : (∑ z : Fin m → Bool,
      Boolean.MultilinearPoly.cubeWeight m q z *
        extensionMass (fun c : Fin s → Bool => Boolean.MultilinearPoly.cubeWeight s q c)
          (productFamilyOfGlobal e F) (a, z)) =
      ∑ p : (Fin m → Bool) × (Fin s → Bool), Gsmall p := by
    unfold Gsmall extensionMass
    calc
      (∑ z : Fin m → Bool, Boolean.MultilinearPoly.cubeWeight m q z *
        ∑ c : Fin s → Bool, productIndicator (productFamilyOfGlobal e F) ((a, z), c) *
          (fun c : Fin s → Bool => Boolean.MultilinearPoly.cubeWeight s q c) c) =
          ∑ z : Fin m → Bool, ∑ c : Fin s → Bool,
            productIndicator (productFamilyOfGlobal e F) ((a, z), c) *
              (Boolean.MultilinearPoly.cubeWeight m q z *
                Boolean.MultilinearPoly.cubeWeight s q c) := by
        apply Finset.sum_congr rfl
        intro z _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        ring
      _ = ∑ p : (Fin m → Bool) × (Fin s → Bool), Gsmall p :=
        (Fintype.sum_prod_type Gsmall).symm
  have hpoint_indicator : ∀ y : cubeOutsideIndex n J → Bool,
      productIndicator (cubeSplitFamily n J F) (aJ, y) ≤
        productIndicator (productFamilyOfGlobal e F)
          ((a, (E y).1.2), (E y).2) := by
    intro y
    have hsplitmem_iff : (aJ, y) ∈ cubeSplitFamily n J F ↔
        (cubeSplitEquiv n J).symm (aJ, y) ∈ F := by
      have h := mem_cubeSplitFamily n J F
        ((cubeSplitEquiv n J).symm (aJ, y))
      rw [Equiv.apply_symm_apply] at h
      exact h
    by_cases hmem : (cubeSplitEquiv n J).symm (aJ, y) ∈ F
    · have hsplitmem : (aJ, y) ∈ cubeSplitFamily n J F :=
        hsplitmem_iff.mpr hmem
      have htarget_mem : (productAssignmentEquiv e).symm
          ((a, (E y).1.2), (E y).2) ∈ F := hmono hmem (hpoint y)
      have htarget_split : ((a, (E y).1.2), (E y).2) ∈
          productFamilyOfGlobal e F :=
        (productFamilyOfGlobal_mem_iff e F a (E y).1.2 (E y).2).2 htarget_mem
      simp only [productIndicator, ite_eq_left hsplitmem, ite_eq_left htarget_split]
      exact le_rfl
    · have hsplitmem : (aJ, y) ∉ cubeSplitFamily n J F :=
        fun h => hmem (hsplitmem_iff.mp h)
      unfold productIndicator
      split_ifs <;> norm_num
  have hsum : ∑ y : cubeOutsideIndex n J → Bool,
      productIndicator (cubeSplitFamily n J F) (aJ, y) *
        cubeOutsideWeight n J q y ≤ ∑ y : cubeOutsideIndex n J → Bool, G (E y) := by
    apply Finset.sum_le_sum
    intro y _
    have hweight_nonneg : 0 ≤ cubeOutsideWeight n J q y :=
      cubeOutsideWeight_nonneg n J q hq0 hq1 y
    have hmul := mul_le_mul_of_nonneg_right (hpoint_indicator y) hweight_nonneg
    calc
      productIndicator (cubeSplitFamily n J F) (aJ, y) * cubeOutsideWeight n J q y ≤
          productIndicator (productFamilyOfGlobal e F) ((a, (E y).1.2), (E y).2) *
            cubeOutsideWeight n J q y := hmul
      _ = G (E y) := by
        rw [hweight y]
        dsimp [G]
        ring
  have hsum_equiv : (∑ y : cubeOutsideIndex n J → Bool, G (E y)) =
      ∑ v : ((Fin u → Bool) × (Fin m → Bool)) × (Fin s → Bool), G v :=
    Fintype.sum_equiv E (fun y : cubeOutsideIndex n J → Bool => G (E y)) G
      (by intro y; rfl)
  have hcollapse :
      (∑ v : ((Fin u → Bool) × (Fin m → Bool)) × (Fin s → Bool), G v) =
      ∑ p : (Fin m → Bool) × (Fin s → Bool), Gsmall p := by
    let H : (Fin m → Bool) × (Fin s → Bool) → ℝ := Gsmall
    have hgeneric :
        (∑ v : ((Fin u → Bool) × (Fin m → Bool)) × (Fin s → Bool),
          Boolean.MultilinearPoly.cubeWeight u q v.1.1 * H (v.1.2, v.2)) =
        ∑ p : (Fin m → Bool) × (Fin s → Bool), H p := by
      calc
        (∑ v : ((Fin u → Bool) × (Fin m → Bool)) × (Fin s → Bool),
          Boolean.MultilinearPoly.cubeWeight u q v.1.1 * H (v.1.2, v.2)) =
            ∑ up : (Fin u → Bool) × (Fin m → Bool), ∑ c : Fin s → Bool,
              Boolean.MultilinearPoly.cubeWeight u q up.1 * H (up.2, c) := by
                rw [Fintype.sum_prod_type]
        _ = ∑ uval : Fin u → Bool, ∑ z : Fin m → Bool, ∑ c : Fin s → Bool,
              Boolean.MultilinearPoly.cubeWeight u q uval * H (z, c) := by
                simpa using (Fintype.sum_prod_type' (fun uval z =>
                  ∑ c : Fin s → Bool,
                    Boolean.MultilinearPoly.cubeWeight u q uval * H (z, c)))
        _ = ∑ uval : Fin u → Bool, ∑ p : (Fin m → Bool) × (Fin s → Bool),
              Boolean.MultilinearPoly.cubeWeight u q uval * H p := by
                apply Finset.sum_congr rfl
                intro uval _
                exact (Fintype.sum_prod_type' (fun z c =>
                  Boolean.MultilinearPoly.cubeWeight u q uval * H (z, c))).symm
        _ = ∑ p : (Fin m → Bool) × (Fin s → Bool), ∑ uval : Fin u → Bool,
              Boolean.MultilinearPoly.cubeWeight u q uval * H p := by
                rw [Finset.sum_comm]
        _ = ∑ p : (Fin m → Bool) × (Fin s → Bool),
              (∑ uval : Fin u → Bool, Boolean.MultilinearPoly.cubeWeight u q uval) * H p := by
                apply Finset.sum_congr rfl
                intro p _
                rw [Finset.sum_mul]
        _ = ∑ p : (Fin m → Bool) × (Fin s → Bool), H p := by
                simp [Boolean.MultilinearPoly.sum_cubeWeight_eq_one]
    simpa [G, Gsmall, H] using hgeneric
  calc
    (3 : ℝ) / 4 ≤ ∑ y : cubeOutsideIndex n J → Bool,
        productIndicator (cubeSplitFamily n J F) (aJ, y) *
          cubeOutsideWeight n J q y := hsource
    _ ≤ ∑ y : cubeOutsideIndex n J → Bool, G (E y) := hsum
    _ = ∑ v : ((Fin u → Bool) × (Fin m → Bool)) × (Fin s → Bool), G v := hsum_equiv
    _ = ∑ p : (Fin m → Bool) × (Fin s → Bool), Gsmall p := hcollapse
    _ = ∑ z : Fin m → Bool, Boolean.MultilinearPoly.cubeWeight m q z *
        extensionMass (fun c : Fin s → Bool => Boolean.MultilinearPoly.cubeWeight s q c)
          (productFamilyOfGlobal e F) (a, z) := htarget.symm

/-- Enlarging the trace preserves conditional mass for monotone families: if the trace `aJ` on
`jSet` has extension mass at least `3/4`, then setting `pSet \ jSet` to `true` (via
`fullOldAssignment`) and averaging over the middle block gives conditional mass at least `3/4`.
-/
lemma extensionMass_block_ge_three_quarter_of_focus_enlargement
    {n : ℕ} (q : ℝ) (F : Finset (Fin n → Bool))
    (jSet pSet dSet : Finset (Fin n))
    (hJP : jSet ⊆ pSet)
    (aJ : cubeInsideIndex n jSet → Bool)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hsource : (3 : ℝ) / 4 ≤ extensionMass (cubeOutsideWeight n jSet q)
      (cubeSplitFamily n jSet F) aJ)
    (hmono : RussoMargulis.monotoneFamily F) :
    (3 : ℝ) / 4 ≤
      ∑ z : Fin (Fintype.card (outsideMiddle n jSet pSet dSet)) → Bool,
        Boolean.MultilinearPoly.cubeWeight
            (Fintype.card (outsideMiddle n jSet pSet dSet)) q z *
          extensionMass
            (fun c : Fin (Fintype.card (outsideTail n jSet pSet dSet)) → Bool =>
              Boolean.MultilinearPoly.cubeWeight
                (Fintype.card (outsideTail n jSet pSet dSet)) q c)
            (productFamilyOfGlobal
              (fullThreeFinEquivOnOutside n jSet pSet dSet hJP) F)
            (fullOldAssignment n jSet pSet dSet hJP aJ, z) := by
  apply extensionMass_block_ge_three_quarter_of_monotone_enlargement
    (e := fullThreeFinEquivOnOutside n jSet pSet dSet hJP)
    (E := outsideThreeAssignmentEquiv n jSet pSet dSet)
    (a := fullOldAssignment n jSet pSet dSet hJP aJ)
    q F jSet aJ
  · exact hq0
  · exact hq1
  · exact hsource
  · intro y
    exact outsideThreeWeight n jSet pSet dSet q y
  · exact fullThree_hpoint n jSet pSet dSet hJP aJ
  · exact hmono

end
end FriedgutRounding
end UniqueGames.KMS
