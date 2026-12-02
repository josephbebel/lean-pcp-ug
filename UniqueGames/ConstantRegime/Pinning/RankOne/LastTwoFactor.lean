import UniqueGames.ConstantRegime.Pinning.RankOne.PureBiasBilinear
import UniqueGames.ConstantRegime.Pinning.RankOne.BilinearRankCard

import Mathlib.Data.Fintype.Card

/-!
# ConstantRegime: last-two-factor rank pinning from `pureBias` (axioms-free)

This file packages the clean two-factor endpoint needed in the constant-regime reduction plan:

* `pureBias [m,n] s` equals the bilinear bias of the induced bilinear map `bilinOfTensor s`,
  hence equals `1 / card(range (bilinOfTensor s))`.
* As a consequence, `pureBias [m,n] s ≥ 1/2` forces `card(range (bilinOfTensor s)) ≤ 2`
  (rank at most `1`).
-/

namespace UniqueGames.ConstantRegime
open Boolean

open scoped BigOperators

noncomputable section

section

variable {m n : ℕ}

local notation "dims2" => ([m, n] : List ℕ)
local notation "T2" => Tensor dims2

local notation "U" => Vec m
local notation "V" => Vec n

-- Named instances to avoid cross-module constant-name clashes.
local instance instAddCommGroupT2_LastTwo : AddCommGroup T2 :=
  UniqueGames.instAddCommGroupTensor (dims := dims2)
local instance instFintypeT2_LastTwo : Fintype T2 :=
  UniqueGames.instFintypeTensor (dims := dims2)
local instance instModuleT2_LastTwo : Module F2 T2 :=
  UniqueGames.instModuleTensor (dims := dims2)

local instance instAddCommGroupU_LastTwo : AddCommGroup U := by infer_instance
local instance instFintypeU_LastTwo : Fintype U := by infer_instance
local instance instDecidableEqU_LastTwo : DecidableEq U := by infer_instance
local instance instModuleU_LastTwo : Module F2 U := by infer_instance

local instance instAddCommGroupV_LastTwo : AddCommGroup V := by infer_instance
local instance instFintypeV_LastTwo : Fintype V := by infer_instance
local instance instDecidableEqV_LastTwo : DecidableEq V := by infer_instance
local instance instModuleV_LastTwo : Module F2 V := by infer_instance

theorem pureBias_two_eq_inv_card_range (s : T2) :
    pureBias dims2 s
      =
    (1 : ℝ) / (Nat.card (LinearMap.range (bilinOfTensor (m := m) (n := n) s)) : ℝ) := by
  classical
  -- `pureBias = bilinBias`.
  have hbias :
      pureBias dims2 s
        =
      bilinBias (bilinOfTensor (m := m) (n := n) s) := by
    simpa using (pureBias_two_eq_bilinBias (m := m) (n := n) s)
  -- `bilinBias = 1 / card(range)`.
  have hrange :
      bilinBias (bilinOfTensor (m := m) (n := n) s)
        =
      (1 : ℝ) / (Nat.card (LinearMap.range (bilinOfTensor (m := m) (n := n) s)) : ℝ) := by
    simpa using
      (bilinBias_eq_inv_card_range (β := bilinOfTensor (m := m) (n := n) s))
  simpa [hbias] using hrange

theorem card_range_bilinOfTensor_le_two_of_pureBias_ge_half (s : T2)
    (h : pureBias dims2 s ≥ (1 : ℝ) / 2) :
    Nat.card (LinearMap.range (bilinOfTensor (m := m) (n := n) s)) ≤ 2 := by
  classical
  -- Rewrite the bias as `1 / card(range)`.
  have hbias :
      (1 : ℝ) / (Nat.card (LinearMap.range (bilinOfTensor (m := m) (n := n) s)) : ℝ)
        ≥
      (1 : ℝ) / 2 := by
    simpa [pureBias_two_eq_inv_card_range (m := m) (n := n) (s := s)] using h
  -- Set `c := card(range)` as a real number.
  set c : ℝ := (Nat.card (LinearMap.range (bilinOfTensor (m := m) (n := n) s)) : ℝ)
  have hcpos : 0 < c := by
    -- `range` is nonempty (contains `0`), so its (finite) cardinal is positive.
    have hnat : 0 < Nat.card (LinearMap.range (bilinOfTensor (m := m) (n := n) s)) := by
      classical
      exact Nat.card_pos
    simpa [c] using (show (0 : ℝ) < (Nat.card (LinearMap.range (bilinOfTensor (m := m) (n := n) s)) : ℝ) from
      (by exact_mod_cast hnat))
  have hcne : c ≠ 0 := ne_of_gt hcpos
  -- Multiply the inequality `(1/2) ≤ 1/c` by `c > 0`.
  have hmul :
      ((1 : ℝ) / 2) * c ≤ ((1 : ℝ) / c) * c := by
    exact mul_le_mul_of_nonneg_right hbias (le_of_lt hcpos)
  have hhalf : ((1 : ℝ) / 2) * c ≤ (1 : ℝ) := by
    -- `((1/c) * c) = 1` since `c ≠ 0`.
    simpa [div_eq_mul_inv, hcne, mul_assoc] using hmul
  -- Multiply by `2` to get `c ≤ 2`.
  have hc_le_two : c ≤ (2 : ℝ) := by
    have h' := mul_le_mul_of_nonneg_left hhalf (show (0 : ℝ) ≤ (2 : ℝ) by norm_num)
    -- `2 * ((1/2)*c) = c` and `2 * 1 = 2`.
    simpa [mul_assoc, div_eq_mul_inv] using h'
  -- Cast back to a natural-number inequality.
  have : (Nat.card (LinearMap.range (bilinOfTensor (m := m) (n := n) s)) : ℝ) ≤ (2 : ℝ) := by
    simpa [c] using hc_le_two
  exact_mod_cast this

end

end

end UniqueGames.ConstantRegime
