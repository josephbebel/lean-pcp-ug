import Slice.EnergyUpper.CoeffAlgebraic
import Slice.Profile.Energy.UpperBound

/-!
# Approximation by level-set indicators

Properties of `dyadicApprox g m = (1/m) · ∑_{k < m} 1_{g ≥ (k+1)/m}`, the approximation of a
function `g : Slice n r → [0, 1]` by an average of `m` level-set indicators: it is within `1/m`
of `g` pointwise (`dyadicApprox_error`), and its conditional expectations are within `1/m` of
those of `g` (`conditionalExpectation_dyadicApprox_error`). The file also records linearity of
`conditionalExpectation`.
-/

open Finset
namespace Slice
section
open Slice.UniqueTester
open Probability

open BigOperators Real Slice

variable {n r : ℕ}

/-- For `g` with values in `[0, 1]`, the level-set approximation `dyadicApprox g m` is within
`1/m` of `g` at every point: it equals `⌊m g(S)⌋₊ / m`. -/
lemma _root_.Slice.UniqueTester.dyadicApprox_error (g : Slice n r → ℝ) (m : ℕ) (hm : 0 < m)
    (h_bounded : ∀ S, 0 ≤ g S ∧ g S ≤ 1) (S : Slice n r) :
    |dyadicApprox g m S - g S| ≤ 1 / (m : ℝ) := by
  set x := g S with hx_def
  have hx_nonneg : 0 ≤ x := (h_bounded S).1
  have hx_le_one : x ≤ 1 := (h_bounded S).2
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos

  unfold dyadicApprox levelSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

  -- The sum counts the `k < m` with `x ≥ (k+1)/m`, that is, the `j ∈ {1, …, m}` with `j ≤ m x`;
  -- this count is `⌊m x⌋₊`.

  -- For k ∈ range m, we have k < m, so k + 1 ≤ m is always true
  have sum_simp : ∑ k ∈ Finset.range m, (if k + 1 ≤ m ∧ x ≥ (↑(k + 1) : ℝ) / (m : ℝ) then (1 : ℝ) else 0) =
      ∑ k ∈ Finset.range m, (if x ≥ ((k : ℝ) + 1) / (m : ℝ) then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_range] at hk
    have hkm : k + 1 ≤ m := hk
    simp only [hkm, true_and, Nat.cast_add, Nat.cast_one]

  rw [sum_simp]

  -- The sum counts k with (k+1)/m ≤ x, which equals ⌊x*m⌋₊
  have sum_eq_floor : ∑ k ∈ Finset.range m, (if x ≥ ((k : ℝ) + 1) / (m : ℝ) then (1 : ℝ) else 0) =
      ⌊x * m⌋₊ := by
    have h_sum_card : ∑ k ∈ Finset.range m, (if x ≥ ((k : ℝ) + 1) / (m : ℝ) then (1 : ℝ) else 0) =
        ((Finset.range m).filter (fun (k : ℕ) => ((k : ℝ) + 1) / (m : ℝ) ≤ x)).card := by
      rw [← Finset.sum_filter]
      simp only [ge_iff_le, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h_sum_card]

    -- `(k+1)/m ≤ x ↔ k+1 ≤ x m`.
    have cond_equiv : ∀ k : ℕ, ((k : ℝ) + 1) / (m : ℝ) ≤ x ↔ (k : ℝ) + 1 ≤ x * m := by
      intro k
      rw [div_le_iff₀ hm_pos]

    have xm_nonneg : 0 ≤ x * m := mul_nonneg hx_nonneg (le_of_lt hm_pos)

    by_cases hxm_small : x * m < 1
    · -- Case: x*m < 1, so ⌊x*m⌋₊ = 0
      have hfloor_zero : ⌊x * m⌋₊ = 0 := Nat.floor_eq_zero.mpr hxm_small
      rw [hfloor_zero]
      have filter_empty : (Finset.range m).filter (fun (k : ℕ) => ((k : ℝ) + 1) / (m : ℝ) ≤ x) = ∅ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
        intro _
        rw [cond_equiv]
        push Not
        calc x * m < 1 := hxm_small
          _ ≤ (k : ℝ) + 1 := by simp
      simp only [filter_empty, Finset.card_empty, Nat.cast_zero]
    · -- Case: x*m ≥ 1
      push Not at hxm_small
      have hfloor_le : (⌊x * m⌋₊ : ℝ) ≤ x * m := Nat.floor_le xm_nonneg
      have hlt_floor_add : x * m < ⌊x * m⌋₊ + 1 := Nat.lt_floor_add_one (x * m)
      have hfloor_le_m : ⌊x * m⌋₊ ≤ m := by
        apply Nat.floor_le_of_le
        calc x * m ≤ 1 * m := mul_le_mul_of_nonneg_right hx_le_one (le_of_lt hm_pos)
          _ = (m : ℝ) := by ring

      -- Show the filter equals range ⌊x*m⌋₊
      have filter_eq_range : (Finset.range m).filter (fun (k : ℕ) => ((k : ℝ) + 1) / (m : ℝ) ≤ x) =
          Finset.range ⌊x * m⌋₊ := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range, cond_equiv]
        constructor
        · intro ⟨_, h⟩
          by_contra hc
          push Not at hc
          have : x * m < (k : ℝ) + 1 := by
            calc x * m < ⌊x * m⌋₊ + 1 := hlt_floor_add
              _ ≤ (k : ℝ) + 1 := by
                have hk_ge : k ≥ ⌊x * m⌋₊ := hc
                have : (⌊x * m⌋₊ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge
                linarith
          linarith
        · intro hk
          constructor
          · exact Nat.lt_of_lt_of_le hk hfloor_le_m
          · have hk_succ : k + 1 ≤ ⌊x * m⌋₊ := hk
            calc (k : ℝ) + 1 = (k + 1 : ℕ) := by simp
              _ ≤ ⌊x * m⌋₊ := Nat.cast_le.mpr hk_succ
              _ ≤ x * m := hfloor_le
      rw [filter_eq_range, Finset.card_range]

  rw [sum_eq_floor]

  -- It remains to show `|⌊x m⌋₊ / m - x| ≤ 1/m`.
  have xm_nonneg : 0 ≤ x * m := mul_nonneg hx_nonneg (le_of_lt hm_pos)
  have hfloor_le : (⌊x * m⌋₊ : ℝ) ≤ x * m := Nat.floor_le xm_nonneg
  have hlt_floor_add : x * m < ⌊x * m⌋₊ + 1 := Nat.lt_floor_add_one (x * m)

  have h_eq : 1 / (m : ℝ) * (⌊x * m⌋₊ : ℝ) = (⌊x * m⌋₊ : ℝ) / m := by ring
  rw [h_eq]

  -- Direction 1: ⌊x*m⌋₊ / m ≤ x
  have h_le : (⌊x * m⌋₊ : ℝ) / m ≤ x := by
    rw [div_le_iff₀ hm_pos]
    exact hfloor_le

  -- Direction 2: x - ⌊x*m⌋₊ / m < 1/m
  have h_lt : x - (⌊x * m⌋₊ : ℝ) / m < 1 / m := by
    have h1 : x < 1 / (m : ℝ) + (⌊x * m⌋₊ : ℝ) / m := by
      rw [add_comm, ← add_div, lt_div_iff₀ hm_pos]
      exact hlt_floor_add
    linarith

  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h_le)]
  exact le_of_lt h_lt

/-- `dyadicApprox g m` is the average of the indicators of the level sets `{g ≥ (k+1)/m}`,
`k < m`. -/
lemma _root_.Slice.UniqueTester.dyadicApprox_eq_indicator_sum (g : Slice n r → ℝ) (m : ℕ) (S : Slice n r) :
    dyadicApprox g m S = (1 / (m : ℝ)) * ∑ k ∈ Finset.range m,
      indicator (levelSet g (k + 1) m) S := by
  unfold dyadicApprox indicator levelSet
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_range] at hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  -- Since k < m, we have k + 1 ≤ m, so simplify the conjunction
  have hkm : k + 1 ≤ m := hk
  simp only [hkm, true_and]

/-- `conditionalExpectation` commutes with scalar multiplication. -/
lemma _root_.Slice.UniqueTester.conditionalExpectation_smul (c : ℝ) (f : Slice n r → ℝ) (i : Fin n) :
    conditionalExpectation (fun S => c * f S) i = c * conditionalExpectation f i := by
  unfold conditionalExpectation avgOn
  classical
  set U := (Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1)
  by_cases h_empty : U.card = 0
  · simp [h_empty]
  · simp only [h_empty, dite_false]
    rw [← Finset.mul_sum]
    rw [mul_div_assoc]

/-- `conditionalExpectation` commutes with finite sums. -/
lemma _root_.Slice.UniqueTester.conditionalExpectation_sum {ι : Type*} (s : Finset ι) (f : ι → Slice n r → ℝ) (i : Fin n) :
    conditionalExpectation (fun S => ∑ j ∈ s, f j S) i =
    ∑ j ∈ s, conditionalExpectation (f j) i := by
  unfold conditionalExpectation avgOn
  classical
  set U := (Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1)
  by_cases h_empty : U.card = 0
  · simp [h_empty]
  · simp only [h_empty, dite_false]
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]

/-- `conditionalExpectation` commutes with finite averages. -/
lemma _root_.Slice.UniqueTester.conditionalExpectation_avg (m : ℕ) (_hm : 0 < m)
    (f : Fin m → (Slice n r → ℝ)) (i : Fin n) :
    conditionalExpectation (fun S => (1 / (m : ℝ)) * ∑ k : Fin m, f k S) i =
      (1 / (m : ℝ)) * ∑ k : Fin m, conditionalExpectation (f k) i := by
  rw [conditionalExpectation_smul]
  congr 1
  rw [conditionalExpectation_sum]

/-- The conditional expectations of `dyadicApprox g m` are within `1/m` of those of `g`. -/
lemma _root_.Slice.UniqueTester.conditionalExpectation_dyadicApprox_error (g : Slice n r → ℝ)
    (h_bounded : ∀ S, 0 ≤ g S ∧ g S ≤ 1) (m : ℕ) (hm : 0 < m) (i : Fin n) :
    |conditionalExpectation (dyadicApprox g m) i - conditionalExpectation g i| ≤ 1 / (m : ℝ) := by
  unfold conditionalExpectation avgOn
  classical
  set U := (Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1)
  by_cases h_empty : U.card = 0
  · simp only [dite_eq_left h_empty, sub_self, abs_zero]
    exact div_nonneg zero_le_one (Nat.cast_nonneg m)
  · simp only [dite_eq_right h_empty]
    have h_card_pos : 0 < U.card := by omega
    have h_cast_pos : 0 < (U.card : ℝ) := Nat.cast_pos.mpr h_card_pos
    rw [← sub_div, abs_div, abs_of_pos h_cast_pos]
    -- |∑(g_m - g)| ≤ ∑|g_m - g| ≤ |U| * (1/m)
    have h_sum_bound : |U.sum (dyadicApprox g m) - U.sum g| ≤ U.card / (m : ℝ) :=
      calc |U.sum (dyadicApprox g m) - U.sum g|
          = |U.sum (fun S => dyadicApprox g m S - g S)| := by
            congr 1; rw [← Finset.sum_sub_distrib]
          _ ≤ U.sum (fun S => |dyadicApprox g m S - g S|) := Finset.abs_sum_le_sum_abs _ _
          _ ≤ U.sum (fun _ => 1 / (m : ℝ)) := by
            apply Finset.sum_le_sum
            intro S _
            exact dyadicApprox_error g m hm h_bounded S
          _ = U.card * (1 / (m : ℝ)) := by simp [Finset.sum_const]
          _ = U.card / (m : ℝ) := by ring
    calc |U.sum (dyadicApprox g m) - U.sum g| / ↑U.card
        ≤ (↑U.card / ↑m) / ↑U.card := div_le_div_of_nonneg_right h_sum_bound (le_of_lt h_cast_pos)
        _ = 1 / ↑m := by
          have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm)
          have hU_ne : (U.card : ℝ) ≠ 0 := ne_of_gt h_cast_pos
          field_simp [hm_ne, hU_ne]
end
end Slice
