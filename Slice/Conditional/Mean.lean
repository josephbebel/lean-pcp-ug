import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Slice.Basic
import Probability.Average.Basic

/-!
# Conditional means of coordinates

The conditional mean `conditionalMean f i = 𝔼[f | i ∈ S]` of a function on the Johnson slice,
its normalization by `n/r`, and the double-counting identity `∑ i, α_i = n · 𝔼[f]`.
-/

namespace Slice


variable {n r : ℕ}

/-- `r/n ≠ 0` when `0 < r` and `0 < n`. -/
lemma r_div_n_ne_zero (hr : 0 < r) (hn : 0 < n) : (r : ℝ) / (n : ℝ) ≠ 0 :=
  div_ne_zero (Nat.cast_pos.mpr hr).ne' (Nat.cast_pos.mpr hn).ne'

/--
The conditional mean `α_i := 𝔼[f | i ∈ S]` for coordinate `i`, defined as
`𝔼[f · 1_{i ∈ S}] / (r/n)` (the probability that `i ∈ S` is `r/n`), and as `0` when `r/n = 0`,
that is, when `r = 0` or `n = 0`.
-/
noncomputable def conditionalMean (f : Slice n r → ℝ) (i : Fin n) : ℝ := by
  classical
  let denom : ℝ := r / n
  exact if denom = 0 then 0 else
    Probability.avg (fun S : Slice n r => if i ∈ S.val then f S else 0) / denom

/--
When `r/n ≠ 0`, `conditionalMean f i = 𝔼[f · 1_{i ∈ S}] / (r/n)`.
-/
lemma conditionalMean_eq_of_denom_ne_zero (f : Slice n r → ℝ) (i : Fin n)
    (h : (r : ℝ) / (n : ℝ) ≠ 0) :
    conditionalMean f i =
      Probability.avg (fun S : Slice n r => if i ∈ S.val then f S else 0) / ((r : ℝ) / (n : ℝ)) := by
  unfold conditionalMean
  simp only [h, ↓reduceIte]

/--
For `0 < r`, `conditionalMean f i = 𝔼[f · 1_{i ∈ S}] · (n/r)`.
-/
lemma conditionalMean_wellDefined (hr : 0 < r)
    (f : Slice n r → ℝ) (i : Fin n) :
    conditionalMean f i =
      Probability.avg (fun S : Slice n r => if i ∈ S.val then f S else 0) * (n / r) := by
  -- `i : Fin n` gives `0 < n`.
  have hn := Fin.pos i
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_denom := r_div_n_ne_zero hr hn
  rw [conditionalMean_eq_of_denom_ne_zero _ _ h_denom]
  field_simp [hr_pos.ne', hn_pos.ne']

/-- **Sum of conditional means.** For `0 < r < n`, `∑_i α_i = n · 𝔼[f]`.

This is double counting: each slice `S` contributes `f(S)` to exactly `r` of the sums
`𝔼[f · 1_{i ∈ S}]`, once for each `i ∈ S`. -/
lemma sum_conditionalMean (hr : 0 < r) (hrn : r < n)
    (f : Slice n r → ℝ) :
    (∑ i : Fin n, conditionalMean f i) = n * Probability.avg f := by
  have hn : 0 < n := by omega
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_denom : (r : ℝ) / (n : ℝ) ≠ 0 := div_ne_zero hr_pos.ne' hn_pos.ne'
  -- After swapping the sums, each `f(S)` appears `r` times, once for each `i ∈ S`.
  have h_key : (∑ i : Fin n, Probability.avg (fun S => if i ∈ S.val then f S else 0)) = r * Probability.avg f := by
    unfold Probability.avg
    have h_total_pos : (0 : ℝ) < Fintype.card (Slice n r) := by
      apply Nat.cast_pos.mpr
      rw [Fintype.card_pos_iff]
      refine ⟨⟨Finset.image (Fin.castLE (Nat.le_of_lt hrn)) (Finset.univ : Finset (Fin r)), ?_⟩⟩
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective (Nat.le_of_lt hrn))]
      simp [Fintype.card_fin]
    rw [← Finset.sum_div]
    rw [Finset.sum_comm]
    have h_inner : ∀ S : Slice n r, (∑ i : Fin n, if i ∈ S.val then f S else 0) = f S * r := by
      intro S
      have h_count : (∑ i : Fin n, if i ∈ S.val then (1 : ℝ) else 0) = r := by
        rw [Finset.sum_boole]
        simp [S.property]
      calc (∑ i : Fin n, if i ∈ S.val then f S else 0)
          = (∑ i : Fin n, (if i ∈ S.val then 1 else 0) * f S) := by
            congr 1; ext i; by_cases hi : i ∈ S.val <;> simp [hi]
        _ = (∑ i : Fin n, if i ∈ S.val then 1 else 0) * f S := by rw [← Finset.sum_mul]
        _ = r * f S := by rw [h_count]
        _ = f S * r := mul_comm _ _
    simp only [h_inner]
    rw [← Finset.sum_mul, mul_comm, mul_div_assoc]

  calc (∑ i : Fin n, conditionalMean f i)
      = ∑ i : Fin n, (Probability.avg (fun S => if i ∈ S.val then f S else 0) / (r / n)) := by
        congr 1; ext i
        convert conditionalMean_eq_of_denom_ne_zero f i h_denom
    _ = ∑ i : Fin n, Probability.avg (fun S => if i ∈ S.val then f S else 0) * (n / r) := by
        congr 1; ext i
        rw [div_eq_mul_inv, inv_div, mul_comm]
    _ = (∑ i : Fin n, Probability.avg (fun S => if i ∈ S.val then f S else 0)) * (n / r) := by
        rw [← Finset.sum_mul]
    _ = r * Probability.avg f * (n / r) := by rw [h_key]
    _ = r * (n / r) * Probability.avg f := by ring
    _ = n * Probability.avg f := by field_simp [hr_pos.ne']
end Slice
