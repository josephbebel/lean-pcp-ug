import Slice.Basic
import Slice.Lp.L2Inner
import Slice.Conditional.Mean
import Slice.Card
import Slice.CoordIndicator

/-!
# Conditional expectation given a coordinate

The conditional expectation `conditionalExpectation f i = 𝔼[f | i ∈ S]` as an average over the
slices containing `i`, its expression `(n/m) · ⟨f, x_i⟩` through the coordinate indicator, and its
agreement with `conditionalMean`.
-/

namespace Slice
open Probability
/--
The conditional expectation `α_i := 𝔼[f | i ∈ S]` of `f` given that coordinate `i` lies in the
slice: the average of `f` over the slices containing `i`.
-/
noncomputable def conditionalExpectation (f : Slice n m → ℝ) (i : Fin n) : ℝ :=
  avgOn ((Finset.univ : Finset (Slice n m)).filter (fun S => i ∈ S.1)) f

/-! ## Relating Conditional Expectations to Inner Products -/

/--
The conditional expectation through the inner product with the coordinate indicator: for
`0 < m ≤ n`,

  `α_i = 𝔼[f | i ∈ S] = ⟨f, x_i⟩ / 𝔼[x_i] = (n/m) · ⟨f, x_i⟩`.

The numerator `∑_{S ∋ i} f(S)` is `|Ω| · ⟨f, x_i⟩`, and the number of slices containing `i` is
`C(n-1, m-1) = (m/n) · |Ω|` (`card_slices_containing` and `Probability.choose_mul_eq_of_pos`).
-/
lemma conditionalExpectation_eq_inner (hm : 0 < m) (hmn : m ≤ n) (f : Slice n m → ℝ) (i : Fin n) :
    conditionalExpectation f i = ((n : ℝ) / (m : ℝ)) * l2Inner f (coordIndicator (n := n) (m := m) i) := by
  unfold conditionalExpectation avgOn l2Inner avg coordIndicator
  have h_card : ((Finset.univ : Finset (Slice n m)).filter (fun S => i ∈ S.1)).card ≠ 0 := by
    rw [card_slices_containing hm i]
    -- `C(n-1, m-1) ≠ 0` for `0 < m ≤ n`.
    refine Nat.pos_iff_ne_zero.mp ?_
    refine Nat.choose_pos ?_
    omega
  simp only [h_card]
  -- `∑_S f(S) x_i(S) = ∑_{S ∋ i} f(S)`.
  have h_filter : ∑ S : Slice n m, f S * (if i ∈ S.1 then 1 else 0) =
      (∑ S ∈ (Finset.univ : Finset (Slice n m)).filter (fun S => i ∈ S.1), f S) := by
    conv_lhs => arg 2; ext S; rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
  rw [h_filter]
  -- `|{S ∋ i}| = C(n-1, m-1)` and `|Ω| = C(n, m)`.
  rw [card_slices_containing hm i, Slice.card]
  -- `n · C(n-1, m-1) = m · C(n, m)`.
  have h_pos_n : 0 < n := Nat.lt_of_lt_of_le hm hmn
  have h_identity := Probability.choose_mul_eq_of_pos h_pos_n hm
  have h_cast : (n : ℝ) * (Nat.choose (n - 1) (m - 1) : ℝ) =
      (m : ℝ) * (Nat.choose n m : ℝ) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, h_identity, Nat.mul_comm]
  have h_nonzero_r : (m : ℝ) ≠ 0 := by simp [Nat.cast_eq_zero]; omega
  have h_nonzero_n : (n : ℝ) ≠ 0 := by simp [Nat.cast_eq_zero]; omega
  have h_nonzero_choose_nr : (Nat.choose (n - 1) (m - 1) : ℝ) ≠ 0 := by
    simp [Nat.cast_eq_zero]
    refine Nat.pos_iff_ne_zero.mp ?_
    exact Nat.choose_pos (by omega)
  have h_nonzero_choose : (Nat.choose n m : ℝ) ≠ 0 := by
    simp [Nat.cast_eq_zero]
    refine Nat.pos_iff_ne_zero.mp ?_
    exact Nat.choose_pos (by omega)
  split_ifs with h_empty
  · contradiction
  field_simp [h_nonzero_r, h_nonzero_n, h_nonzero_choose_nr, h_nonzero_choose]
  ring_nf
  have h_expand : ∀ (x : ℝ), x * (m:ℝ) * (Nat.choose n m : ℝ) = x * (Nat.choose (n-1) (m-1) : ℝ) * (n:ℝ) := by
    intro x
    calc x * ↑m * ↑(n.choose m)
        = x * (↑m * ↑(n.choose m)) := by ring
      _ = x * (↑n * ↑((n - 1).choose (m - 1))) := by rw [h_cast]
      _ = x * ↑((n - 1).choose (m - 1)) * ↑n := by ring
  exact h_expand _

/--
`conditionalMean` equals `conditionalExpectation` for `0 < m ≤ n`.

The definitions differ in form:
- `conditionalExpectation f i = (∑_{S ∋ i} f(S)) / |{S ∋ i}|`,
- `conditionalMean f i = (∑_S 1_{i∈S}·f(S)) / (|Ω| · (m/n))`.

They agree because `n · C(n-1, m-1) = m · C(n, m)` gives
`|{S ∋ i}| = C(n-1, m-1) = C(n, m) · (m/n) = |Ω| · (m/n)`, using `card_slices_containing` and
`Slice.card`.
-/
lemma conditionalMean_eq_conditionalExpectation
    (hm : 0 < m) (hmn : m ≤ n) (f : Slice n m → ℝ) (i : Fin n) :
    conditionalMean f i = conditionalExpectation f i := by
  -- Both sides are `(∑_{S ∋ i} f(S))` divided by `|{S ∋ i}| = |Ω| · (m/n)`.

  unfold conditionalMean conditionalExpectation avgOn avg
  classical

  have h_denom_ne : (m : ℝ) / (n : ℝ) ≠ 0 := by
    apply div_ne_zero <;> (simp [Nat.cast_eq_zero]; omega)
  simp only [h_denom_ne, ↓reduceIte]

  -- `n · C(n-1, m-1) = m · C(n, m)`.
  have h_pos_n : 0 < n := Nat.lt_of_lt_of_le hm hmn
  have h_identity := Probability.choose_mul_eq_of_pos h_pos_n hm

  have h_cast : (n : ℝ) * ((n - 1).choose (m - 1) : ℝ) = (m : ℝ) * (n.choose m : ℝ) := by
    have : n * (n - 1).choose (m - 1) = m * n.choose m := h_identity.trans (Nat.mul_comm _ _)
    exact_mod_cast this

  have h_card := card_slices_containing hm i
  have h_card_ne : ((Finset.univ : Finset (Slice n m)).filter (fun S => i ∈ S.1)).card ≠ 0 := by
    rw [h_card]; exact Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega))

  split_ifs with h_empty
  · contradiction

  have h_sum : ∑ S : Slice n m, (if i ∈ S.1 then f S else 0) =
      ((Finset.univ : Finset (Slice n m)).filter (fun S => i ∈ S.1)).sum f := by
    rw [← Finset.sum_filter]

  have h_r : (m : ℝ) ≠ 0 := by simp [Nat.cast_eq_zero]; omega
  have h_n : (n : ℝ) ≠ 0 := by simp [Nat.cast_eq_zero]; omega
  have h_nr : ((n - 1).choose (m - 1) : ℝ) ≠ 0 := by
    simp [Nat.cast_eq_zero]; exact Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega))
  have h_nch : (n.choose m : ℝ) ≠ 0 := by
    simp [Nat.cast_eq_zero]; exact Nat.pos_iff_ne_zero.mp (Nat.choose_pos (by omega))

  have key : ((∑ S : Slice n m, if i ∈ S.1 then f S else 0) / ↑(Fintype.card (Slice n m))) / (↑m / ↑n) =
             ((Finset.univ : Finset (Slice n m)).filter (fun S => i ∈ S.1)).sum f /
             ↑((Finset.univ : Finset (Slice n m)).filter (fun S => i ∈ S.1)).card := by
    rw [h_sum, Slice.card, h_card, div_div]
    congr 1
    field_simp [h_r, h_n]
    rw [mul_comm]
    exact h_cast.symm
  convert key

end Slice
