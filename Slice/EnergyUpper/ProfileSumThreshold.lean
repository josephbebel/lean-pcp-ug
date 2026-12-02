import Slice.EnergyUpper.SumConditionalExpectation

/-!
# Sum of the conditional expectations of an indicator

`profile_sum_threshold`: for `0 < r < n` and every family `U ⊆ Slice n r`,
`∑ᵢ E[1_U | i ∈ S] = n · μ(U)`, since each `S ∈ U` is counted once for each of its `r` elements
and `n · C(n - 1, r - 1) = r · C(n, r)`.
-/

open Finset
namespace Slice
section
open Probability

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

omit [DecidableEq (Fin n)] in
/--
The conditional expectation `α_i = E[1_U | i ∈ S]` is some real number.

The statement is a tautology and records no formula for `α_i` in terms of the fiber thresholds.
-/
lemma _root_.Slice.UniqueTester.conditionalExpectation_indicator_threshold
    (U : Finset (Slice n r)) (i : Fin n) :
    ∃ (expr : ℝ), conditionalExpectation (indicator U) i = expr := by
  exact ⟨conditionalExpectation (indicator U) i, rfl⟩

omit [DecidableEq (Fin n)] in
/--
For `0 < r < n` and every family `U`, `∑ᵢ α_i = n · μ(U)`, where `α_i = E[1_U | i ∈ S]` and
`μ(U)` is the mean of `1_U`.
-/
lemma _root_.Slice.UniqueTester.profile_sum_threshold
    (hr : 0 < r) (hrn : r < n)
    (U : Finset (Slice n r)) :
    ∑ i : Fin n, conditionalExpectation (indicator U) i =
      n * mean (indicator U) := by
  -- `∑ᵢ αᵢ = (∑ᵢ ∑_{S ∋ i} 1_U(S)) / C(n - 1, r - 1) = r |U| / C(n - 1, r - 1)`, since each `S ∈ U`
  -- is counted `r` times, and `n μ(U) = n |U| / C(n, r)`. Conclude with
  -- `r · C(n, r) = n · C(n - 1, r - 1)`.

  have hrn' : r ≤ n := by omega

  unfold conditionalExpectation

  -- Each set `{S : i ∈ S}` has `C(n - 1, r - 1) ≠ 0` elements
  have h_card_filter : ∀ i : Fin n,
      ((Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1)).card = Nat.choose (n - 1) (r - 1) := by
    intro i
    exact card_slices_containing hr i

  have h_card_nonzero : Nat.choose (n - 1) (r - 1) ≠ 0 := by
    refine Nat.pos_iff_ne_zero.mp ?_
    exact Nat.choose_pos (by omega)

  have h_expand_avgOn : ∀ i : Fin n,
      avgOn ((Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1)) (indicator U) =
        (∑ S ∈ (Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1), indicator U S) /
          (Nat.choose (n - 1) (r - 1) : ℝ) := by
    intro i
    unfold avgOn
    rw [h_card_filter i]
    simp [h_card_nonzero]

  conv_lhs =>
    arg 2; ext i
    rw [h_expand_avgOn i]

  rw [← Finset.sum_div]


  -- `∑ᵢ ∑_{S ∋ i} 1_U(S) = ∑_{S ∈ U} |S| = r |U|`

  have h_double_sum :
      ∑ i : Fin n, ∑ S ∈ (Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1), indicator U S =
        r * U.card := by

    calc ∑ i : Fin n, ∑ S ∈ (Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1), indicator U S
        = ∑ i : Fin n, ∑ S : Slice n r, indicator U S * (if i ∈ S.1 then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          trans (∑ S ∈ Finset.univ, (if i ∈ S.1 then indicator U S else 0))
          · rw [← Finset.sum_filter]
          · apply Finset.sum_congr rfl
            intro S _
            by_cases h : i ∈ S.1 <;> simp [h]
      _ = ∑ S : Slice n r, ∑ i : Fin n, indicator U S * (if i ∈ S.1 then 1 else 0) := by
          rw [Finset.sum_comm]
      _ = ∑ S : Slice n r, indicator U S * (∑ i : Fin n, (if i ∈ S.1 then 1 else 0)) := by
          apply Finset.sum_congr rfl
          intro S _
          rw [Finset.mul_sum]
      _ = ∑ S : Slice n r, indicator U S * r := by
          apply Finset.sum_congr rfl
          intro S _
          -- `∑ᵢ [i ∈ S] = |S| = r`
          congr 1
          have h_boole : ∑ i : Fin n, (if i ∈ S.1 then (1 : ℝ) else 0) = S.1.card := by
            have h1 : ∑ i : Fin n, (if i ∈ S.1 then (1 : ℝ) else 0) =
                      ((Finset.univ : Finset (Fin n)).filter (fun i => i ∈ S.1)).card := by
              convert Finset.sum_boole (s := Finset.univ) (p := fun i => i ∈ S.1) using 1
            have h2 : ((Finset.univ : Finset (Fin n)).filter (fun i => i ∈ S.1)) = S.1 := by
              ext i; simp
            rw [h1, h2]
          rw [h_boole, S.property]
      _ = ∑ S : Slice n r, r * indicator U S := by
          apply Finset.sum_congr rfl
          intro S _
          ring
      _ = r * ∑ S : Slice n r, indicator U S := by
          rw [← Finset.mul_sum]
      _ = r * U.card := by
          rw [sum_indicator U]

  rw [h_double_sum]

  unfold mean avg
  rw [Slice.card]

  -- `n · C(n - 1, r - 1) = r · C(n, r)`
  have h_identity : (n : ℝ) * (Nat.choose (n - 1) (r - 1) : ℝ) = (r : ℝ) * (Nat.choose n r : ℝ) := by
    have h_pos_n : 0 < n := Nat.lt_of_lt_of_le hr hrn'
    have h_nat := Probability.choose_mul_eq_of_pos h_pos_n hr
    rw [← Nat.cast_mul, ← Nat.cast_mul, h_nat]
    simp [mul_comm]

  have h_choose_pos : (Nat.choose n r : ℝ) ≠ 0 := by
    simp [Nat.cast_eq_zero]
    refine Nat.pos_iff_ne_zero.mp ?_
    exact Nat.choose_pos (by omega)


  rw [sum_indicator U]
  field_simp [h_card_nonzero, h_choose_pos]
  calc (r : ℝ) * (U.card : ℝ) * (Nat.choose n r : ℝ)
      = (U.card : ℝ) * ((r : ℝ) * (Nat.choose n r : ℝ)) := by ring
    _ = (U.card : ℝ) * ((n : ℝ) * (Nat.choose (n - 1) (r - 1) : ℝ)) := by rw [← h_identity]
    _ = (U.card : ℝ) * (Nat.choose (n - 1) (r - 1) : ℝ) * (n : ℝ) := by ring

end
end Slice
