import Slice.EnergyUpper.Kr2.PositionUniformity
import Slice.Conditional.Expectation

/-!
# Sums of conditional expectations depend only on the family size

`sum_conditionalExpectation_eq_of_card_eq`: for `0 < r < n` and `U, U' ⊆ Slice n r` with
`|U| = |U'|`, `∑ᵢ E[1_U' | i ∈ S] = ∑ᵢ E[1_U | i ∈ S]`, since both equal
`|U| · r / C(n - 1, r - 1)`.
-/

open Finset
namespace Slice
section
open Probability

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

omit [DecidableEq (Fin n)] in
/-- For `0 < r < n`, two families of the same size have the same sum of conditional expectations.

By double counting, `∑ᵢ E[1_V | i ∈ S] = ∑ᵢ #{S ∈ V | i ∈ S} / C(n - 1, r - 1) =
|V| · r / C(n - 1, r - 1)` for every `V`, which depends only on `|V|`.
-/
lemma _root_.Slice.UniqueTester.sum_conditionalExpectation_eq_of_card_eq
    (hr : 0 < r) (hrn : r < n)
    (U U' : Finset (Slice n r))
    (h_card : U.card = U'.card) :
    ∑ i : Fin n, conditionalExpectation (indicator U') i =
    ∑ i : Fin n, conditionalExpectation (indicator U) i := by

  -- `∑ᵢ E[1_V | i ∈ S] = |V| · r / C(n - 1, r - 1)` for every `V`
  have h_sum_formula : ∀ V : Finset (Slice n r),
      ∑ i : Fin n, conditionalExpectation (indicator V) i =
      (V.card * r : ℝ) / (Nat.choose (n - 1) (r - 1) : ℝ) := by
    intro V
    simp only [conditionalExpectation]

    -- Each set `{S : i ∈ S}` is nonempty, so each term is a sum divided by `C(n - 1, r - 1)`
    have h_card_i : ∀ i : Fin n, ((Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1)).card ≠ 0 := by
      intro i
      rw [card_slices_containing hr i]
      refine Nat.pos_iff_ne_zero.mp ?_
      refine Nat.choose_pos ?_
      omega

    have h_expand : ∀ i : Fin n,
        avgOn ((Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1)) (indicator V) =
        (((Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1)).sum (indicator V)) /
        (((Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1)).card : ℝ) := by
      intro i
      unfold avgOn
      simp [h_card_i i]

    conv_lhs => arg 2; ext i; rw [h_expand i, card_slices_containing hr i]

    have h_denom : (Nat.choose (n - 1) (r - 1) : ℝ) ≠ 0 := by
      simp [Nat.cast_eq_zero]
      refine Nat.pos_iff_ne_zero.mp ?_
      refine Nat.choose_pos ?_
      omega

    rw [← Finset.sum_div]


    congr 1

    -- Double counting: `∑ᵢ #{S ∈ V : i ∈ S} = ∑_{S ∈ V} |S| = |V| · r`

    have h_indicator_eq : ∀ i : Fin n,
        ((Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1)).sum (indicator V) =
        ((Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1)).sum (fun S => if S ∈ V then 1 else 0) := by
      intro i
      apply Finset.sum_congr rfl
      intros S _
      exact indicator_apply V S

    conv_lhs => arg 2; ext i; rw [h_indicator_eq i]


    have h_card_in_V : ∀ i : Fin n,
        ((Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1)).sum (fun S => if S ∈ V then (1:ℝ) else 0) =
        ((V.filter (fun S => i ∈ S.1)).card : ℝ) := by
      intro i
      have h1 : ((Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1)).sum (fun S => if S ∈ V then (1:ℝ) else 0) =
               (((Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1)).filter (fun S => S ∈ V)).card := by
        rw [← Finset.sum_filter]
        simp [Finset.sum_const, nsmul_eq_mul, mul_one]
      have h2 : ((Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1)).filter (fun S => S ∈ V) =
               V.filter (fun S => i ∈ S.1) := by
        rw [Finset.filter_comm]
        have : ((Finset.univ : Finset (Slice n r)).filter (fun S => S ∈ V)) = V := by
          ext S
          simp
        rw [this]
      rw [h1, h2]

    conv_lhs => arg 2; ext i; rw [h_card_in_V i]

    have h_total_pairs : ∑ i : Fin n, ((V.filter (fun S => i ∈ S.1)).card : ℝ) = (V.card * r : ℝ) := by
      have h_fubini : ∑ i : Fin n, (V.filter (fun S => i ∈ S.1)).card =
             ∑ S ∈ V, ((Finset.univ : Finset (Fin n)).filter (fun i => i ∈ S.1)).card := by
        have h1 : ∀ i, (V.filter (fun S => i ∈ S.1)).card = ∑ S ∈ V, if i ∈ S.1 then (1:ℕ) else 0 := by
          intro i
          rw [Finset.sum_boole (p := fun (S : Slice n r) => i ∈ S.1)]
          simp
        have h2 : ∀ (S : Slice n r), ((Finset.univ : Finset (Fin n)).filter (fun i => i ∈ S.1)).card =
                       ∑ i : Fin n, if i ∈ S.1 then (1:ℕ) else 0 := by
          intro S
          rw [Finset.sum_boole (p := fun i => i ∈ S.1)]
          simp
        conv_lhs => arg 2; ext i; rw [h1 i]
        rw [Finset.sum_comm]
        congr 1; ext S
        exact (h2 S).symm
      norm_cast
      rw [h_fubini]
      have h_card_S : ∀ S ∈ V, ((Finset.univ : Finset (Fin n)).filter (fun i => i ∈ S.1)).card = r := by
        intros S _
        have : (Finset.univ : Finset (Fin n)).filter (fun i => i ∈ S.1) = S.1 := by
          ext i
          simp only [Finset.mem_univ, Finset.mem_filter, true_and]
        rw [this, S.2]
      trans (∑ _ ∈ V, (r : ℕ))
      · apply Finset.sum_congr rfl
        exact h_card_S
      · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        ac_rfl

    rw [h_total_pairs]

  rw [h_sum_formula U', h_sum_formula U, h_card]

end
end Slice
