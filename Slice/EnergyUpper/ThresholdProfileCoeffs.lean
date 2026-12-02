import Slice.EnergyUpper.ThresholdCoeffAB

/-!
# Threshold coefficients for the profile sum of squares

For a left-compressed family `U` of `r`-subsets of `Fin n`, let `αᵢ` be the density of `U` among
the `r`-sets containing `i` (`conditionalExpectation (indicator U) i`) and `T(F)` the threshold
(`fiberCount`) of an `(r - 1)`-set `F`. `threshold_profile_coeffs` writes
`∑ᵢ αᵢ² = A · avg(T²) + B · avg(T) + D` with explicit `A` and `B` (the values satisfying
`C_full · n · A = -1 / (N (N - 1))` and `C_full · n · B = 1 / N`, see
`threshold_coeff_A_identity`), and with `D` the residual for this `U`, expressed through the
off-diagonal sum of threshold-indicator products.
-/

open Finset
namespace Slice
section
open Slice.UniqueTester
open Probability

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

omit [DecidableEq (Fin n)] in
/-- For `1 < r < n` and a left-compressed family `U`, there are `A, B, D` with
`∑ᵢ αᵢ² = A · avgThresholdSq + B · avgThreshold + D`, where `A = A' · C(n, r-1) / C(n-1, r-1)²`
and `B = B' · C(n, r-1) / C(n-1, r-1)²` for the explicit binomial expressions `A'`, `B'` in the
statement, and `D = ((1 - B') ∑ T + offDiag - A' ∑ T²) / C(n-1, r-1)²` depends on `U` through
`∑ T`, `∑ T²` and the off-diagonal count `offDiag` of triples `(F₁, F₂, i)` with `F₁ ≠ F₂` and
`i` below both thresholds.

The proof writes `αᵢ = (#{F : i ∉ F, rank_F(i) < T(F)}) / C(n-1, r-1)` using
`leftCompressed_threshold_characterization`, squares and sums over `i`, and splits the resulting
double sum over fiber pairs into the diagonal, which contributes `∑ T`, and the off-diagonal
part. The residual `D` is defined so that the identity holds; no closed form for it is derived
here.
-/
lemma _root_.Slice.UniqueTester.threshold_profile_coeffs
    {n r : ℕ}
    (hr : 1 < r) (hrn : r < n)
    (U : Finset (Slice n r))
    (hLC : Slice.LeftCompressed U) :
    let hr_pos : 0 < r := by omega
    let N := n - r + 1
    let C := Nat.choose (n - 1) (r - 1)
    let C_n_r1 := Nat.choose n (r - 1)
    ∃ (A_final B_final D_final : ℝ),
      (∑ i : Fin n, (conditionalExpectation (indicator U) i)^2 =
        A_final * avgThresholdSq hr_pos U +
        B_final * avgThreshold hr_pos U +
        D_final) ∧
      A_final = (-(C : ℝ)^2 * ((n - r : ℕ) : ℝ)^2 / ((C_n_r1 : ℝ) * ((n - 1 : ℕ) : ℝ) * (N : ℝ) * ((N - 1 : ℕ) : ℝ))) * (C_n_r1 : ℝ) / ((C : ℝ) ^ 2) ∧
      B_final = ((C : ℝ)^2 * ((n - r : ℕ) : ℝ)^2 / ((C_n_r1 : ℝ) * ((n - 1 : ℕ) : ℝ) * (N : ℝ))) * (C_n_r1 : ℝ) / ((C : ℝ) ^ 2) ∧
      D_final = (let sum_T_sq := sumThresholdSq hr_pos U
                 let sum_T := sumThreshold hr_pos U
                 let off_diagonal := ∑ F₁ : Slice n (r - 1), ∑ F₂ ∈ (Finset.univ : Finset (Slice n (r - 1))).filter (fun F₂ => F₁ ≠ F₂),
                     ∑ i : Fin n,
                     (if isInBothThresholds hr_pos U F₁ F₂ i then (1 : ℝ) else 0)
                 let A' := -(C : ℝ)^2 * ((n - r : ℕ) : ℝ)^2 / ((C_n_r1 : ℝ) * ((n - 1 : ℕ) : ℝ) * (N : ℝ) * ((N - 1 : ℕ) : ℝ))
                 let B' := (C : ℝ)^2 * ((n - r : ℕ) : ℝ)^2 / ((C_n_r1 : ℝ) * ((n - 1 : ℕ) : ℝ) * (N : ℝ))
                 let D' := (1 - B') * sum_T + off_diagonal - A' * sum_T_sq
                 D' / ((C : ℝ) ^ 2)) := by
  intro hr_pos N C C_n_r1
  classical

  -- Express `αᵢ` through fibers: for left-compressed `U`,
  -- `αᵢ = (∑_{F : i ∉ F} 1[rank_F(i) < T(F)]) / C(n-1, r-1)`.

  have h_card_fiber : Nat.choose (n - 1) (r - 1) ≠ 0 := by
    refine Nat.pos_iff_ne_zero.mp ?_
    exact Nat.choose_pos (by omega)

  have h_alpha_fiber : ∀ i : Fin n,
      conditionalExpectation (indicator U) i =
        (∑ F : Slice n (r - 1),
          if i ∉ (F : Finset _) ∧ fiberRank F i < fiberCount hr_pos U F
          then (1 : ℝ) else 0) / (Nat.choose (n - 1) (r - 1) : ℝ) := by
    intro i
    unfold conditionalExpectation avgOn
    have h_card : ((Finset.univ : Finset (Slice n r)).filter (fun S => i ∈ S.1)).card =
        Nat.choose (n - 1) (r - 1) := card_slices_containing (by omega) i
    rw [h_card]
    simp [h_card_fiber]


    -- The `r`-sets containing `i` correspond to the `(r - 1)`-sets `F` with `i ∉ F`, via
    -- `S ↦ S \ {i}`; for left-compressed `U`, `F ∪ {i} ∈ U` iff `rank_F(i) < T(F)`.


    trans (∑ F ∈ Finset.univ.filter (fun F : Slice n (r-1) =>
        i ∉ F.1 ∧ fiberRank F i < fiberCount hr_pos U F), (1 : ℝ))
    · have h_lhs : (Finset.univ.filter (fun S : Slice n r => i ∈ S.1)).sum (indicator U) =
          (Finset.univ.filter (fun S : Slice n r => i ∈ S.1 ∧ S ∈ U)).card := by
        calc (Finset.univ.filter (fun S : Slice n r => i ∈ S.1)).sum (indicator U)
            = (Finset.univ.filter (fun S : Slice n r => i ∈ S.1)).sum (fun S => if S ∈ U then 1 else 0) := by
              apply Finset.sum_congr rfl
              intro S _
              exact indicator_apply U S
          _ = ∑ S ∈ Finset.univ.filter (fun S : Slice n r => i ∈ S.1 ∧ S ∈ U), (1 : ℝ) := by
              rw [Finset.sum_ite]
              simp only [Finset.sum_const_zero, add_zero]
              congr 1
              ext S
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          _ = (Finset.univ.filter (fun S : Slice n r => i ∈ S.1 ∧ S ∈ U)).card := by
              rw [← Finset.sum_boole]
              simp
      rw [h_lhs]

      have h_rhs : (∑ F ∈ Finset.univ.filter (fun F : Slice n (r-1) =>
          i ∉ F.1 ∧ fiberRank F i < fiberCount hr_pos U F), (1 : ℝ)) =
          (Finset.univ.filter (fun F : Slice n (r-1) =>
          i ∉ F.1 ∧ fiberRank F i < fiberCount hr_pos U F)).card := by
        rw [← Finset.sum_boole]
        norm_cast
        simp
      rw [h_rhs]
      norm_cast

      apply Finset.card_bij (fun S hS => ⟨S.1.erase i, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        have hi : i ∈ S.1 := hS.1
        have := S.property
        rw [Finset.card_erase_of_mem hi]
        omega⟩)

      -- Maps into the target
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
        obtain ⟨hi_in_S, hS_in_U⟩ := hS
        have h_card : (S.1.erase i).card = r - 1 := by
          rw [Finset.card_erase_of_mem hi_in_S, S.property]
        let F : Slice n (r - 1) := ⟨S.1.erase i, h_card⟩
        have h_notin : i ∉ F.1 := Finset.notMem_erase i S.1
        constructor
        · exact h_notin
        · have h_eq : S = fiberMember hr_pos F i h_notin := by
            apply Subtype.ext
            simp only [fiberMember, F]
            exact (Finset.insert_erase hi_in_S).symm
          rw [h_eq] at hS_in_U
          exact (leftCompressed_threshold_characterization hr_pos U hLC F i h_notin).mp hS_in_U

      -- Injective
      · intro S₁ hS₁ S₂ hS₂ h_eq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
        apply Subtype.ext
        have hi₁ : i ∈ S₁.1 := hS₁.1
        have hi₂ : i ∈ S₂.1 := hS₂.1
        ext x
        by_cases hx : x = i
        · subst hx; simp [hi₁, hi₂]
        · have h_eq_val : (S₁.1.erase i : Finset (Fin n)) = S₂.1.erase i := by
            have := congrArg Subtype.val h_eq; simpa using this
          have : x ∈ S₁.1.erase i ↔ x ∈ S₂.1.erase i := by rw [h_eq_val]
          simp only [Finset.mem_erase] at this; tauto

      -- Surjective
      · intro F hF
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF
        obtain ⟨h_notin, h_rank⟩ := hF
        let S : Slice n r := fiberMember hr_pos F i h_notin
        have hi_in_S : i ∈ S.1 := Finset.mem_insert_self i F.1
        have hS_in_U : S ∈ U :=
          (leftCompressed_threshold_characterization hr_pos U hLC F i h_notin).mpr h_rank
        use S
        refine ⟨?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hi_in_S, hS_in_U⟩
        · apply Subtype.ext
          simp only [S, fiberMember]
          exact Finset.erase_insert h_notin

    · rw [Finset.sum_const, nsmul_eq_mul, mul_one]

  -- Square and sum: `∑ᵢ αᵢ² = (1/C²) ∑ᵢ ∑_{F₁,F₂} 1[i below T(F₁)] · 1[i below T(F₂)]`.

  have h_sum_sq : ∑ i : Fin n, (conditionalExpectation (indicator U) i) ^ 2 =
      ∑ i : Fin n, ((∑ F : Slice n (r - 1),
        if i ∉ (F : Finset _) ∧ fiberRank F i < fiberCount hr_pos U F
        then (1 : ℝ) else 0) / (Nat.choose (n - 1) (r - 1) : ℝ)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [h_alpha_fiber i]

  have h_C_sq_ne_zero : ((Nat.choose (n - 1) (r - 1) : ℝ) ^ 2) ≠ 0 := by
    apply pow_ne_zero
    simp [Nat.cast_eq_zero]
    exact h_card_fiber

  -- The coefficients: `A'` and `B'` are the values forced by `C_full · n · A = -1/(N(N-1))` and
  -- `C_full · n · B = 1/N` with `A = A' · C(n, r-1) / C²`, `B = B' · C(n, r-1) / C²`.
  let N := n - r + 1
  let C := Nat.choose (n - 1) (r - 1)
  let C_n_r1 := Nat.choose n (r - 1)

  let A' := -(C : ℝ)^2 * ((n - r : ℕ) : ℝ)^2 / ((C_n_r1 : ℝ) * ((n - 1 : ℕ) : ℝ) * (N : ℝ) * ((N - 1 : ℕ) : ℝ))

  let B' := (C : ℝ)^2 * ((n - r : ℕ) : ℝ)^2 / ((C_n_r1 : ℝ) * ((n - 1 : ℕ) : ℝ) * (N : ℝ))

  let sum_T_sq := sumThresholdSq hr_pos U
  let sum_T := sumThreshold hr_pos U

  let off_diagonal := ∑ F₁ : Slice n (r - 1), ∑ F₂ ∈ (Finset.univ : Finset (Slice n (r - 1))).filter (fun F₂ => F₁ ≠ F₂),
      ∑ i : Fin n,
      (if isInBothThresholds hr_pos U F₁ F₂ i then (1 : ℝ) else 0)

  -- The residual `D'` is chosen so that `∑T + off_diagonal = A' ∑T² + B' ∑T + D'`.
  let D' := (1 - B') * sum_T + off_diagonal - A' * sum_T_sq

  have h_numerator : ∑ i : Fin n, (∑ F : Slice n (r - 1),
        if i ∉ (F : Finset _) ∧ fiberRank F i < fiberCount hr_pos U F
        then (1 : ℝ) else 0) ^ 2 =
      A' * sum_T_sq + B' * sum_T + D' := by
    -- Expand the square, swap the sums over `i` and `(F₁, F₂)`, and split the fiber pairs into
    -- the diagonal `F₁ = F₂` (which gives `∑ T`) and the off-diagonal sum.

    have h_expand : ∀ i : Fin n,
        (∑ F : Slice n (r - 1),
          if i ∉ (F : Finset _) ∧ fiberRank F i < fiberCount hr_pos U F
          then (1 : ℝ) else 0) ^ 2 =
        ∑ F₁ : Slice n (r - 1), ∑ F₂ : Slice n (r - 1),
          (if i ∉ (F₁ : Finset _) ∧ fiberRank F₁ i < fiberCount hr_pos U F₁
           then (1 : ℝ) else 0) *
          (if i ∉ (F₂ : Finset _) ∧ fiberRank F₂ i < fiberCount hr_pos U F₂
           then (1 : ℝ) else 0) := by
      intro i
      rw [sq]
      rw [Finset.sum_mul_sum]

    have h_swap : ∑ i : Fin n, (∑ F : Slice n (r - 1),
          if i ∉ (F : Finset _) ∧ fiberRank F i < fiberCount hr_pos U F
          then (1 : ℝ) else 0) ^ 2 =
        ∑ F₁ : Slice n (r - 1), ∑ F₂ : Slice n (r - 1), ∑ i : Fin n,
          (if i ∉ (F₁ : Finset _) ∧ fiberRank F₁ i < fiberCount hr_pos U F₁
           then (1 : ℝ) else 0) *
          (if i ∉ (F₂ : Finset _) ∧ fiberRank F₂ i < fiberCount hr_pos U F₂
           then (1 : ℝ) else 0) := by
      conv_lhs => arg 2; intro i; rw [h_expand i]
      rw [Finset.sum_comm]
      congr 1
      ext F₁
      rw [Finset.sum_comm]

    rw [h_swap]





    have h_indicator_prod : ∀ (i : Fin n) (F₁ F₂ : Slice n (r - 1)),
        (if isInThreshold hr_pos U F₁ i then (1 : ℝ) else 0) *
        (if isInThreshold hr_pos U F₂ i then (1 : ℝ) else 0) =
        if isInBothThresholds hr_pos U F₁ F₂ i then (1 : ℝ) else 0 := by
      intro i F₁ F₂
      by_cases h1 : isInThreshold hr_pos U F₁ i
      · by_cases h2 : isInThreshold hr_pos U F₂ i
        · rw [ite_eq_left h1, ite_eq_left h2]
          have : isInBothThresholds hr_pos U F₁ F₂ i := ⟨h1, h2⟩
          rw [ite_eq_left this]
          norm_num
        · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right]
          · norm_num
          · intro h
            exact h2 h.2
      · rw [ite_eq_right h1, zero_mul, ite_eq_right]
        intro h
        exact h1 h.1

    have h_swap' : ∑ F₁ : Slice n (r - 1), ∑ F₂ : Slice n (r - 1), ∑ i : Fin n,
          (if isInThreshold hr_pos U F₁ i then (1 : ℝ) else 0) *
          (if isInThreshold hr_pos U F₂ i then (1 : ℝ) else 0) =
        ∑ F₁ : Slice n (r - 1), ∑ F₂ : Slice n (r - 1), ∑ i : Fin n,
          if isInBothThresholds hr_pos U F₁ F₂ i then (1 : ℝ) else 0 := by
      congr 1; ext F₁; congr 1; ext F₂; congr 1; ext i
      exact h_indicator_prod i F₁ F₂

    -- For each fiber `F`, exactly `T(F)` coordinates `i ∉ F` have `rank_F(i) < T(F)`: by
    -- `leftCompressed_threshold_characterization` they are the `x` with `F ∪ {x} ∈ U`.
    have h_count_eq_threshold : ∀ F : Slice n (r - 1),
        (∑ i : Fin n,
          if i ∉ (F : Finset _) ∧ fiberRank F i < fiberCount hr_pos U F
          then (1 : ℝ) else 0) = (fiberCount hr_pos U F : ℝ) := by
      intro F
      have h_sum_to_card : (∑ i : Fin n,
          if i ∉ (F : Finset _) ∧ fiberRank F i < fiberCount hr_pos U F
          then (1 : ℝ) else 0) =
          (((Finset.univ : Finset (Fin n)).filter
            (fun i => i ∉ (F : Finset _) ∧ fiberRank F i < fiberCount hr_pos U F)).card : ℝ) := by
        simp only [Finset.sum_boole]
      rw [h_sum_to_card]



      have h_filter_eq : ((Finset.univ : Finset (Fin n)).filter
          (fun i => i ∉ (F : Finset _) ∧ fiberRank F i < fiberCount hr_pos U F)).card =
          ((fiberChoices F).attach.filter
            (fun x => fiberMember hr_pos F x.1 (mem_fiberChoices.mp x.2) ∈ U)).card := by

        have h_sets_eq : ((Finset.univ : Finset (Fin n)).filter
            (fun i => i ∉ (F : Finset _) ∧ fiberRank F i < fiberCount hr_pos U F)) =
            (((fiberChoices F).attach.filter
              (fun x => fiberMember hr_pos F x.1 (mem_fiberChoices.mp x.2) ∈ U)).map
              ⟨fun x => x.1, fun x y h => Subtype.ext h⟩) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                     Finset.mem_attach]
          constructor
          · intro ⟨hi_notF, hi_rank⟩
            refine ⟨⟨i, mem_fiberChoices.mpr hi_notF⟩, ?_, rfl⟩
            simp only
            exact (leftCompressed_threshold_characterization hr_pos U hLC F i hi_notF).mpr hi_rank
          · intro ⟨x, hx_filter, hx_eq⟩
            subst hx_eq
            constructor
            · exact mem_fiberChoices.mp x.2
            · exact (leftCompressed_threshold_characterization hr_pos U hLC F x.1 (mem_fiberChoices.mp x.2)).mp hx_filter

        rw [h_sets_eq, Finset.card_map]

      rw [h_filter_eq]

      unfold fiberCount
      rfl


    have h_sum_eq_T : ∀ F : Slice n (r - 1),
        (∑ i : Fin n, if i ∉ (F : Finset _) ∧ fiberRank F i < fiberCount hr_pos U F
          then (1 : ℝ) else 0) = (fiberCount hr_pos U F : ℝ) := by
      intro F
      exact h_count_eq_threshold F

    have h_swap_with_T : ∑ i : Fin n, (∑ F : Slice n (r - 1),
          if i ∉ (F : Finset _) ∧ fiberRank F i < fiberCount hr_pos U F
          then (1 : ℝ) else 0) ^ 2 =
        ∑ F₁ : Slice n (r - 1), ∑ F₂ : Slice n (r - 1),
          (∑ i : Fin n,
            (if i ∉ (F₁ : Finset _) ∧ fiberRank F₁ i < fiberCount hr_pos U F₁
             then (1 : ℝ) else 0) *
            (if i ∉ (F₂ : Finset _) ∧ fiberRank F₂ i < fiberCount hr_pos U F₂
             then (1 : ℝ) else 0)) := by
      exact h_swap

    -- Separate the diagonal `F₁ = F₂` from the off-diagonal pairs.

    have h_diag_offdiag :
        ∑ F₁ : Slice n (r - 1), ∑ F₂ : Slice n (r - 1), ∑ i : Fin n,
          (if isInBothThresholds hr_pos U F₁ F₂ i then (1 : ℝ) else 0) =
        (∑ F : Slice n (r - 1), ∑ i : Fin n,
          (if isInThreshold hr_pos U F i then (1 : ℝ) else 0)) +
        (∑ F₁ : Slice n (r - 1), ∑ F₂ ∈ (Finset.univ : Finset (Slice n (r - 1))).filter (fun F₂ => F₁ ≠ F₂),
          ∑ i : Fin n,
          (if isInBothThresholds hr_pos U F₁ F₂ i then (1 : ℝ) else 0)) := by
      conv_lhs =>
        arg 2; ext F₁
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Slice n (r - 1)))
             (fun F₂ => F₂ = F₁)]
      simp only [Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro F₁ _
        have h_singleton : (Finset.univ.filter fun F₂ => F₂ = F₁) = {F₁} := by
          ext F₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [h_singleton, Finset.sum_singleton]
        congr 1
        ext i
        by_cases h : isInThreshold hr_pos U F₁ i
        · simp only [ite_eq_left h]
          apply ite_eq_left
          exact ⟨h, h⟩
        · simp only [ite_eq_right h]
          apply ite_eq_right
          intro ⟨h1, _⟩
          exact h h1
      · apply Finset.sum_congr rfl
        intro F₁ _
        have h_ne_filter : (Finset.univ.filter fun F₂ => ¬F₂ = F₁) =
                           (Finset.univ.filter fun F₂ => F₁ ≠ F₂) := by
          ext F₂; simp [ne_comm]
        rw [h_ne_filter]

    -- The diagonal sums to `∑ T`.
    have h_diagonal_eq :
        (∑ F : Slice n (r - 1), ∑ i : Fin n,
          (if isInThreshold hr_pos U F i then (1 : ℝ) else 0)) =
        ∑ F : Slice n (r - 1), (fiberCount hr_pos U F : ℝ) := by
      apply Finset.sum_congr rfl
      intro F _
      simp only [← isInThreshold_eq]
      exact h_count_eq_threshold F




    change (∑ F₁ : Slice n (r - 1), ∑ F₂ : Slice n (r - 1), ∑ i : Fin n,
        (if isInThreshold hr_pos U F₁ i then (1 : ℝ) else 0) *
        if isInThreshold hr_pos U F₂ i then 1 else 0) = A' * sum_T_sq + B' * sum_T + D'
    rw [h_swap']
    rw [h_diag_offdiag, h_diagonal_eq]
    unfold B' D' off_diagonal sum_T_sq sum_T
    simp only [sumThreshold, sumThresholdSq]
    ring


  -- Normalize: `avg` divides by `C(n, r-1)`, the number of `(r - 1)`-sets, so
  -- `A = A' · C(n, r-1) / C²`, `B = B' · C(n, r-1) / C²`, `D = D' / C²`.
  have h_card_slices : Fintype.card (Slice n (r - 1)) = Nat.choose n (r - 1) := by
    exact Slice.card

  have h_avg_T_sq : avg (fun F : Slice n (r - 1) => (fiberCount hr_pos U F : ℝ) ^ 2) =
      (∑ F : Slice n (r - 1), (fiberCount hr_pos U F : ℝ) ^ 2) /
        (Nat.choose n (r - 1) : ℝ) := by
    unfold avg
    rw [h_card_slices]

  have h_avg_T : avgThreshold hr_pos U =
      (∑ F : Slice n (r - 1), (fiberCount hr_pos U F : ℝ)) /
        (Nat.choose n (r - 1) : ℝ) := by
    unfold avgThreshold
    simp only [sumThreshold]
    rw [h_card_slices]


  have h_choose_n_r1_ne_zero : (Nat.choose n (r - 1) : ℝ) ≠ 0 := by
    simp [Nat.cast_eq_zero]
    refine Nat.pos_iff_ne_zero.mp ?_
    exact Nat.choose_pos (by omega)

  let A_final := (A' * (Nat.choose n (r - 1) : ℝ)) / ((Nat.choose (n - 1) (r - 1) : ℝ) ^ 2)
  let B_final := (B' * (Nat.choose n (r - 1) : ℝ)) / ((Nat.choose (n - 1) (r - 1) : ℝ) ^ 2)
  let D_final := D' / ((Nat.choose (n - 1) (r - 1) : ℝ) ^ 2)

  have h_satisfies_identity :
      ∀ (hr_pos' : 0 < r),
        ∑ i : Fin n, (conditionalExpectation (indicator U) i) ^ 2 =
          A_final * avgThresholdSq hr_pos' U +
          B_final * avgThreshold hr_pos' U +
          D_final := by
    intro hr_pos'
    show ∑ i : Fin n, (conditionalExpectation (indicator U) i) ^ 2 =
      A_final * avgThresholdSq hr_pos' U +
      B_final * avgThreshold hr_pos' U +
      D_final
    have h_threshold_indep : ∀ F, fiberCount hr_pos U F = fiberCount hr_pos' U F := by
      intro F
      rfl
    have h_avgT_indep : avgThreshold hr_pos U = avgThreshold hr_pos' U := rfl
    have h_avgTsq_indep : avgThresholdSq hr_pos U = avgThresholdSq hr_pos' U := rfl
    rw [← h_avgT_indep, ← h_avgTsq_indep]
    rw [h_sum_sq]
    simp only [div_pow, ← Finset.sum_div]
    simp only [avgThreshold, avgThresholdSq, sumThreshold]
    rw [h_card_slices, h_avg_T_sq]
    unfold A_final B_final D_final
    conv_lhs => arg 1; rw [h_numerator]
    simp only [sum_T_sq, sum_T, sumThreshold, sumThresholdSq]
    field_simp [h_C_sq_ne_zero, h_card_fiber, h_choose_n_r1_ne_zero]

  use A_final, B_final, D_final
  constructor
  · exact h_satisfies_identity hr_pos
  constructor
  · rfl
  constructor
  · rfl
  · rfl

end
end Slice
