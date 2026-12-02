import Slice.EnergyUpper.Kr2.GroupByDegree
import Slice.IndicatorBounds

/-!
# Energy upper bound for indicators via the deficit

For `U ⊆ Slice n r` with `1 < r < n`, the energy of the indicator `1_U` is bounded by a constant
multiple of the total deficit `∑ᵢ (1 - αᵢ)`, where `αᵢ` is the conditional expectation of `1_U`
given `i ∈ S` (`energy_indicator_deficit_bound`).
-/

open Finset
namespace Slice
section
open Slice.UniqueTester
open Probability

open BigOperators Real Slice

variable {n r : ℕ} [DecidableEq (Fin n)]

/--
Energy upper bound for indicators via the deficit: for every `U ⊆ Slice n r` with `1 < r < n`,
`energy 1_U ≤ C_full · n · ∑ᵢ (1 - αᵢ)` with `C_full = (n - 1) / (n (n - r)²)` and `αᵢ` the
conditional expectation of `1_U` given `i ∈ S`.

The proof combines `energy 1_U ≤ 1 - μ` (boundary counting, `μ` the density of `U`),
`∑ᵢ (1 - αᵢ) = n (1 - μ)` and `C_full · n² ≥ 1`.
-/
lemma _root_.Slice.UniqueTester.energy_indicator_deficit_bound
    (hr : 1 < r) (hrn : r < n)
    (U : Finset (Slice n r)) :
    energy (indicator U) ≤
      ((n - 1 : ℝ) / ((n : ℝ) * (n - r : ℝ) ^ 2)) * n *
      (∑ i : Fin n, (1 - conditionalExpectation (indicator U) i)) := by
  let C_full := ((n - 1 : ℝ) / ((n : ℝ) * (n - r : ℝ) ^ 2))


  -- Outline: `energy 1_U ≤ 1 - μ` by boundary counting; `∑ᵢ (1 - αᵢ) = n (1 - μ)` by
  -- `profile_sum_threshold`; `C_full · n² ≥ 1`; hence `energy ≤ 1 - μ ≤ C_full · n² · (1 - μ)`.

  let μ := mean (indicator U)
  have hr' : 0 < r := by omega
  have hr_le_n : r ≤ n := le_of_lt hrn

  -- `∑ᵢ αᵢ = n μ`.
  have h_profile_sum : ∑ i : Fin n, conditionalExpectation (indicator U) i = n * μ :=
    profile_sum_threshold hr' hrn U

  -- `∑ᵢ (1 - αᵢ) = n (1 - μ)`.
  have h_deficit_sum : ∑ i : Fin n, (1 - conditionalExpectation (indicator U) i) = n * (1 - μ) := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    rw [h_profile_sum]
    ring

  -- `0 ≤ μ ≤ 1`.
  have h_card_pos : (0 : ℝ) < Fintype.card (Slice n r) :=
    Nat.cast_pos.mpr (card_slice_pos hr_le_n)

  have h_mean_bounds : 0 ≤ μ ∧ μ ≤ 1 := by
    constructor
    · unfold μ mean avg
      apply div_nonneg
      · simp only [sum_indicator]; exact Nat.cast_nonneg _
      · exact Nat.cast_nonneg _
    · unfold μ mean avg
      have h_sum_le : ∑ S : Slice n r, indicator U S ≤ Fintype.card (Slice n r) := by
        rw [sum_indicator]
        have : U.card ≤ Fintype.card (Slice n r) := Finset.card_le_card (by simp)
        exact_mod_cast this
      calc (∑ S : Slice n r, indicator U S) / (Fintype.card (Slice n r) : ℝ)
          ≤ (Fintype.card (Slice n r) : ℝ) / (Fintype.card (Slice n r) : ℝ) := by
            apply div_le_div_of_nonneg_right h_sum_le (le_of_lt h_card_pos)
        _ = 1 := div_self (ne_of_gt h_card_pos)

  have h_one_minus_mu_nonneg : 0 ≤ 1 - μ := by linarith [h_mean_bounds.2]

  -- `C_full · n² ≥ 1`, since `(n - r)² ≤ (n - 1)²`.
  have h_C_n_sq_ge_one : C_full * (n : ℝ) ^ 2 ≥ 1 := by
      have hn : 2 ≤ n := by omega
      have h_nr_pos : 0 < n - r := Nat.sub_pos_of_lt hrn
      have h_n_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega : 0 < n)

      have h_nr_cast : (n : ℝ) - (r : ℝ) = ((n - r : ℕ) : ℝ) := by rw [← Nat.cast_sub hr_le_n]
      have h_nr_real_pos : (0 : ℝ) < (n : ℝ) - (r : ℝ) := by
        rw [h_nr_cast]; exact Nat.cast_pos.mpr h_nr_pos
      have h_nr_sq_pos : (0 : ℝ) < ((n : ℝ) - (r : ℝ)) ^ 2 := sq_pos_of_pos h_nr_real_pos

      have h_expand : C_full * (n : ℝ) ^ 2 = ((n : ℝ) - 1) * (n : ℝ) / ((n : ℝ) - (r : ℝ)) ^ 2 := by
        unfold C_full
        field_simp [ne_of_gt h_n_pos, ne_of_gt h_nr_sq_pos]

      have h_nr_le : (n : ℝ) - (r : ℝ) ≤ (n : ℝ) - 1 := by
        have hr1 : (r : ℝ) ≥ 1 := by exact_mod_cast (by omega : r ≥ 1)
        linarith
      have h_n1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have hn2 : (n : ℝ) ≥ 2 := by exact_mod_cast (by omega : n ≥ 2)
        linarith
      have h_sq_le : ((n : ℝ) - (r : ℝ)) ^ 2 ≤ ((n : ℝ) - 1) ^ 2 := by
        apply sq_le_sq'
        · linarith [h_nr_real_pos]
        · exact h_nr_le
      have h_n1_sq_pos : (0 : ℝ) < ((n : ℝ) - 1) ^ 2 := sq_pos_of_pos h_n1_pos
      have h_num_nonneg : 0 ≤ ((n : ℝ) - 1) * (n : ℝ) :=
        mul_nonneg (le_of_lt h_n1_pos) (le_of_lt h_n_pos)

      calc C_full * (n : ℝ) ^ 2 = ((n : ℝ) - 1) * (n : ℝ) / ((n : ℝ) - (r : ℝ)) ^ 2 := h_expand
        _ ≥ ((n : ℝ) - 1) * (n : ℝ) / ((n : ℝ) - 1) ^ 2 := by
            rw [ge_iff_le]
            exact div_le_div_of_nonneg_left h_num_nonneg h_nr_sq_pos h_sq_le
        _ = (n : ℝ) / ((n : ℝ) - 1) := by
            field_simp [ne_of_gt h_n1_pos]
        _ ≥ 1 := by
            rw [ge_iff_le, ← sub_nonneg]
            field_simp [ne_of_gt h_n1_pos]
            linarith

  -- `energy 1_U ≤ 1 - μ`.
  have h_indicator_01 : ∀ S, indicator U S = 0 ∨ indicator U S = 1 :=
    indicator_eq_zero_or_one U

  -- `edgeSum 1_U` counts directed boundary edges, at most `2 |Uᶜ| r (n - r)` of them, so
  -- `energy = edgeSum / (2 |Ω| r (n - r)) ≤ |Uᶜ| / |Ω| = 1 - μ`.
  have h_energy_le_one_minus_mu : energy (indicator U) ≤ 1 - μ := by
    have h_denom_pos := energy_denom_pos hr' hrn
    have h_denom_ne : (2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ) ≠ 0 := by
      have : (2 : ℝ) * ((Fintype.card (Slice n r) : ℝ) * (r : ℝ) * (n - r : ℝ)) =
             (2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ) := by ring
      rw [← this]; exact ne_of_gt (mul_pos (by norm_num) h_denom_pos)
    rw [energy_eq_of_denom_ne_zero _ h_denom_ne]

    -- Each edge term is at most `1`, which settles the case `μ ≤ 1/2`.

    have h_01 : ∀ S, indicator U S = 0 ∨ indicator U S = 1 :=
      indicator_eq_zero_or_one U

    have h_edgeSum_basic : edgeSum (indicator U) ≤
        (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ) := by
      unfold edgeSum
      trans (Finset.univ : Finset (Slice n r)).sum fun S =>
          (transitions S).attach.sum fun _ => (1 : ℝ)
      · apply Finset.sum_le_sum
        intro S _
        apply Finset.sum_le_sum
        intro ab _
        have hmem : (↑ab : Fin n × Fin n) ∈ transitions S := ab.2
        rcases h_01 S with hS0 | hS1
        · rcases h_01 (step S ab.1.1 ab.1.2 hmem) with hT0 | hT1
          · simp [hS0, hT0]
          · simp [hS0, hT1]
        · rcases h_01 (step S ab.1.1 ab.1.2 hmem) with hT0 | hT1
          · simp [hS1, hT0]
          · simp [hS1, hT1]
      · simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_attach]
        conv_lhs => arg 2; ext S; rw [card_transitions]
        rw [Finset.sum_const, Finset.card_univ]
        simp only [nsmul_eq_mul]
        push_cast
        rw [Nat.cast_sub (le_of_lt hrn)]
        ring_nf
        rfl

    have h_r_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr'
    have h_nr_pos : (0 : ℝ) < (n : ℝ) - (r : ℝ) := by
      rw [← Nat.cast_sub (le_of_lt hrn)]
      exact Nat.cast_pos.mpr (Nat.sub_pos_of_lt hrn)
    have h_card_pos' : (0 : ℝ) < Fintype.card (Slice n r) :=
      Nat.cast_pos.mpr (card_slice_pos (le_of_lt hrn))
    have h_denom_pos' : 0 < (2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ) :=
      mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) h_card_pos') (mul_pos h_r_pos h_nr_pos)

    by_cases hmu_half : μ ≤ 1 / 2
    · -- Case `μ ≤ 1/2`: `energy ≤ 1/2 ≤ 1 - μ`.
      calc edgeSum (indicator U) / ((2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ))
          ≤ ((Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ)) /
            ((2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ)) := by
              apply div_le_div_of_nonneg_right h_edgeSum_basic
              exact le_of_lt h_denom_pos'
        _ = 1 / 2 := by field_simp
        _ ≤ 1 - μ := by linarith
    · -- Case `μ > 1/2`: `edgeSum ≤ 2 |Uᶜ| r (n - r)`.
      push Not at hmu_half



      have h_Uc_card : (Fintype.card (Slice n r) : ℝ) - U.card ≥ 0 := by
        have h_le : U.card ≤ Fintype.card (Slice n r) := Finset.card_le_univ U
        have h_cast : (U.card : ℝ) ≤ (Fintype.card (Slice n r) : ℝ) := by exact_mod_cast h_le
        linarith

      have h_Uc_card_eq : (Fintype.card (Slice n r) : ℝ) - U.card =
          (Fintype.card (Slice n r) : ℝ) * (1 - μ) := by
        simp only [μ]
        rw [mean_indicator]
        field_simp [ne_of_gt h_card_pos']



      -- Split `edgeSum 1_U` over `S ∈ U` and `S ∉ U`. Each `S ∉ U` has `r (n - r)` neighbours, so
      -- the edges entering `U` number at most `|Uᶜ| r (n - r)`; reversing edges, the edges leaving
      -- `U` are equally many.

      have h_indicator := edgeSum_indicator U

      have h_partition : (Finset.univ : Finset (Slice n r)) =
          U ∪ (Finset.univ \ U) := by
          ext S
          simp only [Finset.mem_union, Finset.mem_univ, Finset.mem_sdiff, true_and]
          constructor
          · intro _
            by_cases h : S ∈ U
            · left; exact h
            · right; exact h
          · intro _; trivial

      have h_split : edgeSum (indicator U) =
            ∑ S ∈ U,
              ∑ ab ∈ (transitions S).attach,
                (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2)
                 then 1 else 0) +
            ∑ S ∈ (Finset.univ \ U),
              ∑ ab ∈ (transitions S).attach,
                (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2)
                 then 1 else 0) := by
          calc edgeSum (indicator U)
              = ∑ S : Slice n r,
                  ∑ ab ∈ (transitions S).attach,
                    (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2)
                     then 1 else 0) := by rw [h_indicator]
              _ = ∑ S ∈ (Finset.univ : Finset (Slice n r)),
                  ∑ ab ∈ (transitions S).attach,
                    (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2)
                     then 1 else 0) := by simp
              _ = ∑ S ∈ U ∪ (Finset.univ \ U),
                  ∑ ab ∈ (transitions S).attach,
                    (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2)
                     then 1 else 0) := by rw [← h_partition]
              _ = ∑ S ∈ U,
                    ∑ ab ∈ (transitions S).attach,
                      (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2)
                       then 1 else 0) +
                  ∑ S ∈ (Finset.univ \ U),
                    ∑ ab ∈ (transitions S).attach,
                      (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2)
                       then 1 else 0) := by
                        rw [Finset.sum_union]
                        exact Finset.disjoint_sdiff

      -- Edges from `Uᶜ` into `U`.
      have h_out_bound : ∑ S ∈ (Finset.univ \ U),
            ∑ ab ∈ (transitions S).attach,
              (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2)
               then 1 else 0) ≤
            ((Fintype.card (Slice n r) : ℝ) - U.card) * (r * (n - r) : ℝ) := by
          have h_card_Uc : (Finset.univ \ U).card = Fintype.card (Slice n r) - U.card := by
            have h_sub : U ⊆ Finset.univ := Finset.subset_univ U
            have h_finite : U ∩ Finset.univ = U := Finset.inter_eq_left.mpr h_sub
            calc (Finset.univ \ U).card
                = (@Finset.univ (Slice n r) _).card - U.card := by
                  have : (Finset.univ \ U).card + U.card = (@Finset.univ (Slice n r) _).card := by
                    rw [← Finset.card_union_of_disjoint]
                    · simp [Finset.sdiff_union_of_subset h_sub]
                    · exact Finset.disjoint_sdiff.symm
                  omega
              _ = Fintype.card (Slice n r) - U.card := by rw [Finset.card_univ]

          calc ∑ S ∈ (Finset.univ \ U),
                ∑ ab ∈ (transitions S).attach,
                  (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2)
                   then 1 else 0)
              ≤ ∑ S ∈ (Finset.univ \ U), ((transitions S).card : ℝ) := by
                  apply Finset.sum_le_sum
                  intro S hS
                  trans (transitions S).attach.sum (fun _ => (1 : ℝ))
                  · apply Finset.sum_le_sum
                    intro ab _
                    by_cases h : indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2)
                    · simp [h]
                    · simp [h]
                  · simp only [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one]
                    exact le_refl _
            _ = ∑ S ∈ (Finset.univ \ U), ((r * (n - r)) : ℝ) := by
                  apply Finset.sum_congr rfl
                  intro S _
                  rw [card_transitions]
                  simp only [Nat.cast_mul]
                  congr 1
                  exact Nat.cast_sub hrn.le
            _ = ((Finset.univ \ U).card : ℝ) * ((r * (n - r)) : ℝ) := by
                  simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]
            _ = ((Fintype.card (Slice n r) : ℝ) - (U.card : ℝ)) * ((r * (n - r)) : ℝ) := by
                  rw [h_card_Uc]
                  have h_le : U.card ≤ Fintype.card (Slice n r) := by
                    calc U.card ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ U)
                      _ = Fintype.card (Slice n r) := Finset.card_univ
                  rw [Nat.cast_sub h_le]

      -- Edges from `U` into `Uᶜ`: as many as those entering `U`.
      have h_in_bound : ∑ S ∈ U,
            ∑ ab ∈ (transitions S).attach,
              (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2)
               then 1 else 0) ≤
            ((Fintype.card (Slice n r) : ℝ) - U.card) * (r * (n - r) : ℝ) := by



          calc ∑ S ∈ U,
                ∑ ab ∈ (transitions S).attach,
                  (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2)
                   then 1 else 0)
              ≤ ∑ S ∈ (Finset.univ \ U),
                ∑ ab ∈ (transitions S).attach,
                  (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2)
                   then 1 else 0) := by



                    -- Edge reversal matches the edges leaving `U` with those entering it.
                    suffices h_eq : (∑ S ∈ U,
                        ∑ ab ∈ (transitions S).attach,
                          (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2)
                           then (1 : ℝ) else 0)) =
                      ∑ S ∈ (Finset.univ \ U),
                        ∑ ab ∈ (transitions S).attach,
                          (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2)
                           then (1 : ℝ) else 0) by
                      exact le_of_eq h_eq

                    have h_U_simplified : (∑ S ∈ U,
                        ∑ ab ∈ (transitions S).attach,
                          (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2)
                           then (1 : ℝ) else 0)) =
                      ∑ S ∈ U,
                        ∑ ab ∈ (transitions S).attach,
                          (if step S ab.1.1 ab.1.2 ab.2 ∉ U then (1 : ℝ) else 0) := by
                      apply Finset.sum_congr rfl
                      intro S hS
                      apply Finset.sum_congr rfl
                      intro ab _
                      simp only [indicator]
                      by_cases hstep : step S ab.1.1 ab.1.2 ab.2 ∈ U
                      · simp [hS, hstep]
                      · simp [hS, hstep]

                    have h_Uc_simplified : (∑ S ∈ (Finset.univ \ U),
                        ∑ ab ∈ (transitions S).attach,
                          (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2)
                           then (1 : ℝ) else 0)) =
                      ∑ S ∈ (Finset.univ \ U),
                        ∑ ab ∈ (transitions S).attach,
                          (if step S ab.1.1 ab.1.2 ab.2 ∈ U then (1 : ℝ) else 0) := by
                      apply Finset.sum_congr rfl
                      intro S hS_mem
                      have hS : S ∉ U := by
                        exact Finset.mem_sdiff.mp hS_mem |>.2
                      apply Finset.sum_congr rfl
                      intro ab _
                      simp only [indicator]
                      by_cases hstep : step S ab.1.1 ab.1.2 ab.2 ∈ U
                      · simp [hS, hstep]
                      · simp [hS, hstep]

                    rw [h_U_simplified, h_Uc_simplified]


                    -- `step` inserts `b`, removes `a`, and `step (step S a b) b a = S`.
                    have step_in : ∀ (S : Slice n r) (a b : Fin n) (h : (a, b) ∈ transitions S),
                        b ∈ (step S a b h : Finset (Fin n)) := by
                      intro S a b h
                      unfold step Slice.swap
                      simp

                    have step_not_in : ∀ (S : Slice n r) (a b : Fin n) (h : (a, b) ∈ transitions S),
                        a ∉ (step S a b h : Finset (Fin n)) := by
                      intro S a b h
                      have hab := mem_transitions.mp h
                      unfold step Slice.swap
                      simp
                      intro heq
                      subst heq
                      exact hab.2 hab.1

                    have step_step_inv : ∀ (S : Slice n r) (a b : Fin n) (h : (a, b) ∈ transitions S),
                        let S' := step S a b h
                        ∃ (h' : (b, a) ∈ transitions S'),
                          step S' b a h' = S := by
                      intro S a b h
                      let S' := step S a b h
                      have hab := mem_transitions.mp h
                      have h' : (b, a) ∈ transitions S' := by
                        rw [mem_transitions]
                        exact ⟨step_in S a b h, step_not_in S a b h⟩
                      use h'
                      ext x
                      simp only [step, Slice.swap, Finset.mem_insert, Finset.mem_erase]
                      constructor
                      · intro hmem
                        cases hmem with
                        | inl heq => subst heq; exact hab.1
                        | inr h_and =>
                          obtain ⟨hxb, hmem2⟩ := h_and
                          cases hmem2 with
                          | inl heq => subst heq; exfalso; exact hxb rfl
                          | inr h_and2 =>
                            obtain ⟨_, hxS⟩ := h_and2
                            exact hxS
                      · intro hmem
                        by_cases hxa : x = a
                        · left; exact hxa
                        · right
                          constructor
                          · intro hxb; subst hxb; exact hab.2 hmem
                          · right; exact ⟨hxa, hmem⟩


                    -- `B_out`, `B_in`: the edges leaving and entering `U`.
                    let B_out := (U.sigma fun S => (transitions S).attach).filter
                      (fun x => step x.1 x.2.val.1 x.2.val.2 x.2.property ∉ U)
                    let B_in := ((Finset.univ \ U).sigma fun S => (transitions S).attach).filter
                      (fun x => step x.1 x.2.val.1 x.2.val.2 x.2.property ∈ U)

                    -- LHS = |B_out|
                    have h_lhs_eq : (∑ S ∈ U, ∑ ab ∈ (transitions S).attach,
                        if step S ab.1.1 ab.1.2 ab.2 ∉ U then (1 : ℝ) else 0) = B_out.card := by
                      simp only [B_out]
                      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_sigma]
                      push_cast
                      apply Finset.sum_congr rfl
                      intro S hS
                      apply Finset.sum_congr rfl
                      intro ab _
                      split_ifs with h <;> simp

                    -- RHS = |B_in|
                    have h_rhs_eq : (∑ S ∈ Finset.univ \ U, ∑ ab ∈ (transitions S).attach,
                        if step S ab.1.1 ab.1.2 ab.2 ∈ U then (1 : ℝ) else 0) = B_in.card := by
                      simp only [B_in]
                      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_sigma]
                      push_cast
                      apply Finset.sum_congr rfl
                      intro S hS
                      apply Finset.sum_congr rfl
                      intro ab _
                      split_ifs with h <;> simp

                    -- The reversal map is an involution by `step_step_inv`.
                    have h_card_eq : B_out.card = B_in.card := by
                      let f : ∀ x ∈ B_out, (i : Slice n r) × { ab // ab ∈ transitions i } :=
                        fun x _ =>
                          let S := x.1
                          let ab : Fin n × Fin n := x.2.val
                          let hab := x.2.property
                          let S' := step S ab.1 ab.2 hab
                          have hab' : (ab.2, ab.1) ∈ transitions S' := by
                            rw [mem_transitions]
                            exact ⟨step_in S ab.1 ab.2 hab, step_not_in S ab.1 ab.2 hab⟩
                          ⟨S', ⟨(ab.2, ab.1), hab'⟩⟩
                      let g : ∀ x ∈ B_in, (i : Slice n r) × { ab // ab ∈ transitions i } :=
                        fun x _ =>
                          let S := x.1
                          let ab : Fin n × Fin n := x.2.val
                          let hab := x.2.property
                          let S' := step S ab.1 ab.2 hab
                          have hab' : (ab.2, ab.1) ∈ transitions S' := by
                            rw [mem_transitions]
                            exact ⟨step_in S ab.1 ab.2 hab, step_not_in S ab.1 ab.2 hab⟩
                          ⟨S', ⟨(ab.2, ab.1), hab'⟩⟩
                      refine Finset.card_bij' f g ?_ ?_ ?_ ?_
                      · -- `f` maps `B_out` into `B_in`.
                        intro x hx
                        have hx' := Finset.mem_filter.mp hx
                        have hx_sigma := hx'.1
                        have hx_step_not_in_U := hx'.2
                        have hx_mem := Finset.mem_sigma.mp hx_sigma
                        obtain ⟨h_rev, hS_eq⟩ := step_step_inv x.1 x.2.val.1 x.2.val.2 x.2.property
                        rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_sdiff]
                        refine ⟨⟨⟨Finset.mem_univ _, hx_step_not_in_U⟩, Finset.mem_attach _ _⟩, ?_⟩
                        simp only [f]
                        rw [hS_eq]
                        exact hx_mem.1
                      · -- `g` maps `B_in` into `B_out`.
                        intro x hx
                        have hx' := Finset.mem_filter.mp hx
                        have hx_sigma := hx'.1
                        have hx_step_in_U := hx'.2
                        have hx_mem := Finset.mem_sigma.mp hx_sigma
                        have hx_sdiff := Finset.mem_sdiff.mp hx_mem.1
                        obtain ⟨h_rev, hS_eq⟩ := step_step_inv x.1 x.2.val.1 x.2.val.2 x.2.property
                        rw [Finset.mem_filter, Finset.mem_sigma]
                        refine ⟨⟨hx_step_in_U, Finset.mem_attach _ _⟩, ?_⟩
                        simp only [g]
                        rw [hS_eq]
                        exact hx_sdiff.2
                      · -- g ∘ f = id
                        intro x hx
                        obtain ⟨h_rev, hS_eq⟩ := step_step_inv x.1 x.2.val.1 x.2.val.2 x.2.property
                        simp only [f, g]
                        refine Sigma.ext hS_eq ?_
                        rw [Subtype.heq_iff_coe_eq]
                        · simp only [hS_eq]
                          intro; trivial
                      · -- f ∘ g = id
                        intro x hx
                        obtain ⟨h_rev, hS_eq⟩ := step_step_inv x.1 x.2.val.1 x.2.val.2 x.2.property
                        simp only [f, g]
                        refine Sigma.ext hS_eq ?_
                        rw [Subtype.heq_iff_coe_eq]
                        · simp only [hS_eq]
                          intro; trivial

                    rw [h_lhs_eq, h_rhs_eq, h_card_eq]
            _ ≤ ((Fintype.card (Slice n r) : ℝ) - U.card) * (r * (n - r) : ℝ) :=
                  h_out_bound

      -- Sum the two bounds.
      have h_edgeSum_bound : edgeSum (indicator U) ≤
            2 * ((Fintype.card (Slice n r) : ℝ) - U.card) * (r * (n - r) : ℝ) := by
          calc edgeSum (indicator U)
              = (∑ S ∈ U,
                  ∑ ab ∈ (transitions S).attach,
                    (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2)
                     then 1 else 0)) +
                (∑ S ∈ (Finset.univ \ U),
                  ∑ ab ∈ (transitions S).attach,
                      (if indicator U S ≠ indicator U (step S ab.1.1 ab.1.2 ab.2)
                       then 1 else 0)) := h_split
            _ ≤ ((Fintype.card (Slice n r) : ℝ) - U.card) * (r * (n - r) : ℝ) +
                ((Fintype.card (Slice n r) : ℝ) - U.card) * (r * (n - r) : ℝ) :=
                  add_le_add h_in_bound h_out_bound
            _ = 2 * ((Fintype.card (Slice n r) : ℝ) - U.card) * (r * (n - r) : ℝ) := by ring

      rw [h_Uc_card_eq] at h_edgeSum_bound

      calc edgeSum (indicator U) / ((2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ))
          ≤ (2 * ((Fintype.card (Slice n r) : ℝ) * (1 - μ)) * (r * (n - r) : ℝ)) /
            ((2 : ℝ) * (Fintype.card (Slice n r) : ℝ) * (r * (n - r) : ℝ)) := by
              apply div_le_div_of_nonneg_right h_edgeSum_bound
              exact le_of_lt h_denom_pos'
        _ = 1 - μ := by
              field_simp [ne_of_gt h_card_pos', ne_of_gt h_r_pos, ne_of_gt h_nr_pos]

  rw [h_deficit_sum]
  calc energy (indicator U)
      ≤ 1 - μ := h_energy_le_one_minus_mu
    _ ≤ C_full * (n : ℝ) ^ 2 * (1 - μ) := by
        calc 1 - μ = 1 * (1 - μ) := by ring
          _ ≤ (C_full * (n : ℝ) ^ 2) * (1 - μ) :=
              mul_le_mul_of_nonneg_right h_C_n_sq_ge_one h_one_minus_mu_nonneg
    _ = C_full * (n : ℝ) * ((n : ℝ) * (1 - μ)) := by ring
    _ = C_full * n * (n * (1 - μ)) := by simp

end
end Slice
