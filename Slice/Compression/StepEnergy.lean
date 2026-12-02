import Slice.Walk
import Slice.Compression.Step
import Slice.Fiber.Count
import Slice.Compression.FiberBasePartner
import Slice.Compression.StepMean
import Slice.Compression.FiberCountFixedBase
import Slice.Compression.FiberCountPairSum
import Slice.Fiber.EdgeSumIndicator

/-!
# Compression does not increase energy

A single `(i,j)`-compression step does not increase the energy (`compressStep_energy_le`) or the
boundary edge sum (`boundary_le_compress`) of an indicator, and preserves its mean
(`compressStep_mean_energy`). The proof works fiber by fiber: fixed fibers keep their counts,
and moving pairs of fibers are handled by concavity of `s ↦ s(N-s)`.
-/

namespace Slice

/-- If `2a ≤ 2b` then `a ≤ b`. -/
lemma le_of_two_mul_le {a b : ℝ} (h : 2 * a ≤ 2 * b) : a ≤ b := by linarith

/-- For `F : Slice n (m - 1)`, `m - 1 ≤ n`. -/
lemma slice_card_le (F : Slice n (m - 1)) : m - 1 ≤ n := by
  have eq : F.val.card = m - 1 := F.2
  have sub : F.val ⊆ Finset.univ := Finset.subset_univ _
  have le : F.val.card ≤ Finset.card (@Finset.univ (Fin n) _) := Finset.card_le_card sub
  rw [eq] at le
  simp only [Finset.card_fin] at le
  exact le

/-- For `0 < m` and `F : Slice n (m - 1)`, `n - (m - 1) = n + 1 - m` in `ℕ` and `m ≤ n + 1`. -/
lemma cast_sub_fiber_card (hm : 0 < m) (F : Slice n (m - 1)) :
    (n - (m - 1) : ℕ) = (n + 1 - m : ℕ) ∧ m ≤ n + 1 := by
  have h2 : m - 1 ≤ n := slice_card_le F
  constructor
  · omega
  · omega

/-- For `0 < m < n`, the denominator `2 |Slice n m| m (n - m)` of the fiber formula for the energy
is positive (`energy_denom_pos` times `2`). -/
lemma energy_denom_pos_with_two (hm : 0 < m) (hmn : m < n) :
    (0 : ℝ) < 2 * (Fintype.card (Slice n m)) * (m * (n - m)) := by
  have hcore := energy_denom_pos hm hmn
  calc (0 : ℝ) < 2 * ((Fintype.card (Slice n m) : ℝ) * m * (n - m)) :=
      mul_pos (by norm_num : (0 : ℝ) < 2) hcore
    _ = 2 * (Fintype.card (Slice n m)) * (m * (n - m)) := by ring

/-- Twice the sum of `g` over the bases moved by `fiberBasePartner i j hij` equals the sum over
the moved bases `F` of `g F + g F'`, where `F' = fiberBasePartner i j hij F`. -/
lemma sum_involution_double (i j : Fin n) (hij : i < j) (g : Slice n (m - 1) → ℝ) :
    2 * (∑ F : Slice n (m - 1), if fiberBasePartner i j hij F ≠ F then g F else 0)
    =
    (∑ F : Slice n (m - 1), if fiberBasePartner i j hij F ≠ F
      then g F + g (fiberBasePartner i j hij F) else 0) := by
  have invol := fiberBasePartner_involutive (n:=n) (m:=m) i j hij
  rw [Finset.mul_sum]
  simp_rw [mul_ite, mul_zero]
  have reindex : (∑ F : Slice n (m - 1), if fiberBasePartner i j hij F ≠ F then g F else 0) =
                 (∑ F : Slice n (m - 1), if fiberBasePartner i j hij F ≠ F then g (fiberBasePartner i j hij F) else 0) := by
    apply Finset.sum_bij (fun F _ => fiberBasePartner i j hij F)
    · intro F hF; exact Finset.mem_univ _
    · intro F₁ hF₁ F₂ hF₂ hF₁₂
      calc F₁ = fiberBasePartner i j hij (fiberBasePartner i j hij F₁) := (invol F₁).symm
          _   = fiberBasePartner i j hij (fiberBasePartner i j hij F₂) := by rw [hF₁₂]
          _   = F₂ := invol F₂
    · intro F' hF'; use fiberBasePartner i j hij F', Finset.mem_univ _; exact invol F'
    · intro F hF
      by_cases h : fiberBasePartner i j hij F ≠ F
      · rw [ite_eq_left h]
        have h' : fiberBasePartner i j hij (fiberBasePartner i j hij F) ≠ fiberBasePartner i j hij F := by
          rw [invol F]; exact h.symm
        rw [ite_eq_left h', invol F]
      · rw [ite_eq_right h]; push Not at h; rw [h, ite_eq_right (not_not.mpr h)]
  conv_lhs => arg 2; ext F; rw [show ∀ x, (2 : ℝ) * x = x + x by intro; ring]
  calc ∑ F : Slice n (m - 1), (if fiberBasePartner i j hij F ≠ F then g F + g F else (0:ℝ))
      = (∑ F : Slice n (m - 1), if fiberBasePartner i j hij F ≠ F then g F else 0) +
        (∑ F : Slice n (m - 1), if fiberBasePartner i j hij F ≠ F then g F else 0) := by
          rw [← Finset.sum_add_distrib]; congr 1; ext F; split_ifs <;> ring
    _ = (∑ F : Slice n (m - 1), if fiberBasePartner i j hij F ≠ F then g F else 0) +
        (∑ F : Slice n (m - 1), if fiberBasePartner i j hij F ≠ F then g (fiberBasePartner i j hij F) else 0) := by
          rw [reindex]
    _ = ∑ F : Slice n (m - 1), (if fiberBasePartner i j hij F ≠ F then g F + g (fiberBasePartner i j hij F) else (0:ℝ)) := by
          rw [← Finset.sum_add_distrib]; congr 1; ext F; split_ifs <;> ring

/-- `sum_involution_double` applied to the fiber contributions `2 a (N - a)` of a family `V`, with
`a` its fiber count: twice the sum over moving bases equals the sum over moving bases `F` of the
contributions of `F` and its partner `F'`. -/
lemma double_sum_eq_paired (hm : 0 < m) (i j : Fin n) (hij : i < j)
    (V : Finset (Slice n m)) :
    2 * (∑ F : Slice n (m - 1),
      if fiberBasePartner i j hij F ≠ F
      then (2 : ℝ) * (fiberCount hm V F : ℝ) *
        ((Fintype.card (Fin n) - (m - 1) : ℝ) - (fiberCount hm V F : ℝ))
      else 0)
    =
    (∑ F : Slice n (m - 1),
      if fiberBasePartner i j hij F ≠ F
      then
        let F' := fiberBasePartner i j hij F
        let a := fiberCount hm V F
        let b := fiberCount hm V F'
        let N := Fintype.card (Fin n) - (m - 1)
        (2 : ℝ) * ((a : ℝ) * (N - a) + (b : ℝ) * (N - b))
      else 0) := by
  have := sum_involution_double i j hij (fun F => (2 : ℝ) * (fiberCount hm V F : ℝ) *
            ((Fintype.card (Fin n) - (m - 1) : ℝ) - (fiberCount hm V F : ℝ)))
  simp only [this]
  congr 1; ext F
  by_cases h : fiberBasePartner i j hij F ≠ F
  · simp only [ite_eq_left h, Fintype.card_fin]
    obtain ⟨h3, h4⟩ := cast_sub_fiber_card hm F
    simp only [h3, Nat.cast_sub h4, Nat.cast_add, Nat.cast_one]
    ring
  · simp only [ite_eq_right h]

set_option maxHeartbeats 1000000
/-- Energy is nonincreasing under a single `(i,j)`-compression step, for `0 < m < n`.

The proof partitions fiber bases into
- fixed bases, where the count is unchanged (`fiberCount_fixed_base`), and
- moving pairs `{F, F'}`, where `fiberCount_pair_quadsum_le` gives
  `a'(N-a') + b'(N-b') ≤ a(N-a) + b(N-b)`.

The hypotheses `0 < m < n` make the denominator of the fiber formula for the energy positive. -/
lemma compressStep_energy_le (hm : 0 < m) (hrn : m < n)
    (i j : Fin n) (hij : i < j) (U : Finset (Slice n m)) :
    energy
      (indicator (compressStep i j hij U))
    ≤
    energy (indicator U) := by
  classical

  -- Partition fibers into fixed and moving pairs
  have fixed_equal : ∀ (F : Slice n (m - 1)), fiberBasePartner i j hij F = F →
      (fiberCount hm (compressStep i j hij U) F : ℝ) *
        ((Fintype.card (Fin n) - (m - 1)) - fiberCount hm (compressStep i j hij U) F)
      = (fiberCount hm U F : ℝ) *
        ((Fintype.card (Fin n) - (m - 1)) - fiberCount hm U F) := by
    intro F hF
    -- For fixed fibers, counts are unchanged by fiberCount_fixed_base
    have : fiberCount hm (compressStep i j hij U) F = fiberCount hm U F :=
      fiberCount_fixed_base hm i j hij U F hF
    rw [this]

  -- For moving pairs, use fiberCount_pair_quadsum_le
  have moving_le : ∀ (F : Slice n (m - 1)), fiberBasePartner i j hij F ≠ F →
      let N := Fintype.card (Fin n) - (m - 1)
      let F' := fiberBasePartner i j hij F
      let a := fiberCount hm U F
      let b := fiberCount hm U F'
      let a' := fiberCount hm (compressStep i j hij U) F
      let b' := fiberCount hm (compressStep i j hij U) F'
      (a' : ℝ) * (N - a') + (b' : ℝ) * (N - b') ≤ (a : ℝ) * (N - a) + (b : ℝ) * (N - b) := by
    intro F hmove
    exact fiberCount_pair_quadsum_le hm i j hij U F hmove

  -- The two energies have the same positive denominator; compare the numerators.
  have denom_pos : (0 : ℝ) < (2 : ℝ) * (Fintype.card (Slice n m) : ℝ) * (m * (n - m) : ℝ) :=
    energy_denom_pos_with_two hm hrn

  -- Apply fiber formula to both energies
  have energy_U_formula :
      energy (indicator U) =
        (∑ F : Slice n (m - 1),
          (2 : ℝ) * (fiberCount hm U F : ℝ) *
            ((Fintype.card (Fin n) - (m - 1) : ℝ) - (fiberCount hm U F : ℝ))) /
        ((2 : ℝ) * (Fintype.card (Slice n m) : ℝ) * (m * (n - m) : ℝ)) := by
    unfold energy
    simp only [denom_pos.ne', ↓reduceIte]
    rw [edgeSum_indicator_via_fibers hm U]

  have energy_compressed_formula :
      energy (indicator (compressStep i j hij U)) =
        (∑ F : Slice n (m - 1),
          (2 : ℝ) * (fiberCount hm (compressStep i j hij U) F : ℝ) *
            ((Fintype.card (Fin n) - (m - 1) : ℝ) - (fiberCount hm (compressStep i j hij U) F : ℝ))) /
        ((2 : ℝ) * (Fintype.card (Slice n m) : ℝ) * (m * (n - m) : ℝ)) := by
    unfold energy
    simp only [denom_pos.ne', ↓reduceIte]
    rw [edgeSum_indicator_via_fibers hm (compressStep i j hij U)]

  rw [energy_compressed_formula, energy_U_formula]

  suffices numerator_le :
      (∑ F : Slice n (m - 1),
        (2 : ℝ) * (fiberCount hm (compressStep i j hij U) F : ℝ) *
          ((Fintype.card (Fin n) - (m - 1) : ℝ) - (fiberCount hm (compressStep i j hij U) F : ℝ)))
      ≤
      (∑ F : Slice n (m - 1),
        (2 : ℝ) * (fiberCount hm U F : ℝ) *
          ((Fintype.card (Fin n) - (m - 1) : ℝ) - (fiberCount hm U F : ℝ)))
    by exact div_le_div_of_nonneg_right numerator_le (le_of_lt denom_pos)

  -- Partition the sum into fixed fibers and moving pairs
  -- Key: fiberBasePartner is an involution, so moving fibers come in pairs
  have sum_decomp : ∀ (f : Slice n (m - 1) → ℝ),
      (∑ F : Slice n (m - 1), f F) =
        (∑ F : Slice n (m - 1), if fiberBasePartner i j hij F = F then f F else 0) +
        (∑ F : Slice n (m - 1), if fiberBasePartner i j hij F ≠ F then f F else 0) := by
    intro f
    rw [← Finset.sum_add_distrib]
    congr 1
    ext F
    by_cases h : fiberBasePartner i j hij F = F
    · simp [h]
    · simp [h]

  -- For moving pairs, we need to pair them up to avoid double-counting
  have moving_pairs_le :
      (∑ F : Slice n (m - 1),
        if fiberBasePartner i j hij F ≠ F
        then (2 : ℝ) * (fiberCount hm (compressStep i j hij U) F : ℝ) *
          ((Fintype.card (Fin n) - (m - 1) : ℝ) - (fiberCount hm (compressStep i j hij U) F : ℝ))
        else 0)
      ≤
      (∑ F : Slice n (m - 1),
        if fiberBasePartner i j hij F ≠ F
        then (2 : ℝ) * (fiberCount hm U F : ℝ) *
          ((Fintype.card (Fin n) - (m - 1) : ℝ) - (fiberCount hm U F : ℝ))
        else 0) := by
    have double_sum_eq_paired_compressed := double_sum_eq_paired hm i j hij (compressStep i j hij U)
    have double_sum_eq_paired_original := double_sum_eq_paired hm i j hij U

    have paired_le :
        (∑ F : Slice n (m - 1),
          if fiberBasePartner i j hij F ≠ F
          then
            let F' := fiberBasePartner i j hij F
            let a' := fiberCount hm (compressStep i j hij U) F
            let b' := fiberCount hm (compressStep i j hij U) F'
            let N := Fintype.card (Fin n) - (m - 1)
            (2 : ℝ) * ((a' : ℝ) * (N - a') + (b' : ℝ) * (N - b'))
          else 0)
        ≤
        (∑ F : Slice n (m - 1),
          if fiberBasePartner i j hij F ≠ F
          then
            let F' := fiberBasePartner i j hij F
            let a := fiberCount hm U F
            let b := fiberCount hm U F'
            let N := Fintype.card (Fin n) - (m - 1)
            (2 : ℝ) * ((a : ℝ) * (N - a) + (b : ℝ) * (N - b))
          else 0) := by
      refine Finset.sum_le_sum fun F _ => ?_
      by_cases h : fiberBasePartner i j hij F ≠ F
      · simp only [ite_eq_left h]
        -- `moving_le` gives the inequality for the pair; multiply it by `2`.
        have ineq := moving_le F h
        apply mul_le_mul_of_nonneg_left ineq
        norm_num
      · simp only [ite_eq_right h]
        rfl

    -- Combine: 2*LHS ≤ 2*RHS, so LHS ≤ RHS
    have double_ineq : 2 * (∑ F : Slice n (m - 1), if fiberBasePartner i j hij F ≠ F
            then (2 : ℝ) * (fiberCount hm (compressStep i j hij U) F : ℝ) *
              ((Fintype.card (Fin n) - (m - 1) : ℝ) - (fiberCount hm (compressStep i j hij U) F : ℝ))
            else 0)
         ≤ 2 * (∑ F : Slice n (m - 1), if fiberBasePartner i j hij F ≠ F
            then (2 : ℝ) * (fiberCount hm U F : ℝ) *
              ((Fintype.card (Fin n) - (m - 1) : ℝ) - (fiberCount hm U F : ℝ))
            else 0) := by
      calc 2 * _ = _ := double_sum_eq_paired_compressed
        _ ≤ _ := paired_le
        _ = 2 * _ := double_sum_eq_paired_original.symm
    exact le_of_two_mul_le double_ineq

  -- For fixed fibers, contributions are equal
  have fixed_equal_sum :
      (∑ F : Slice n (m - 1),
        if fiberBasePartner i j hij F = F
        then (2 : ℝ) * (fiberCount hm (compressStep i j hij U) F : ℝ) *
          ((Fintype.card (Fin n) - (m - 1) : ℝ) - (fiberCount hm (compressStep i j hij U) F : ℝ))
        else 0)
      =
      (∑ F : Slice n (m - 1),
        if fiberBasePartner i j hij F = F
        then (2 : ℝ) * (fiberCount hm U F : ℝ) *
          ((Fintype.card (Fin n) - (m - 1) : ℝ) - (fiberCount hm U F : ℝ))
        else 0) := by
    congr 1
    ext F
    by_cases h : fiberBasePartner i j hij F = F
    · simp [h]
      have := fixed_equal F h
      have card_eq : (Fintype.card (Fin n) : ℝ) = n := by simp
      rw [card_eq] at this
      calc (2 : ℝ) * ↑(fiberCount hm (compressStep i j hij U) F) * (↑n - (↑m - 1) - ↑(fiberCount hm (compressStep i j hij U) F))
          = 2 * (↑(fiberCount hm (compressStep i j hij U) F) * (↑n - (↑m - 1) - ↑(fiberCount hm (compressStep i j hij U) F))) := by ring
        _ = 2 * (↑(fiberCount hm U F) * (↑n - (↑m - 1) - ↑(fiberCount hm U F))) := by rw [this]
        _ = 2 * ↑(fiberCount hm U F) * (↑n - (↑m - 1) - ↑(fiberCount hm U F)) := by ring
    · simp [h]

  -- Combine to get the result
  calc (∑ F : Slice n (m - 1),
        (2 : ℝ) * (fiberCount hm (compressStep i j hij U) F : ℝ) *
          ((Fintype.card (Fin n) - (m - 1) : ℝ) - (fiberCount hm (compressStep i j hij U) F : ℝ)))
      = (∑ F : Slice n (m - 1),
          if fiberBasePartner i j hij F = F
          then (2 : ℝ) * (fiberCount hm (compressStep i j hij U) F : ℝ) *
            ((Fintype.card (Fin n) - (m - 1) : ℝ) - (fiberCount hm (compressStep i j hij U) F : ℝ))
          else 0) +
        (∑ F : Slice n (m - 1),
          if fiberBasePartner i j hij F ≠ F
          then (2 : ℝ) * (fiberCount hm (compressStep i j hij U) F : ℝ) *
            ((Fintype.card (Fin n) - (m - 1) : ℝ) - (fiberCount hm (compressStep i j hij U) F : ℝ))
          else 0) := sum_decomp _
    _ = (∑ F : Slice n (m - 1),
          if fiberBasePartner i j hij F = F
          then (2 : ℝ) * (fiberCount hm U F : ℝ) *
            ((Fintype.card (Fin n) - (m - 1) : ℝ) - (fiberCount hm U F : ℝ))
          else 0) +
        (∑ F : Slice n (m - 1),
          if fiberBasePartner i j hij F ≠ F
          then (2 : ℝ) * (fiberCount hm (compressStep i j hij U) F : ℝ) *
            ((Fintype.card (Fin n) - (m - 1) : ℝ) - (fiberCount hm (compressStep i j hij U) F : ℝ))
          else 0) := by rw [fixed_equal_sum]
    _ ≤ (∑ F : Slice n (m - 1),
          if fiberBasePartner i j hij F = F
          then (2 : ℝ) * (fiberCount hm U F : ℝ) *
            ((Fintype.card (Fin n) - (m - 1) : ℝ) - (fiberCount hm U F : ℝ))
          else 0) +
        (∑ F : Slice n (m - 1),
          if fiberBasePartner i j hij F ≠ F
          then (2 : ℝ) * (fiberCount hm U F : ℝ) *
            ((Fintype.card (Fin n) - (m - 1) : ℝ) - (fiberCount hm U F : ℝ))
          else 0) := add_le_add_right moving_pairs_le _
    _ = (∑ F : Slice n (m - 1),
        (2 : ℝ) * (fiberCount hm U F : ℝ) *
          ((Fintype.card (Fin n) - (m - 1) : ℝ) - (fiberCount hm U F : ℝ))) := (sum_decomp _).symm

set_option maxHeartbeats 700000
/-- The boundary edge sum is nonincreasing under `(i,j)`-compression.

This is a direct consequence of `compressStep_energy_le`, since `edgeSum` and
`energy` differ only by a positive constant factor (the normalization). -/
lemma boundary_le_compress (hm : 0 < m) (hrn : m < n) (i j : Fin n) (hij : i < j)
    (U : Finset (Slice n m)) :
    ((Finset.univ : Finset (Slice n m)).sum fun S =>
          ((transitions S).attach.sum fun ab =>
            if indicator
                (compressStep i j hij U) S ≠
                indicator
                  (compressStep i j hij U)
                  (step S ab.1.1 ab.1.2
                    ab.2)
            then (1 : ℝ) else 0))
      ≤
    ((Finset.univ : Finset (Slice n m)).sum fun S =>
          ((transitions S).attach.sum fun ab =>
            if indicator U S ≠
                indicator U
                  (step S ab.1.1 ab.1.2
                    ab.2)
            then (1 : ℝ) else 0)) := by
  classical
  -- Both sides are edgeSum formulas via indicator_sub_sq
  have lhs_eq :
      ((Finset.univ : Finset (Slice n m)).sum fun S =>
          ((transitions S).attach.sum fun ab =>
            if indicator (compressStep i j hij U) S ≠
                indicator (compressStep i j hij U)
                  (step S ab.1.1 ab.1.2 ab.2)
            then (1 : ℝ) else 0))
      = edgeSum (indicator (compressStep i j hij U)) := by
    unfold edgeSum
    refine Finset.sum_congr rfl ?_
    intro S hS
    refine Finset.sum_congr rfl ?_
    intro ab hab
    have hmem : (ab.1.1, ab.1.2) ∈ transitions S := by
      simp
    have := indicator_sub_sq (compressStep i j hij U) S
      (step S ab.1.1 ab.1.2 hmem)
    simpa using this.symm
  have rhs_eq :
      ((Finset.univ : Finset (Slice n m)).sum fun S =>
          ((transitions S).attach.sum fun ab =>
            if indicator U S ≠
                indicator U
                  (step S ab.1.1 ab.1.2 ab.2)
            then (1 : ℝ) else 0))
      = edgeSum (indicator U) := by
    unfold edgeSum
    refine Finset.sum_congr rfl ?_
    intro S hS
    refine Finset.sum_congr rfl ?_
    intro ab hab
    have hmem : (ab.1.1, ab.1.2) ∈ transitions S := by
      simp
    have := indicator_sub_sq U S
      (step S ab.1.1 ab.1.2 hmem)
    simpa using this.symm
  rw [lhs_eq, rhs_eq]
  -- edgeSum is nonincreasing: follows from energy being nonincreasing
  have denom_pos : (0 : ℝ) < (2 : ℝ) * (Fintype.card (Slice n m) : ℝ) * (m * (n - m) : ℝ) :=
    energy_denom_pos_with_two hm hrn
  have energy_ineq := compressStep_energy_le hm hrn i j hij U
  have denom_ne_zero : (2 : ℝ) * (Fintype.card (Slice n m) : ℝ) * (m * (n - m) : ℝ) ≠ 0 :=
    ne_of_gt denom_pos
  unfold energy at energy_ineq
  simp only [denom_ne_zero, ↓reduceIte] at energy_ineq
  -- From a/c ≤ b/c with c > 0, deduce a ≤ b
  have h := mul_le_mul_of_nonneg_right energy_ineq (le_of_lt denom_pos)
  rw [div_mul_cancel₀ _ denom_ne_zero, div_mul_cancel₀ _ denom_ne_zero] at h
  exact h

/-- Main compression theorem: a single `(i,j)`-compression step preserves mean
and makes energy nonincreasing.

Iterating compression steps therefore yields a left-compressed family with the same density and
no larger energy (see `exists_leftCompressed_with_energy_le`). -/
theorem compressStep_mean_energy (hm : 0 < m) (hrn : m < n)
    (i j : Fin n) (hij : i < j) (U : Finset (Slice n m)) :
    mean (indicator U) =
      mean
        (indicator (compressStep i j hij U))
    ∧
    energy
      (indicator (compressStep i j hij U))
    ≤
    energy (indicator U) := by
  exact ⟨compressStep_preserves_mean hm i j hij U,
         compressStep_energy_le hm hrn i j hij U⟩
end Slice
