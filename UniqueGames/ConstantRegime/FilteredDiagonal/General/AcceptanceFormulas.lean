import UniqueGames.ConstantRegime.FilteredDiagonal.General.AcceptanceObjects

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.General.AcceptanceFormulas

Closed-form verifier-side formulas for honest singleton-line acceptance.

This file rewrites the object-level honest acceptance probability from
`FilteredDiagonalGeneralAcceptanceObjects` into the affine form from
the filtered-diagonal route:

`1 / Q + (1 - 1 / Q) * s(y_i)`,

where `s(y_i)` is the zero-evaluation probability of the singleton line.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

theorem filteredDiagEdgeAcceptance_honest_eq_uniform_add_singletonZeroProb
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (μ : FilteredDiagAmbient q m r → NNReal)
    (hμ : ∑ b : FilteredDiagAmbient q m r, (μ b : ℝ) = 1)
    (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    filteredDiagEdgeAcceptance (q := q) (m := m) (r := r) (ℓ := ℓ) μ
        (filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) i)
        (filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) (σ i))
        σ
      =
    1 / (filteredDiagAnswerSize q ℓ : ℝ)
      +
    (1 - 1 / (filteredDiagAnswerSize q ℓ : ℝ))
      * filteredDiagSingletonZeroProb (q := q) (m := m) (r := r) μ i := by
  rw [filteredDiagEdgeAcceptance_honest_eq (q := q) (m := m) (r := r) (ℓ := ℓ) μ σ i]
  unfold filteredDiagSingletonZeroProb wavg
  calc
    ∑ b : FilteredDiagAmbient q m r,
        (μ b : ℝ)
          * (if b (filteredDiagDiagTuple (r := r) i) = 0 then (1 : ℝ) else 1 / (filteredDiagAnswerSize q ℓ : ℝ))
      =
    ∑ b : FilteredDiagAmbient q m r,
        (μ b : ℝ)
          * (1 / (filteredDiagAnswerSize q ℓ : ℝ)
            + (1 - 1 / (filteredDiagAnswerSize q ℓ : ℝ))
                * (if b (filteredDiagDiagTuple (r := r) i) = 0 then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl ?_
          intro b hb
          by_cases hzero : b (filteredDiagDiagTuple (r := r) i) = 0
          · simp [hzero]
          · simp [hzero]
    _ =
    ∑ b : FilteredDiagAmbient q m r,
        (μ b : ℝ) * (1 / (filteredDiagAnswerSize q ℓ : ℝ))
      +
    ∑ b : FilteredDiagAmbient q m r,
        (μ b : ℝ)
              * ((1 - 1 / (filteredDiagAnswerSize q ℓ : ℝ))
                  * (if b (filteredDiagDiagTuple (r := r) i) = 0 then (1 : ℝ) else 0)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl ?_
          intro b hb
          ring
    _ =
    1 / (filteredDiagAnswerSize q ℓ : ℝ)
      +
    (1 - 1 / (filteredDiagAnswerSize q ℓ : ℝ))
      * ∑ b : FilteredDiagAmbient q m r,
          (μ b : ℝ) * (if b (filteredDiagDiagTuple (r := r) i) = 0 then (1 : ℝ) else 0) := by
          rw [← Finset.sum_mul]
          rw [show
              (∑ b : FilteredDiagAmbient q m r,
                  (μ b : ℝ)
                    * ((1 - 1 / (filteredDiagAnswerSize q ℓ : ℝ))
                        * (if b (filteredDiagDiagTuple (r := r) i) = 0 then (1 : ℝ) else 0)))
                =
              (1 - 1 / (filteredDiagAnswerSize q ℓ : ℝ))
                * ∑ b : FilteredDiagAmbient q m r,
                    (μ b : ℝ)
                      * (if b (filteredDiagDiagTuple (r := r) i) = 0 then (1 : ℝ) else 0) by
            calc
              (∑ b : FilteredDiagAmbient q m r,
                  (μ b : ℝ)
                    * ((1 - 1 / (filteredDiagAnswerSize q ℓ : ℝ))
                        * (if b (filteredDiagDiagTuple (r := r) i) = 0 then (1 : ℝ) else 0)))
                  =
                ∑ b : FilteredDiagAmbient q m r,
                  (1 - 1 / (filteredDiagAnswerSize q ℓ : ℝ))
                    * ((μ b : ℝ)
                        * (if b (filteredDiagDiagTuple (r := r) i) = 0 then (1 : ℝ) else 0)) := by
                    refine Finset.sum_congr rfl ?_
                    intro b hb
                    ring
              _ =
                (1 - 1 / (filteredDiagAnswerSize q ℓ : ℝ))
                  * ∑ b : FilteredDiagAmbient q m r,
                      (μ b : ℝ)
                        * (if b (filteredDiagDiagTuple (r := r) i) = 0 then (1 : ℝ) else 0) := by
                    rw [Finset.mul_sum]]
          rw [hμ]
          ring

theorem filteredDiagEdgeAcceptance_honest_eq_completeness_of_singletonZeroProb
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (μ : FilteredDiagAmbient q m r → NNReal)
    (hμ : ∑ b : FilteredDiagAmbient q m r, (μ b : ℝ) = 1)
    (σ : Equiv.Perm (Fin m)) (i : Fin m)
    (hzero :
      filteredDiagSingletonZeroProb (q := q) (m := m) (r := r) μ i
        = filteredDiagHonestCoeff q (r + 2)) :
    filteredDiagEdgeAcceptance (q := q) (m := m) (r := r) (ℓ := ℓ) μ
        (filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) i)
        (filteredDiagHonestCodeword (q := q) (m := m) (r := r) (ℓ := ℓ) (σ i))
        σ
      =
    filteredDiagCompleteness q (r + 2) (filteredDiagAnswerSize q ℓ) := by
  rw [filteredDiagEdgeAcceptance_honest_eq_uniform_add_singletonZeroProb
    (q := q) (m := m) (r := r) (ℓ := ℓ) μ hμ σ i]
  rw [hzero]
  unfold filteredDiagCompleteness filteredDiagAnswerSize
  ring

end

end UniqueGames.ConstantRegime
