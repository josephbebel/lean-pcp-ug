import UniqueGames.ConstantRegime.FilteredDiagonal.Full.OneProofAcceptance
import UniqueGames.ConstantRegime.FilteredDiagonal.Full.RankOne
import UniqueGames.ConstantRegime.FilteredDiagonal.General.AugmentedCoeffMass
import UniqueGames.ConstantRegime.FilteredDiagonal.General.Verifier
import UniqueGames.ConstantRegime.FilteredDiagonal.Fourier.Spectrum

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Actual.ToCoeffAcceptance

A reduction from actual one-proof Fourier expansions to coefficient-space acceptance.

This isolates the remaining structural gap in the filtered-diagonal route: if one can show that
nonconstant full Fourier mass is supported on rank-one codebook frequencies and that the verifier
edge coefficient on those frequencies agrees with the filtered-diagonal support-size coefficient,
then the concrete one-proof acceptance is exactly the coefficient-space acceptance of the normalized
augmented profile.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

/-- Full joint mass is supported on rank-one codebook frequencies at nonzero answer frequencies. -/
def filteredDiagRankOneCodebookSupport
    {q m r ℓ : ℕ} [NeZero q] : Prop :=
  ∀ (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    (α : FilteredDiagAnswer q ℓ) (β : FilteredDiagQueryFrequency q m r ℓ),
    α ≠ 0 →
    filteredDiagFullJointMass (q := q) (m := m) (r := r) (ℓ := ℓ) F α β ≠ 0 →
      ∃ c : Fin m → ZMod q,
        β = filteredDiagQueryCharCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) α
          (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c)

lemma filteredDiagQueryCharCoeff_injective_of_nonzero_answer
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    {α : FilteredDiagAnswer q ℓ} (hα : α ≠ 0)
    {y y' : FilteredDiagAmbient q m r} :
    filteredDiagQueryCharCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) α y
      =
    filteredDiagQueryCharCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) α y'
      → y = y' := by
  intro h
  have hα' : ∃ j : Fin ℓ, α j ≠ 0 := by
    by_contra hzero
    apply hα
    funext j
    by_contra hj
    exact hzero ⟨j, hj⟩
  rcases hα' with ⟨j0, hj0⟩
  funext z
  have hz := congrArg (fun f => f (z, j0)) h
  change y z * α j0 = y' z * α j0 at hz
  exact (mul_right_cancel₀ hj0 hz)

lemma filteredDiagFullEdgeCoeff_zero
    {q m r ℓ : ℕ} [NeZero q]
    (μ : FilteredDiagAmbient q m r → NNReal)
    (hμsum : ∑ b : FilteredDiagAmbient q m r, (μ b : ℝ) = 1) :
    filteredDiagFullEdgeCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) μ (Equiv.refl (Fin m)) 0 = 1 := by
  have hproj :
      ∀ b : FilteredDiagAmbient q m r,
        filteredDiagFullAnswerProjection (q := q) (m := m) (r := r) (ℓ := ℓ)
            (filteredDiagPermuteQueryFrequency (q := q) (m := m) (r := r) (ℓ := ℓ)
              (Equiv.refl (Fin m)) (0 : FilteredDiagQueryFrequency q m r ℓ)) b
          =
        0 := by
    intro b
    ext j
    simp [filteredDiagFullAnswerProjection, filteredDiagPermuteQueryFrequency]
  unfold filteredDiagFullEdgeCoeff wavg
  simp [hproj, hμsum]

lemma filteredDiagRankOneCodebookSupport_offCodebook_zero
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (hsupp : filteredDiagRankOneCodebookSupport (q := q) (m := m) (r := r) (ℓ := ℓ))
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ)
    {y : FilteredDiagAmbient q m r}
    (hy : ¬ filteredDiagCodebookPred (q := q) (m := m) (r := r) y) :
    filteredDiagNormalizedProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F y = 0 := by
  rw [filteredDiagNormalizedProofMass_eq_sum_fullJointMass_rankOne (q := q) (m := m) (r := r) (ℓ := ℓ) F y]
  refine Finset.sum_eq_zero ?_
  intro α hα
  have hα0 : α ≠ 0 := (Finset.mem_erase.mp hα).1
  by_cases hmass : filteredDiagFullJointMass (q := q) (m := m) (r := r) (ℓ := ℓ) F α
      (filteredDiagQueryCharCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) α y) = 0
  · exact hmass
  · rcases hsupp F α _ hα0 hmass with ⟨c, hc⟩
    have hyc : y = filteredDiagCodebookFreq (q := q) (m := m) (r := r) c := by
      apply filteredDiagQueryCharCoeff_injective_of_nonzero_answer (q := q) (m := m) (r := r) (ℓ := ℓ) hα0
      simp [hc]
    exact False.elim (hy (hyc ▸ filteredDiagCodebookPred_codebookFreq (q := q) (m := m) (r := r) c))
