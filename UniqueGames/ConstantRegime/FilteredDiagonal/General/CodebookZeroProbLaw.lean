import UniqueGames.ConstantRegime.FilteredDiagonal.Full.RankOne
import UniqueGames.ConstantRegime.FilteredDiagonal.General.CoeffEdge

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.General.CodebookZeroProbLaw

Actual edge-soundness consequences when the codebook zero-probability depends only on support size.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem filteredDiagFullEdgeCoeff_eq_acceptCoeff_of_codebookZeroProbLaw
    {q m r ℓ : ℕ} [NeZero q] [Fact q.Prime]
    (μ : FilteredDiagAmbient q m r → NNReal)
    (σ : Equiv.Perm (Fin m))
    (hzero :
      ∀ c : Fin m → ZMod q,
        filteredDiagCodebookZeroProb (q := q) (m := m) (r := r) μ c
          =
        filteredDiagAcceptCoeff q (r + 2) (filteredDiagCoeffSupport c).card)
    (α : FilteredDiagAnswer q ℓ) (hα : α ≠ 0) (c : Fin m → ZMod q) :
    filteredDiagFullEdgeCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) μ σ
      (filteredDiagQueryCharCoeff (q := q) (m := m) (r := r) (ℓ := ℓ) α
        (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c))
      =
    filteredDiagAcceptCoeff q (r + 2) (filteredDiagCoeffSupport c).card := by
  rw [filteredDiagFullEdgeCoeff_rankOne_codebookFreq_eq_zeroProb_perm
    (q := q) (m := m) (r := r) (ℓ := ℓ) μ σ α hα c]
  rw [hzero]
  change filteredDiagAcceptCoeff q (r + 2)
      (filteredDiagCoeffSupport (filteredDiagPermuteCoeff (q := q) (m := m) σ c)).card =
    filteredDiagAcceptCoeff q (r + 2) (filteredDiagCoeffSupport c).card
  exact congrArg (filteredDiagAcceptCoeff q (r + 2))
    (filteredDiagCoeffSupport_perm (q := q) (m := m) σ c)

end

end UniqueGames.ConstantRegime
