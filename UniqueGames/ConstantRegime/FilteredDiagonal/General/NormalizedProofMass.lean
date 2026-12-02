import UniqueGames.ConstantRegime.FilteredDiagonal.General.AcceptanceObjects
import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.FourierProfiles

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.General.NormalizedProofMass

The normalized nonconstant ambient mass table attached to an actual proof.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- The normalized nonconstant ambient mass table attached to an actual proof. -/
def filteredDiagNormalizedProofMass
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ) :
    FilteredDiagAmbient q m r → ℝ :=
  fun y => filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F y
    / filteredDiagAnswerSize q ℓ

end

end UniqueGames.ConstantRegime
