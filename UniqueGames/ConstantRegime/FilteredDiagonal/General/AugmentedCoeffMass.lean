import UniqueGames.ConstantRegime.FilteredDiagonal.General.AcceptanceObjects
import UniqueGames.ConstantRegime.FilteredDiagonal.General.AmbientProfiles

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.General.AugmentedCoeffMass

Lightweight augmented coefficient-profile definitions.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Total ambient mass outside the diagonal codebook sector. -/
def filteredDiagOffCodebookMass
    {q m r : ℕ} [NeZero q]
    (ν : FilteredDiagAmbient q m r → ℝ) : ℝ := by
  classical
  exact
    ∑ y ∈ Finset.univ.filter (fun y : FilteredDiagAmbient q m r =>
      ¬ filteredDiagCodebookPred (q := q) (m := m) (r := r) y), ν y

/-- The corrected coefficient profile attached to an ambient mass table: the empty coefficient
gets the constant-answer contribution `1 / Q` together with all off-codebook mass, while every
nonempty coefficient keeps its codebook mass. -/
def filteredDiagAugmentedCoeffMass
    {q m r Q : ℕ} [NeZero q]
    (ν : FilteredDiagAmbient q m r → ℝ) (c : Fin m → ZMod q) : ℝ :=
  if c = 0 then
    1 / Q + filteredDiagOffCodebookMass (q := q) (m := m) (r := r) ν
  else
    filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r) ν c

end

end UniqueGames.ConstantRegime
