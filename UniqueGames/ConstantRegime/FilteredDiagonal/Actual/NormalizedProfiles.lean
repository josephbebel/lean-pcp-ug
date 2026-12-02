import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.AugmentedProfiles
import UniqueGames.ConstantRegime.FilteredDiagonal.Full.JointProfiles
import UniqueGames.ConstantRegime.FilteredDiagonal.General.NormalizedProofMass

/-!
# Coefficient masses under codebook reindexing
-/

namespace UniqueGames.ConstantRegime

noncomputable section

local instance instDecidableFilteredDiagCodebookPredActualNormalized
    {q m r : ℕ} [NeZero q] (y : FilteredDiagAmbient q m r) :
    Decidable (filteredDiagCodebookPred (q := q) (m := m) (r := r) y) := by
  classical
  infer_instance

theorem filteredDiagCodebookFreq_injective
    {q m r : ℕ} [NeZero q] :
    Function.Injective (filteredDiagCodebookFreq (q := q) (m := m) (r := r)) := by
  intro c c' hcc'
  have hdiag :=
    congrArg (filteredDiagDiagCoeff (q := q) (m := m) (r := r)) hcc'
  simpa [filteredDiagDiagCoeff_codebookFreq] using hdiag

theorem sum_filteredDiagAmbientCoeffProfile_eq_sum_filter_codebook
    {q m r : ℕ} [NeZero q]
    (ν : FilteredDiagAmbient q m r → ℝ) :
    ∑ c : Fin m → ZMod q,
      filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r) ν c
      =
    ∑ y ∈ Finset.univ.filter (filteredDiagCodebookPred (q := q) (m := m) (r := r)), ν y := by
  classical
  unfold filteredDiagAmbientCoeffProfile
  have himage :
      Finset.image (filteredDiagCodebookFreq (q := q) (m := m) (r := r)) Finset.univ
        =
      Finset.univ.filter (filteredDiagCodebookPred (q := q) (m := m) (r := r)) := by
    ext y
    constructor
    · intro hy
      rcases Finset.mem_image.mp hy with ⟨c, -, rfl⟩
      simp [filteredDiagCodebookPred_codebookFreq]
    · intro hy
      refine Finset.mem_image.mpr ?_
      refine ⟨filteredDiagDiagCoeff (q := q) (m := m) (r := r) y, by simp, ?_⟩
      exact filteredDiagCodebookFreq_eq_of_pred (q := q) (m := m) (r := r) (Finset.mem_filter.mp hy).2
  rw [← himage]
  rw [Finset.sum_image]
  · intro c _ c' _ hcc'
    exact filteredDiagCodebookFreq_injective (q := q) (m := m) (r := r) hcc'

theorem sum_filteredDiagAugmentedCoeffMass_eq_const_add_sum
    {q m r Q : ℕ} [NeZero q]
    (ν : FilteredDiagAmbient q m r → ℝ) :
  ∑ c : Fin m → ZMod q,
      filteredDiagAugmentedCoeffMass (q := q) (m := m) (r := r) (Q := Q) ν c
      =
    1 / Q + ∑ y : FilteredDiagAmbient q m r, ν y - ν 0 := by
  classical
  have hsplit :
      ∑ y ∈ Finset.univ.filter (filteredDiagCodebookPred (q := q) (m := m) (r := r)), ν y
        +
      ∑ y ∈ Finset.univ.filter
        (fun y : FilteredDiagAmbient q m r =>
          ¬ filteredDiagCodebookPred (q := q) (m := m) (r := r) y), ν y
        =
      ∑ y : FilteredDiagAmbient q m r, ν y := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := filteredDiagCodebookPred (q := q) (m := m) (r := r)) (f := ν)]
  have hzero :
      filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r) ν 0 = ν 0 := by
    simp [filteredDiagAmbientCoeffProfile, filteredDiagCodebookFreq_zero]
  have hcode :
      ∑ y ∈ Finset.univ.filter (filteredDiagCodebookPred (q := q) (m := m) (r := r)), ν y
        =
      ∑ y : FilteredDiagAmbient q m r,
        if filteredDiagCodebookPred (q := q) (m := m) (r := r) y then ν y else 0 := by
    simpa using (Finset.sum_filter (s := Finset.univ)
      (p := filteredDiagCodebookPred (q := q) (m := m) (r := r)) (f := ν))
  have hamb :
      (∑ c : Fin m → ZMod q,
          filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r) ν c)
        =
      ∑ y : FilteredDiagAmbient q m r,
        if filteredDiagCodebookPred (q := q) (m := m) (r := r) y then ν y else 0 := by
    exact (sum_filteredDiagAmbientCoeffProfile_eq_sum_filter_codebook
      (q := q) (m := m) (r := r) ν).trans hcode
  have haug_erase :
      (∑ c ∈ (Finset.univ : Finset (Fin m → ZMod q)).erase 0,
          filteredDiagAugmentedCoeffMass (q := q) (m := m) (r := r) (Q := Q) ν c)
        =
      ∑ c ∈ (Finset.univ : Finset (Fin m → ZMod q)).erase 0,
          filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r) ν c := by
    refine Finset.sum_congr rfl ?_
    intro c hc
    have hne : c ≠ 0 := (Finset.mem_erase.mp hc).1
    simp [filteredDiagAugmentedCoeffMass, hne]
  have herase :
      (∑ c ∈ (Finset.univ : Finset (Fin m → ZMod q)).erase 0,
          filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r) ν c)
        =
      (∑ c : Fin m → ZMod q,
          filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r) ν c)
        - filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r) ν 0 := by
    have hsum := Finset.sum_erase_add (s := Finset.univ)
      (f := filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r) ν)
      (a := 0) (Finset.mem_univ 0)
    linarith
  calc
    (∑ c : Fin m → ZMod q,
        filteredDiagAugmentedCoeffMass (q := q) (m := m) (r := r) (Q := Q) ν c)
        =
      filteredDiagAugmentedCoeffMass (q := q) (m := m) (r := r) (Q := Q) ν 0
        + ∑ c ∈ (Finset.univ : Finset (Fin m → ZMod q)).erase 0,
            filteredDiagAugmentedCoeffMass (q := q) (m := m) (r := r) (Q := Q) ν c := by
        rw [← Finset.sum_erase_add (s := Finset.univ)
          (f := filteredDiagAugmentedCoeffMass (q := q) (m := m) (r := r) (Q := Q) ν)
          (a := 0) (Finset.mem_univ 0)]
        ring
    _ =
      1 / Q
        + ∑ y ∈ Finset.univ.filter
          (fun y : FilteredDiagAmbient q m r =>
            ¬ filteredDiagCodebookPred (q := q) (m := m) (r := r) y), ν y
        + ((∑ c : Fin m → ZMod q,
              filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r) ν c)
            - filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r) ν 0) := by
        rw [haug_erase, herase]
        simp [filteredDiagAugmentedCoeffMass, filteredDiagOffCodebookMass]
    _ = 1 / Q + ∑ y : FilteredDiagAmbient q m r, ν y - ν 0 := by
        linarith [hsplit, hzero, hcode, hamb]

end

end UniqueGames.ConstantRegime
