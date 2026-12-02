import UniqueGames.ConstantRegime.FilteredDiagonal.Actual.Expansions

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Actual.Normalization

Elementary normalization reductions for actual filtered-diagonal proof masses.

This file does not prove the full Parseval/acceptance identities yet. It isolates the remaining
normalization obligations into explicit statements:

* empty support mass is evaluation at the zero coefficient vector;
* for the actual proof-mass profile, that empty mass is exactly the ambient zero-frequency mass.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem filteredDiagCoeffSupport_eq_empty_iff
    {q m : ℕ} [NeZero q]
    (c : Fin m → ZMod q) :
    filteredDiagCoeffSupport c = ∅ ↔ c = 0 := by
  constructor
  · intro hsupp
    funext i
    by_contra hci
    have : i ∈ filteredDiagCoeffSupport c := by
      exact (mem_filteredDiagCoeffSupport_iff).2 hci
    rw [hsupp] at this
    simp at this
  · intro hc
    ext i
    simp [filteredDiagCoeffSupport, hc]

theorem filteredDiagSupportMass_empty_eq
    {q m : ℕ} [NeZero q]
    (μ : (Fin m → ZMod q) → ℝ) :
    filteredDiagSupportMass μ ∅ = μ 0 := by
  unfold filteredDiagSupportMass
  refine Finset.sum_eq_single (a := (0 : Fin m → ZMod q)) ?_ ?_
  · intro c hc hczero
    have hcfilter := Finset.mem_filter.mp hc
    have hsupp : filteredDiagCoeffSupport c = ∅ := hcfilter.2
    have : c = 0 := (filteredDiagCoeffSupport_eq_empty_iff c).1 hsupp
    exact (hczero this).elim
  · intro hnot
    have : (0 : Fin m → ZMod q) ∈ Finset.univ.filter
        (fun c : Fin m → ZMod q => filteredDiagCoeffSupport c = ∅) := by
      simp [filteredDiagCoeffSupport_eq_empty_iff]
    exact (hnot this).elim

theorem filteredDiagCodebookFreq_zero
    {q m r : ℕ} [NeZero q] :
    filteredDiagCodebookFreq (q := q) (m := m) (r := r) (0 : Fin m → ZMod q) = 0 := by
  funext z
  by_cases hz : filteredDiagIsDiagTuple z
  · simp [filteredDiagCodebookFreq, hz]
  · simp [filteredDiagCodebookFreq, hz]

theorem filteredDiagAmbientCoeffProfile_proofMass_empty_eq_zeroFreqMass
    {q m r ℓ : ℕ} [NeZero q]
    (F : FilteredDiagQuerySpace q m r ℓ → FilteredDiagAnswer q ℓ) :
    filteredDiagSupportMass
        (filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r)
          (filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F)) ∅
      =
    filteredDiagProofMass (q := q) (m := m) (r := r) (ℓ := ℓ) F 0 := by
  rw [filteredDiagSupportMass_empty_eq]
  simp [filteredDiagAmbientCoeffProfile, filteredDiagCodebookFreq_zero]

end

end UniqueGames.ConstantRegime
