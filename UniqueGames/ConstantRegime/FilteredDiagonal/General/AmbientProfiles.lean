import UniqueGames.ConstantRegime.FilteredDiagonal.General.Codebook
import UniqueGames.ConstantRegime.FilteredDiagonal.General.Verifier

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.General.AmbientProfiles

Ambient-frequency packaging for the general filtered-diagonal coefficient theorems.

This file restates the coefficient-profile soundness theorem in the language of actual ambient
codebook frequencies:

* a profile on ambient frequencies induces a profile on codebook coefficient vectors;
* singleton support mass for that induced profile is exactly the total mass on the basis vectors;
* acceptance above the explicit baseline forces one basis vector to carry quantitative mass.

This is still a codebook-sector theorem, but it is phrased in the ambient `W`-frequency language of
the filtered-diagonal route.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Pull an ambient-frequency profile back to coefficient-space via the codebook embedding. -/
def filteredDiagAmbientCoeffProfile
    {q m r : ℕ} [NeZero q]
    (ν : FilteredDiagAmbient q m r → ℝ) :
    (Fin m → ZMod q) → ℝ :=
  fun c => ν (filteredDiagCodebookFreq (q := q) (m := m) (r := r) c)

/-- Singleton-line mass on the ambient codebook basis, summing over all nonzero scalar multiples of
the basis vector. -/
def filteredDiagAmbientBasisMass
    {q m r : ℕ} [NeZero q]
    (ν : FilteredDiagAmbient q m r → ℝ) (i : Fin m) : ℝ :=
  (Finset.univ.erase (0 : ZMod q)).sum
    (fun t => ν (t • filteredDiagBasisVector (q := q) (m := m) (r := r) i))

/-- Singleton support mass of the ambient coefficient profile is exactly the corresponding
ambient basis-vector mass. -/
theorem filteredDiagSupportMass_ambientCoeffProfile_singleton_eq_basisMass
    {q m r : ℕ} [NeZero q] [Fact q.Prime]
    (ν : FilteredDiagAmbient q m r → ℝ) (i : Fin m) :
    filteredDiagSupportMass
        (filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r) ν)
        ({i} : Finset (Fin m))
      =
    filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) ν i := by
  classical
  let φ : ZMod q → (Fin m → ZMod q) :=
    fun t j => t * filteredDiagSingletonCoeff (q := q) (m := m) i j
  have hφ_codebook :
      ∀ t : ZMod q,
        filteredDiagCodebookFreq (q := q) (m := m) (r := r) (φ t)
          =
        t • filteredDiagBasisVector (q := q) (m := m) (r := r) i := by
    intro t
    ext z
    by_cases hz : filteredDiagIsDiagTuple z
    · have hdiag := filteredDiagDiagTuple_eq_of_isDiag (r := r) hz
      simp [φ, filteredDiagBasisVector, filteredDiagCodebookFreq, hz]
    · simp [φ, filteredDiagBasisVector, filteredDiagCodebookFreq, hz]
  have hφ_support :
      ∀ t : ZMod q, t ≠ 0 →
        filteredDiagCoeffSupport (φ t) = ({i} : Finset (Fin m)) := by
    intro t ht
    ext j
    by_cases hji : j = i
    · subst hji
      simp [filteredDiagCoeffSupport, φ, filteredDiagSingletonCoeff, ht]
    · simp [filteredDiagCoeffSupport, φ, filteredDiagSingletonCoeff, hji]
  have hφ_inj :
      Set.InjOn φ (Finset.univ.erase (0 : ZMod q)) := by
    intro t ht u hu htu
    have := congrFun htu i
    simpa [φ, filteredDiagSingletonCoeff] using this
  have hsupport_image :
      (Finset.univ.filter
          (fun c : Fin m → ZMod q =>
            filteredDiagCoeffSupport c = ({i} : Finset (Fin m))))
        =
      (Finset.univ.erase (0 : ZMod q)).image φ := by
    ext c
    constructor
    · intro hc
      have hsupport : filteredDiagCoeffSupport c = ({i} : Finset (Fin m)) :=
        (Finset.mem_filter.mp hc).2
      have hi_mem : i ∈ filteredDiagCoeffSupport c := by
        rw [hsupport]
        simp
      have hci_ne : c i ≠ 0 := (mem_filteredDiagCoeffSupport_iff).1 hi_mem
      refine Finset.mem_image.mpr ?_
      refine ⟨c i, ?_, ?_⟩
      · exact Finset.mem_erase.mpr ⟨hci_ne, Finset.mem_univ _⟩
      · ext j
        by_cases hji : j = i
        · subst hji
          simp [φ, filteredDiagSingletonCoeff]
        · have hj_not : j ∉ filteredDiagCoeffSupport c := by
            rw [hsupport]
            simp [hji]
          have hcj : c j = 0 := by
            by_contra hcj
            exact hj_not ((mem_filteredDiagCoeffSupport_iff).2 hcj)
          simp [φ, filteredDiagSingletonCoeff, hji, hcj]
    · intro hc
      rcases Finset.mem_image.mp hc with ⟨t, ht, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ_support t (Finset.mem_erase.mp ht).1⟩
  unfold filteredDiagSupportMass filteredDiagAmbientCoeffProfile filteredDiagAmbientBasisMass
  rw [hsupport_image]
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl ?_
    intro t ht
    rw [hφ_codebook]
  · exact hφ_inj

theorem filteredDiagAmbientCoeffProfile_singletonMass_eq_sum_basisMass
    {q m r : ℕ} [NeZero q] [Fact q.Prime]
    (ν : FilteredDiagAmbient q m r → ℝ) :
    filteredDiagCoeffSingletonMass
        (filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r) ν)
      =
    ∑ i : Fin m, filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) ν i := by
  rw [filteredDiagCoeffSingletonMass_eq_sum_supportMass_singletons]
  refine Finset.sum_congr rfl ?_
  intro i hi
  exact filteredDiagSupportMass_ambientCoeffProfile_singleton_eq_basisMass
    (q := q) (m := m) (r := r) ν i

theorem exists_filteredDiagBasisMass_ge_of_acceptance_above_baseline
    {q m r Q : ℕ} [NeZero q] [Fact q.Prime]
    (hq : 2 ≤ q)
    (hm : 1 ≤ m)
    (ν : FilteredDiagAmbient q m r → ℝ)
    (ε : ℝ)
    (hν_nonneg : ∀ y : FilteredDiagAmbient q m r, 0 ≤ ν y)
    (hconst_or_folded :
      ∀ c : Fin m → ZMod q,
        filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r) ν c ≠ 0 →
          filteredDiagCoeffSupport c = ∅ ∨ filteredDiagFoldedCoeff c)
    (htotal :
      ∑ c : Fin m → ZMod q,
        filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r) ν c = 1)
    (hempty :
      filteredDiagSupportMass
          (filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r) ν) ∅
        = 1 / Q)
    (hgap : 0 < filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2))
    (hacc :
      filteredDiagBaseline q (r + 2) Q + ε
        ≤
      filteredDiagCoeffAcceptance (r + 2)
        (filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r) ν)) :
    ∃ i : Fin m,
      ε / ((m : ℝ) * (filteredDiagHonestCoeff q (r + 2) - filteredDiagBadCoeff q (r + 2)))
        ≤ filteredDiagAmbientBasisMass (q := q) (m := m) (r := r) ν i := by
  obtain ⟨i, hi⟩ :=
    exists_filteredDiagSingleton_supportMass_ge_of_acceptance_above_baseline
      (q := q) (m := m) (d := r + 2) (Q := Q) hq hm
      (filteredDiagAmbientCoeffProfile (q := q) (m := m) (r := r) ν)
      ε
      (by
        intro c
        exact hν_nonneg _)
      hconst_or_folded
      htotal hempty hgap hacc
  refine ⟨i, ?_⟩
  rw [filteredDiagSupportMass_ambientCoeffProfile_singleton_eq_basisMass
    (q := q) (m := m) (r := r) ν i] at hi
  exact hi

end

end UniqueGames.ConstantRegime
