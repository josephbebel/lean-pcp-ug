import UniqueGames.ConstantRegime.FilteredDiagonal.General.Verifier

/-!
# Coefficient decoding for incomplete mass tables

The empty atom and total mass enter the acceptance bound separately. This allows coefficient tables
of total mass below one to be decoded without assigning the missing mass to a support.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

theorem filteredDiagCoeffAcceptance_eq_sum_mul
    {q m : ℕ} [NeZero q] (d : ℕ) (ν : (Fin m → ZMod q) → ℝ) :
    filteredDiagCoeffAcceptance d ν =
      ∑ c, ν c * filteredDiagAcceptCoeff q d (filteredDiagCoeffSupport c).card := by
  classical
  unfold filteredDiagCoeffAcceptance filteredDiagWeightedAcceptance filteredDiagSupportMass
  simp_rw [Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp

/-- Bound acceptance in terms of the actual empty and total masses of a coefficient table. -/
theorem filteredDiagCoeffAcceptance_le_mass_budget
    {q m d : ℕ} [NeZero q] (hq : 2 ≤ q)
    (μ : (Fin m → ZMod q) → ℝ)
    (hμ : ∀ c, 0 ≤ μ c)
    (hsupp : ∀ c, μ c ≠ 0 → filteredDiagCoeffSupport c = ∅ ∨ filteredDiagFoldedCoeff c) :
    filteredDiagCoeffAcceptance d μ ≤
      (1 - filteredDiagBadCoeff q d) * filteredDiagSupportMass μ ∅ +
        filteredDiagBadCoeff q d * (∑ c, μ c) +
        (filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d) *
          filteredDiagCoeffSingletonMass μ := by
  let w := filteredDiagSupportMass μ
  have hw (S) : 0 ≤ w S := Finset.sum_nonneg fun c _ => hμ c
  have hmain := filteredDiagWeightedAcceptance_le_empty_singleton_other
    (d := d) hq w hw
    (filteredDiagSupportMass_support_ge_min_of_const_or_folded hq μ hsupp)
  have hother : filteredDiagOtherMass w =
      (∑ c, μ c) - w ∅ - filteredDiagSingletonMass w := by
    rw [← sum_filteredDiagSupportMass μ]
    linarith only [filteredDiagSingletonMass_add_filteredDiagOtherMass_eq_sum_sub_empty w]
  rw [hother] at hmain
  change filteredDiagWeightedAcceptance q d w ≤
    (1 - filteredDiagBadCoeff q d) * w ∅ + filteredDiagBadCoeff q d * (∑ c, μ c) +
      (filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d) * filteredDiagSingletonMass w
  convert hmain using 1
  ring

/-- Some singleton carries at least the total singleton mass divided by the number of labels. -/
theorem exists_filteredDiagSingleton_supportMass_ge_of_le_total
    {q m : ℕ} [NeZero q] (hm : 1 ≤ m) (μ : (Fin m → ZMod q) → ℝ)
    {s : ℝ} (hs : s ≤ filteredDiagCoeffSingletonMass μ) :
    ∃ i : Fin m, s / m ≤ filteredDiagSupportMass μ {i} := by
  rw [filteredDiagCoeffSingletonMass_eq_sum_supportMass_singletons] at hs
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hsum : (∑ i : Fin m, s / m) ≤ ∑ i : Fin m, filteredDiagSupportMass μ {i} := by
    simpa [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀, hmR.ne', mul_comm] using hs
  have hu : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le hu hsum
  exact ⟨i, hi⟩

end

end UniqueGames.ConstantRegime
