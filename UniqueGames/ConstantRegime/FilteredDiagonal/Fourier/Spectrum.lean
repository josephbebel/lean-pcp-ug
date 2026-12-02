import UniqueGames.ConstantRegime.FilteredDiagonal.Fourier.Mass

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Fourier.Spectrum

Coefficient-level spectrum and soundness packaging for the general filtered-diagonal model.

This file works directly with coefficient weights on `Fin m → ZMod q`. It records:

* the closed-form honest singleton coefficient;
* the corresponding verifier completeness formula;
* the support-mass soundness theorem in coefficient-space language.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

/-- Support-weighted acceptance for a coefficient mass table. -/
def filteredDiagCoeffAcceptance
    {q m : ℕ} [NeZero q] (d : ℕ) (μ : (Fin m → ZMod q) → ℝ) : ℝ :=
  filteredDiagWeightedAcceptance q d (filteredDiagSupportMass μ)

/-- Total singleton support mass for a coefficient weight table. -/
def filteredDiagCoeffSingletonMass
    {q m : ℕ} [NeZero q] (μ : (Fin m → ZMod q) → ℝ) : ℝ :=
  filteredDiagSingletonMass (filteredDiagSupportMass μ)

theorem filteredDiagHonestCoeff_eq_one_sub
    {q d : ℕ} [NeZero q]
    (hq : 2 ≤ q) (hd : 2 ≤ d) :
    filteredDiagHonestCoeff q d = 1 - (((q : ℝ) - 1) / q) ^ (d - 1) := by
  have hq0 : q ≠ 0 := by omega
  have hq0R : (q : ℝ) ≠ 0 := by
    exact_mod_cast hq0
  have hd' : d - 1 = d - 2 + 1 := by omega
  unfold filteredDiagHonestCoeff filteredDiagAcceptCoeff filteredDiagRawCoeff filteredDiagC
  simp [pow_one]
  rw [hd']
  rw [pow_succ]
  set A : ℝ := (((q : ℝ) - 1) / q) ^ (d - 2)
  change
    (1 + ((q : ℝ) - 1) * (1 - A)) / q =
      1 - A * (((q : ℝ) - 1) / q)
  field_simp [hq0R]
  ring

theorem filteredDiagCompleteness_eq_one_sub
    {q d Q : ℕ} [NeZero q]
    (hq : 2 ≤ q) (hd : 2 ≤ d) :
    filteredDiagCompleteness q d Q
      =
    1 - (1 - (1 : ℝ) / Q) * (((q : ℝ) - 1) / q) ^ (d - 1) := by
  unfold filteredDiagCompleteness
  rw [filteredDiagHonestCoeff_eq_one_sub hq hd]
  ring

theorem filteredDiagCoeffAcceptance_le_baseline_add_gap_singletonMass_of_const_or_folded
    {q m d Q : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (μ : (Fin m → ZMod q) → ℝ)
    (hμ_nonneg : ∀ c : Fin m → ZMod q, 0 ≤ μ c)
    (hconst_or_folded :
      ∀ c : Fin m → ZMod q,
        μ c ≠ 0 → filteredDiagCoeffSupport c = ∅ ∨ filteredDiagFoldedCoeff c)
    (htotal : ∑ c : Fin m → ZMod q, μ c = 1)
    (hempty : filteredDiagSupportMass μ ∅ = 1 / Q) :
    filteredDiagCoeffAcceptance d μ
      ≤
    filteredDiagBaseline q d Q
      + (filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d) *
          filteredDiagCoeffSingletonMass μ := by
  exact filteredDiagWeightedAcceptance_le_baseline_add_gap_singletonMass_of_const_or_folded
    (q := q) (m := m) (d := d) (Q := Q) hq μ hμ_nonneg hconst_or_folded htotal hempty

theorem le_filteredDiagCoeffSingletonMass_of_acceptance_above_baseline_of_const_or_folded
    {q m d Q : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (μ : (Fin m → ZMod q) → ℝ)
    (ε : ℝ)
    (hμ_nonneg : ∀ c : Fin m → ZMod q, 0 ≤ μ c)
    (hconst_or_folded :
      ∀ c : Fin m → ZMod q,
        μ c ≠ 0 → filteredDiagCoeffSupport c = ∅ ∨ filteredDiagFoldedCoeff c)
    (htotal : ∑ c : Fin m → ZMod q, μ c = 1)
    (hempty : filteredDiagSupportMass μ ∅ = 1 / Q)
    (hgap : 0 < filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d)
    (hacc : filteredDiagBaseline q d Q + ε ≤ filteredDiagCoeffAcceptance d μ) :
    ε / (filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d)
      ≤ filteredDiagCoeffSingletonMass μ := by
  exact le_filteredDiagSingletonMass_of_acceptance_above_baseline_of_const_or_folded
    (q := q) (m := m) (d := d) (Q := Q) hq μ ε hμ_nonneg hconst_or_folded htotal hempty
    hgap hacc

end

end UniqueGames.ConstantRegime
