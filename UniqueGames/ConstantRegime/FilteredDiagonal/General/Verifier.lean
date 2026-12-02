import UniqueGames.ConstantRegime.FilteredDiagonal.Fourier.Spectrum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.General.Verifier

General verifier-side packaging for the filtered-diagonal coefficient calculus.

This file turns the coefficient-space soundness inequality into a concrete singleton-line mass
statement: above the explicit baseline, one of the dictator singleton supports must carry
quantitative mass.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

theorem filteredDiagCoeffSingletonMass_eq_sum_supportMass_singletons
    {q m : ℕ} [NeZero q] (μ : (Fin m → ZMod q) → ℝ) :
    filteredDiagCoeffSingletonMass μ
      =
    ∑ i : Fin m, filteredDiagSupportMass μ ({i} : Finset (Fin m)) := by
  classical
  unfold filteredDiagCoeffSingletonMass filteredDiagSingletonMass
  have hsets :
      Finset.powersetCard 1 (Finset.univ : Finset (Fin m))
        =
      (Finset.univ : Finset (Fin m)).image fun i => ({i} : Finset (Fin m)) := by
    ext S
    constructor
    · intro hS
      rw [Finset.mem_powersetCard] at hS
      rcases Finset.card_eq_one.mp hS.2 with ⟨i, rfl⟩
      simp
    · intro hS
      rcases Finset.mem_image.mp hS with ⟨i, -, rfl⟩
      simp
  rw [hsets, Finset.sum_image]
  intro i _ j _ hij
  simpa using hij

theorem exists_filteredDiagSingleton_supportMass_ge_of_acceptance_above_baseline
    {q m d Q : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (hm : 1 ≤ m)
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
    ∃ i : Fin m,
      ε / ((m : ℝ) * (filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d))
        ≤ filteredDiagSupportMass μ ({i} : Finset (Fin m)) := by
  have hsingleton :
      ε / (filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d)
        ≤ filteredDiagCoeffSingletonMass μ := by
    exact le_filteredDiagCoeffSingletonMass_of_acceptance_above_baseline_of_const_or_folded
      (q := q) (m := m) (d := d) (Q := Q) hq μ ε hμ_nonneg hconst_or_folded htotal hempty
        hgap hacc
  rw [filteredDiagCoeffSingletonMass_eq_sum_supportMass_singletons (q := q) (m := m) μ] at hsingleton
  by_contra hno
  push Not at hno
  have hm0 : (0 : ℝ) < m := by
    exact_mod_cast hm
  have hlt :
      ∀ i : Fin m,
        filteredDiagSupportMass μ ({i} : Finset (Fin m))
          <
        ε / ((m : ℝ) * (filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d)) := by
    intro i
    exact hno i
  have hsumlt :
      ∑ i : Fin m, filteredDiagSupportMass μ ({i} : Finset (Fin m))
        <
      ∑ i : Fin m, ε / ((m : ℝ) * (filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d)) := by
    refine Finset.sum_lt_sum (fun i _ => le_of_lt (hlt i)) ?_
    let i0 : Fin m := ⟨0, hm⟩
    exact ⟨i0, Finset.mem_univ i0, hlt i0⟩
  have hconst :
      ∑ i : Fin m, ε / ((m : ℝ) * (filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d))
        =
      ε / (filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d) := by
    have hmcard : Fintype.card (Fin m) = m := by simp
    rw [Finset.sum_const, Finset.card_univ, hmcard]
    rw [nsmul_eq_mul]
    field_simp [show (m : ℝ) ≠ 0 by linarith,
      show (filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d) ≠ 0 by linarith]
  have :
      ∑ i : Fin m, filteredDiagSupportMass μ ({i} : Finset (Fin m))
        <
      ε / (filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d) := by
    simpa [hconst] using hsumlt
  linarith

end

end UniqueGames.ConstantRegime
