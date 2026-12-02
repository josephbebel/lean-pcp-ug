import UniqueGames.ConstantRegime.FilteredDiagonal.Folded.Basic
import UniqueGames.ConstantRegime.FilteredDiagonal.General.Soundness
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# UniqueGames.ConstantRegime.FilteredDiagonal.Fourier.Mass

Support-mass bookkeeping for the general filtered-diagonal coefficient model.

This file packages the part of the general `q,d` Fourier/operator layer that is genuinely reusable
already:

* pass from coefficient weights on `Fin m → ZMod q` to support-mass tables;
* prove the total mass partitions by support;
* transfer the scalar soundness theorem from support-mass tables to actual folded coefficient
  weights.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- The total coefficient weight carried by the support set `S`. -/
def filteredDiagSupportMass
    {q m : ℕ} [NeZero q] (μ : (Fin m → ZMod q) → ℝ) (S : Finset (Fin m)) : ℝ :=
  Finset.sum (Finset.univ.filter (fun c : Fin m → ZMod q => filteredDiagCoeffSupport c = S)) μ

theorem sum_filteredDiagSupportMass
    {q m : ℕ} [NeZero q] (μ : (Fin m → ZMod q) → ℝ) :
    ∑ S : Finset (Fin m), filteredDiagSupportMass μ S = ∑ c : Fin m → ZMod q, μ c := by
  classical
  calc
    ∑ S : Finset (Fin m), filteredDiagSupportMass μ S
      =
    ∑ S : Finset (Fin m),
      ∑ c : Fin m → ZMod q, if filteredDiagCoeffSupport c = S then μ c else 0 := by
        refine Finset.sum_congr rfl ?_
        intro S hS
        unfold filteredDiagSupportMass
        rw [Finset.sum_filter]
    _ =
    ∑ c : Fin m → ZMod q,
      ∑ S : Finset (Fin m), if filteredDiagCoeffSupport c = S then μ c else 0 := by
        rw [Finset.sum_comm]
    _ = ∑ c : Fin m → ZMod q, μ c := by
        refine Finset.sum_congr rfl ?_
        intro c hc
        rw [Finset.sum_eq_single (filteredDiagCoeffSupport c)]
        · simp
        · intro S hS hneq
          by_cases hEq : filteredDiagCoeffSupport c = S
          · exact (hneq hEq.symm).elim
          · simp [hEq]
        · simp

theorem filteredDiagFoldedMinSupport_le_card_of_folded
    {q m : ℕ} [NeZero q] {c : Fin m → ZMod q}
    (hq : 2 ≤ q)
    (hfolded : filteredDiagFoldedCoeff c)
    (hcard0 : (filteredDiagCoeffSupport c).card ≠ 0)
    (hcard1 : (filteredDiagCoeffSupport c).card ≠ 1) :
    filteredDiagFoldedMinSupport q ≤ (filteredDiagCoeffSupport c).card := by
  by_cases hq2 : q = 2
  · subst hq2
    simp [filteredDiagFoldedMinSupport]
    exact three_le_card_filteredDiagCoeffSupport_of_folded_zmod2 hfolded hcard1
  · have htwo : 2 ≤ (filteredDiagCoeffSupport c).card := by
      omega
    simp [filteredDiagFoldedMinSupport, hq2, htwo]

theorem filteredDiagSupportMass_support_ge_min_of_const_or_folded
    {q m : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (μ : (Fin m → ZMod q) → ℝ)
    (hconst_or_folded :
      ∀ c : Fin m → ZMod q,
        μ c ≠ 0 → filteredDiagCoeffSupport c = ∅ ∨ filteredDiagFoldedCoeff c)
    (S : Finset (Fin m))
    (hS : filteredDiagSupportMass μ S ≠ 0)
    (hcard0 : S.card ≠ 0)
    (hcard1 : S.card ≠ 1) :
    filteredDiagFoldedMinSupport q ≤ S.card := by
  classical
  have hexists :
      ∃ c : Fin m → ZMod q,
        c ∈ Finset.univ.filter (fun c => filteredDiagCoeffSupport c = S) ∧ μ c ≠ 0 := by
    by_contra hNo
    apply hS
    unfold filteredDiagSupportMass
    apply Finset.sum_eq_zero
    intro c hc
    by_cases hμ : μ c = 0
    · exact hμ
    · exfalso
      exact hNo ⟨c, hc, hμ⟩
  rcases hexists with ⟨c, hc, hμ⟩
  have hsupport : filteredDiagCoeffSupport c = S := by
    exact (Finset.mem_filter.mp hc).2
  rcases hconst_or_folded c hμ with hconst | hfolded
  · rw [hsupport] at hconst
    have hzero : S.card = 0 := by simp [hconst]
    exact (hcard0 hzero).elim
  · rw [← hsupport]
    exact filteredDiagFoldedMinSupport_le_card_of_folded hq hfolded (by simpa [hsupport] using hcard0)
      (by simpa [hsupport] using hcard1)

theorem filteredDiagWeightedAcceptance_le_baseline_add_gap_singletonMass_of_const_or_folded
    {q m d Q : ℕ} [NeZero q]
    (hq : 2 ≤ q)
    (μ : (Fin m → ZMod q) → ℝ)
    (hμ_nonneg : ∀ c : Fin m → ZMod q, 0 ≤ μ c)
    (hconst_or_folded :
      ∀ c : Fin m → ZMod q,
        μ c ≠ 0 → filteredDiagCoeffSupport c = ∅ ∨ filteredDiagFoldedCoeff c)
    (htotal : ∑ c : Fin m → ZMod q, μ c = 1)
    (hempty : filteredDiagSupportMass μ ∅ = 1 / Q) :
    filteredDiagWeightedAcceptance q d (filteredDiagSupportMass μ)
      ≤
    filteredDiagBaseline q d Q
      + (filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d) *
          filteredDiagSingletonMass (filteredDiagSupportMass μ) := by
  refine filteredDiagWeightedAcceptance_le_baseline_add_gap_singletonMass
    (q := q) (d := d) (Q := Q) (m := m) (hq := hq) (w := filteredDiagSupportMass μ)
    ?_ ?_ ?_ hempty
  · intro S
    unfold filteredDiagSupportMass
    exact Finset.sum_nonneg fun c hc => hμ_nonneg c
  · intro S hS hcard0 hcard1
    exact filteredDiagSupportMass_support_ge_min_of_const_or_folded hq μ hconst_or_folded S hS hcard0
      hcard1
  · rw [sum_filteredDiagSupportMass]
    exact htotal

theorem le_filteredDiagSingletonMass_of_acceptance_above_baseline_of_const_or_folded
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
    (hacc :
      filteredDiagBaseline q d Q + ε
        ≤ filteredDiagWeightedAcceptance q d (filteredDiagSupportMass μ)) :
    ε / (filteredDiagHonestCoeff q d - filteredDiagBadCoeff q d)
      ≤ filteredDiagSingletonMass (filteredDiagSupportMass μ) := by
  refine le_filteredDiagSingletonMass_of_acceptance_above_baseline
    (q := q) (d := d) (Q := Q) (m := m) (hq := hq) (w := filteredDiagSupportMass μ) (ε := ε)
    ?_ ?_ ?_ hempty hgap hacc
  · intro S
    unfold filteredDiagSupportMass
    exact Finset.sum_nonneg fun c hc => hμ_nonneg c
  · intro S hS hcard0 hcard1
    exact filteredDiagSupportMass_support_ge_min_of_const_or_folded hq μ hconst_or_folded S hS hcard0
      hcard1
  · rw [sum_filteredDiagSupportMass]
    exact htotal

end

end UniqueGames.ConstantRegime
