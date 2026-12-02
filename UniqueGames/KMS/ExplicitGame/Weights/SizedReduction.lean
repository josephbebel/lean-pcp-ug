import Boolean.Cube.Functions
import UniqueGames.KMS.ExplicitGame.Weights.Loopless
import Hardness.IndependentSetPoly
import PCP.SlidingScale.Basic

/-!
# A size-aware semantic reduction through the loopless fixed table

`LooplessFixedWeightUnweighting` proves the cardinality estimates for the fixed, witness-independent
clone table.  This file packages those estimates as the total source-to-graph map used by the
paper-facing weighted-to-unweighted bridge.  The malformed branch is deliberately explicit: it
returns `trivialGraph`, while the promised branch is the loopless clone graph in which a
self-conflicting cloud is a clique.

This is a semantic and size-aware boundary.  It does not claim that the dependent map below is in
`Complexity.FP`; the fixed-control graph emitter remains a separate obligation.
-/

namespace UniqueGames.KMS

open UniqueGames.DKKMS Hardness
open BiasedLongCodeReduction
open scoped Classical BigOperators

noncomputable section

/-! ## The total loopless graph map -/

/-- The fixed-table loopless graph on the valid branch, with a fixed fallback for malformed BLC
objects.  The proof of `2 ≤ M` is a fixed construction parameter, not source data. -/
noncomputable def fixedWeightLooplessGraph (A D M : ℕ) (H : BLCGraph)
    (hM : 2 ≤ M) : BundledGraph :=
  if hguard : fixedWeightOnlyGuard A H then
    fixedWeightLooplessBlowup H D M hguard.2.1 hM
  else
    trivialGraph

/-- A polynomial size bound for the loopless fixed-table map. -/
def fixedWeightLooplessSizeBound (A D M N : ℕ) : ℕ :=
  M * (D + 2 * 2 ^ A) * N + 2

theorem fixedWeightLooplessGraph_size_le (A D M : ℕ) (H : BLCGraph) (hM : 2 ≤ M) :
    (fixedWeightLooplessGraph A D M H hM).n ≤
      fixedWeightLooplessSizeBound A D M H.game.vertexCard := by
  classical
  by_cases hguard : fixedWeightOnlyGuard A H
  · rcases hguard with ⟨hA, hN, hp0, hp1⟩
    rw [fixedWeightLooplessGraph, dite_eq_left ⟨hA, hN, hp0, hp1⟩,
      fixedWeightLooplessBlowup_n]
    have htable : fixedWeightCloudTableTotal A H.bias D ≤ D + 2 * 2 ^ A := by
      have h := fixedWeightCloudTableTotal_upper A H.bias D hp0 hp1
      have hcard : Fintype.card (Boolean.BooleanCube A) = 2 ^ A := by
        simp [Boolean.BooleanCube]
      simpa [hcard] using h
    have hcopyCard :
        copyCard H (fun z => M * weightOnlyCopyCount H D z) =
          M * copyCard H (weightOnlyCopyCount H D) := by
      simp [copyCard, Finset.mul_sum]
    have htotal :
        copyCard H (fun z => M * weightOnlyCopyCount H D z) ≤
          M * (H.game.vertexCard * (D + 2 * 2 ^ A)) := by
      rw [hcopyCard,
        copyCard_weightOnlyCopyCount_eq_tableTotal H hA rfl D]
      exact Nat.mul_le_mul_left M (Nat.mul_le_mul_left H.game.vertexCard htable)
    unfold fixedWeightLooplessSizeBound
    calc
      copyCard H (fun z => M * weightOnlyCopyCount H D z) ≤
          M * (H.game.vertexCard * (D + 2 * 2 ^ A)) := htotal
      _ = M * (D + 2 * 2 ^ A) * H.game.vertexCard := by ring
      _ ≤ M * (D + 2 * 2 ^ A) * H.game.vertexCard + 2 := by omega
  · rw [fixedWeightLooplessGraph, dite_eq_right hguard]
    simp only [trivialGraph]
    unfold fixedWeightLooplessSizeBound
    omega

/-! ## Promise preservation -/

theorem fixedWeightLooplessGraph_yes
    {A : ℕ} {a eta : ℝ} {D M : ℕ} (ha : 0 ≤ a) (hM : 2 ≤ M)
    (hscale : a * (2 * (2 : ℝ) ^ A + 1) ≤ (D : ℝ) * eta)
    {H : BLCGraph} (hH : fixedAlphabetBLCYes A (a + eta) H) :
    GapISYes a (fixedWeightLooplessGraph A D M H hM) := by
  classical
  rcases hH with ⟨hA, hN, hp0, hp1, hH⟩
  have hguard : fixedWeightOnlyGuard A H := ⟨hA, hN, hp0, hp1⟩
  rw [fixedWeightLooplessGraph, dite_eq_left hguard]
  rcases hH with ⟨I, hI, hmass⟩
  exact gapISYes_weightOnly_loopless H hp0 hp1 ha hM hI hN hmass
    (weightOnly_scale_yes_of_fixed_alphabet H ha hN (by simpa [hA] using hscale))

theorem fixedWeightLooplessGraph_no
    {A : ℕ} {b eta : ℝ} {D M : ℕ} (hb : 0 ≤ b)
    (hBM : 1 ≤ b * (M : ℝ)) (hM : 2 ≤ M)
    (hscale : 2 * (2 : ℝ) ^ A ≤ (D : ℝ) * eta)
    {H : BLCGraph} (hH : fixedAlphabetBLCNo A (b - eta) H) :
    GapISNo b (fixedWeightLooplessGraph A D M H hM) := by
  classical
  rcases hH with ⟨hA, hN, hp0, hp1, hH⟩
  have hguard : fixedWeightOnlyGuard A H := ⟨hA, hN, hp0, hp1⟩
  rw [fixedWeightLooplessGraph, dite_eq_left hguard]
  exact gapISNo_weightOnly_loopless H hp0 hp1 hb hBM hM hN hH
    (weightOnly_scale_no_of_fixed_alphabet H (by simpa [hA] using hscale))

/-! ## The paper-facing size-aware boundary -/

/-- The loopless fixed-table reduction, with its semantic size estimate retained. -/
noncomputable def sizedGapReduction_fixedAlphabet_weightOnly_loopless
    {A : ℕ} {a b eta : ℝ} {D M : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hBM : 1 ≤ b * (M : ℝ)) (hM : 2 ≤ M)
    (hscaleYes : a * (2 * (2 : ℝ) ^ A + 1) ≤ (D : ℝ) * eta)
    (hscaleNo : 2 * (2 : ℝ) ^ A ≤ (D : ℝ) * eta) :
    PCP.SlidingScale.SizedGapReduction
      (fun H : BLCGraph => H.game.vertexCard)
      (fun G : BundledGraph => G.n)
      (fixedAlphabetBLCYes A (a + eta))
      (fixedAlphabetBLCNo A (b - eta))
      (GapISYes a) (GapISNo b)
      (fixedWeightLooplessSizeBound A D M) := by
  refine
    { reduce := fixedWeightLooplessGraph A D M (hM := hM)
      size_le := ?_
      completeness := ?_
      soundness := ?_ }
  · intro H
    exact fixedWeightLooplessGraph_size_le A D M H hM
  · intro H hH
    exact fixedWeightLooplessGraph_yes ha hM hscaleYes hH
  · intro H hH
    exact fixedWeightLooplessGraph_no hb hBM hM hscaleNo hH

/-- Forgetting the size estimate gives the ordinary gap-preserving loopless reduction. -/
theorem gapReduces_fixedAlphabet_weightOnly_loopless
    {A : ℕ} {a b eta : ℝ} {D M : ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hBM : 1 ≤ b * (M : ℝ)) (hM : 2 ≤ M)
    (hscaleYes : a * (2 * (2 : ℝ) ^ A + 1) ≤ (D : ℝ) * eta)
    (hscaleNo : 2 * (2 : ℝ) ^ A ≤ (D : ℝ) * eta) :
    UniqueGames.DKKMS.GapReduces
      (fixedAlphabetBLCYes A (a + eta))
      (fixedAlphabetBLCNo A (b - eta))
      (GapISYes a) (GapISNo b) := by
  exact (sizedGapReduction_fixedAlphabet_weightOnly_loopless
    ha hb hBM hM hscaleYes hscaleNo).toGapReduces

end
end UniqueGames.KMS
