import UniqueGames.KMS.BiasedLongCode.FriedgutRounding
import Boolean.PBiased.LowDegreeInfluence
import Mathlib.Tactic

/-!
# KMS: from the p-biased Friedgut junta to the `3/4`-threshold family

In Appendix B of Khot–Minzer–Safra (KMS), *On Independent Sets, 2-to-2 Games and Grassmann
Graphs*, a monotone family `F` is approximated by a junta using Friedgut's theorem for the
`q`-biased measure, and then replaced by the family `[F]_{3/4}` of points whose restriction to
the junta has at least `3/4` of its extensions in `F`. This file combines the `p`-biased Friedgut
theorem at accuracy `ε/20` with the comparison of conditional-majority families, and proves that
`[F]_{3/4}` is `ε/4`-close to `F`, is nonempty, and depends only on the junta coordinates
(Claims B.10 and B.11).
-/

open scoped BigOperators symmDiff
open BigOperators Finset

namespace UniqueGames.KMS
namespace PBiasedFriedgutRounding

open FriedgutRounding
open Boolean.PBiasedLowDegreeInfluence
open Boolean.PBiasedHypercontractivity
open Boolean.RussoMargulis

noncomputable section

/-- Friedgut junta with `3/4`-threshold rounding: if `0 < q < 1`, `ε > 0` and `F` has `q`-biased
weight at least `ε/2`, there is a set `J` of coordinates with `|J| ≤ C(q)^(20 · as_q(F)/ε)`,
where `C(q)` is the base `OuterSelection.friedgutBase q` written out, such that the threshold
family `[F]_{3/4}` on `J` is within `q`-biased distance `ε/4` of `F`, is nonempty, and depends
only on the coordinates in `J`. -/
theorem exists_pBiasedFriedgutThreeQuarterJunta
    {n : ℕ} (q ε : ℝ) (F : Finset (Boolean.BooleanCube n))
    (hq0 : 0 < q) (hq1 : q < 1) (hε : 0 < ε)
    (hF : ε / 2 ≤ biasedFamilyWeight n q F) :
    ∃ J : Finset (Fin n),
      biasedFamilyWeight n q
          (F ∆ cubeThresholdFamily n J q F (3 / 4 : ℝ)) ≤ ε / 4 ∧
      (J.card : ℝ) ≤
        (((max 1 ((8 * q * (1 - q)) ^ (2 : ℕ))) * Real.exp 3) *
          ((pBiasedHypercontractiveEta q 4)⁻¹ ^
            (4 * (8 * q * (1 - q) + 1)))) ^
          (20 * averageSensitivity n q F / ε) ∧
      (cubeThresholdFamily n J q F (3 / 4 : ℝ)).Nonempty ∧
      ∀ ⦃x y : Boolean.BooleanCube n⦄,
        (∀ i ∈ J, x i = y i) →
          (x ∈ cubeThresholdFamily n J q F (3 / 4 : ℝ) ↔
            y ∈ cubeThresholdFamily n J q F (3 / 4 : ℝ)) := by
  obtain ⟨J, G, herror, hcard, hdepends⟩ :=
    exists_pBiasedFriedgutJunta q (ε / 20) F hq0 hq1 (by positivity)
  have hhalf_compare := biasedFamilyWeight_symmDiff_cubeThreshold_le_of_junta
    n J q F G hq0.le hq1.le hdepends
  have hhalf :
      biasedFamilyWeight n q
          (F ∆ cubeThresholdFamily n J q F (1 / 2 : ℝ)) ≤ ε / 20 :=
    hhalf_compare.trans herror
  have hclose := majorityThreeQuarter_close_cube n J q F (ε / 20)
    hq0.le hq1.le hhalf
  have hclose' :
      biasedFamilyWeight n q
          (F ∆ cubeThresholdFamily n J q F (3 / 4 : ℝ)) ≤ ε / 4 := by
    nlinarith [hclose]
  have hnonempty := majorityThreeQuarter_nonempty_cube n J q F ε
    hq0.le hq1.le hε hF hhalf
  have hcard' :
      (J.card : ℝ) ≤
        (((max 1 ((8 * q * (1 - q)) ^ (2 : ℕ))) * Real.exp 3) *
          ((pBiasedHypercontractiveEta q 4)⁻¹ ^
            (4 * (8 * q * (1 - q) + 1)))) ^
          (20 * averageSensitivity n q F / ε) := by
    have hexp : averageSensitivity n q F / (ε / 20) =
        20 * averageSensitivity n q F / ε := by
      field_simp [ne_of_gt hε]
    calc
      (J.card : ℝ) ≤
          (((max 1 ((8 * q * (1 - q)) ^ (2 : ℕ))) * Real.exp 3) *
            ((pBiasedHypercontractiveEta q 4)⁻¹ ^
              (4 * (8 * q * (1 - q) + 1)))) ^
            (averageSensitivity n q F / (ε / 20)) := hcard
      _ = _ := by rw [hexp]
  have hdepends' :
      ∀ ⦃x y : Boolean.BooleanCube n⦄,
        (∀ i ∈ J, x i = y i) →
          (x ∈ cubeThresholdFamily n J q F (3 / 4 : ℝ) ↔
            y ∈ cubeThresholdFamily n J q F (3 / 4 : ℝ)) := by
    intro x y hxy
    have hinside :
        (cubeSplitEquiv n J x).1 = (cubeSplitEquiv n J y).1 := by
      funext i
      have hx :
          x (i : Fin n) = (cubeSplitEquiv n J x).1 i := by
        simpa using
          (cubeSplitEquiv_symm_apply_mem n J
            (a := (cubeSplitEquiv n J x).1)
            (b := (cubeSplitEquiv n J x).2)
            (i : Fin n) (Finset.mem_coe.mp i.property))
      have hy :
          y (i : Fin n) = (cubeSplitEquiv n J y).1 i := by
        simpa using
          (cubeSplitEquiv_symm_apply_mem n J
            (a := (cubeSplitEquiv n J y).1)
            (b := (cubeSplitEquiv n J y).2)
            (i : Fin n) (Finset.mem_coe.mp i.property))
      rw [← hx, ← hy]
      exact hxy (i : Fin n) (Finset.mem_coe.mp i.property)
    have hmemx :
        x ∈ cubeThresholdFamily n J q F (3 / 4 : ℝ) ↔
          cubeSplitEquiv n J x ∈
            thresholdFamily (cubeOutsideWeight n J q)
              (cubeSplitFamily n J F) (3 / 4 : ℝ) := by
      have hmem := mem_cubeSplitFamily n J
        (cubeThresholdFamily n J q F (3 / 4 : ℝ)) x
      rw [cubeSplitFamily_cubeThresholdFamily] at hmem
      exact hmem.symm
    have hmemy :
        y ∈ cubeThresholdFamily n J q F (3 / 4 : ℝ) ↔
          cubeSplitEquiv n J y ∈
            thresholdFamily (cubeOutsideWeight n J q)
              (cubeSplitFamily n J F) (3 / 4 : ℝ) := by
      have hmem := mem_cubeSplitFamily n J
        (cubeThresholdFamily n J q F (3 / 4 : ℝ)) y
      rw [cubeSplitFamily_cubeThresholdFamily] at hmem
      exact hmem.symm
    rw [hmemx, hmemy, thresholdFamily_mem, thresholdFamily_mem, hinside]
  exact ⟨J, hclose', hcard', hnonempty, hdepends'⟩

end
end PBiasedFriedgutRounding
end UniqueGames.KMS
