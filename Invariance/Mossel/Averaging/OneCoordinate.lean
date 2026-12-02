import Invariance.Mossel.Averaging.CoordinateMarginal

/-!
# Mossel's one-coordinate averaging lemma

This file states the one-coordinate form of Lemma 6.7 of Mossel, "Gaussian bounds for noise
correlation of functions" (the averaging lemma), with the active factors chosen from the
coordinate-influence threshold. If at most `r` factors have influence above `η`, `r`-wise
independence evaluates those active factors exactly and the inactive factors contribute at most
`|J| sqrt η`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

variable {Base J A : Type*}
variable [Fintype Base] [Fintype J] [Fintype A] [DecidableEq J] [DecidableEq A]

/-- Factors whose one-coordinate influence exceeds the averaging threshold. -/
def highInfluenceFactorSet
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass (J → A))
    (F : J → Base × A → ℝ) (η : ℝ) : Finset J :=
  (Finset.univ : Finset J).filter fun j : J =>
    η < coordinateInfluence Pbase (coordinateMarginal Pfiber j) (F j)

/-- Outside the high-influence factor set, the coordinate influence is at most the threshold. -/
theorem coordinateInfluence_le_of_mem_compl_highInfluenceFactorSet
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass (J → A))
    (F : J → Base × A → ℝ) {η : ℝ} {j : J}
    (hj : j ∈ (highInfluenceFactorSet Pbase Pfiber F η)ᶜ) :
    coordinateInfluence Pbase (coordinateMarginal Pfiber j) (F j) ≤ η := by
  have hj_not : j ∉ highInfluenceFactorSet Pbase Pfiber F η := by
    simpa using hj
  exact le_of_not_gt fun hgt =>
    hj_not (by simp [highInfluenceFactorSet, hgt])

/--
One-coordinate form of Mossel's Lemma 6.7, with the active set defined by the influence
threshold. The hypothesis `hcard` is the condition of the lemma that at most `r` factors have
influence above `η` on this coordinate.
-/
theorem abs_avg_baseFiberFactor_sub_avg_baseFiberAveragedProduct_le_card_sqrt_of_highInfluenceCard
    (Pbase : FiniteProbabilityMass Base)
    (Pfiber : FiniteProbabilityMass (J → A)) {r : ℕ}
    (hPfiber : rWiseIndependentUpTo Pfiber r)
    (F : J → Base × A → ℝ)
    (hF : ∀ j : J, ∀ z : Base × A, 0 ≤ F j z ∧ F j z ≤ 1)
    {η : ℝ}
    (hcard : (highInfluenceFactorSet Pbase Pfiber F η).card ≤ r) :
    |(productMass Pbase Pfiber).avg
        (indexedPointwiseProduct (baseFiberFactor F)) -
      (productMass Pbase Pfiber).avg (baseFiberAveragedProduct Pfiber F)|
      ≤ (Fintype.card J : ℝ) * Real.sqrt η := by
  exact
    abs_avg_baseFiberFactor_sub_avg_baseFiberAveragedProduct_le_card_sqrt_of_influence
      Pbase Pfiber hPfiber hcard F hF
      (fun j hj =>
        coordinateInfluence_le_of_mem_compl_highInfluenceFactorSet
          Pbase Pfiber F hj)

section TwoFunction

variable (Pbase : FiniteProbabilityMass Base)
variable (Pfiber : FiniteProbabilityMass (Fin 2 → A))
variable (F : Fin 2 → Base × A → ℝ)

/--
Two-function active-set count used in the relaxed `k = 2` proof: if the
minimum of the two coordinate influences is at most `η`, then at most one of
the two factors is active above threshold `η`.
-/
theorem highInfluenceFactorSet_fin_two_card_le_one_of_min_le
    {η : ℝ}
    (hmin :
      min
          (coordinateInfluence Pbase (coordinateMarginal Pfiber (0 : Fin 2)) (F 0))
          (coordinateInfluence Pbase (coordinateMarginal Pfiber (1 : Fin 2)) (F 1))
        ≤ η) :
    (highInfluenceFactorSet Pbase Pfiber F η).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro a ha b hb
  let I : Fin 2 → ℝ := fun j =>
    coordinateInfluence Pbase (coordinateMarginal Pfiber j) (F j)
  have hgt_of_mem :
      ∀ j : Fin 2, j ∈ highInfluenceFactorSet Pbase Pfiber F η → η < I j := by
    intro j hj
    simpa [highInfluenceFactorSet, I] using hj
  have ha_gt : η < I a := hgt_of_mem a ha
  have hb_gt : η < I b := hgt_of_mem b hb
  fin_cases a <;> fin_cases b
  · rfl
  · have hmin_lt : η < min (I 0) (I 1) := lt_min ha_gt hb_gt
    exact False.elim ((not_lt_of_ge (by simpa [I] using hmin)) hmin_lt)
  · have hmin_lt : η < min (I 0) (I 1) := lt_min hb_gt ha_gt
    exact False.elim ((not_lt_of_ge (by simpa [I] using hmin)) hmin_lt)
  · rfl

/--
One-coordinate relaxed averaging in the two-function case, the `k = 2` case of Mossel's
Lemma 6.7: if at least one of the two factors has coordinate influence at most `η`, then
averaging this coordinate changes the product expectation by at most `2 sqrt η`.
-/
theorem abs_avg_baseFiberFactor_sub_avg_baseFiberAveragedProduct_le_two_sqrt_of_min_influence
    (hPfiber : rWiseIndependentUpTo Pfiber 1)
    (hF : ∀ j : Fin 2, ∀ z : Base × A, 0 ≤ F j z ∧ F j z ≤ 1)
    {η : ℝ}
    (hmin :
      min
          (coordinateInfluence Pbase (coordinateMarginal Pfiber (0 : Fin 2)) (F 0))
          (coordinateInfluence Pbase (coordinateMarginal Pfiber (1 : Fin 2)) (F 1))
        ≤ η) :
    |(productMass Pbase Pfiber).avg
        (indexedPointwiseProduct (baseFiberFactor F)) -
      (productMass Pbase Pfiber).avg (baseFiberAveragedProduct Pfiber F)|
      ≤ 2 * Real.sqrt η := by
  have hcard :
      (highInfluenceFactorSet Pbase Pfiber F η).card ≤ 1 :=
    highInfluenceFactorSet_fin_two_card_le_one_of_min_le
      Pbase Pfiber F hmin
  have h :=
    abs_avg_baseFiberFactor_sub_avg_baseFiberAveragedProduct_le_card_sqrt_of_highInfluenceCard
      Pbase Pfiber hPfiber F hF hcard
  simpa using h

/--
If at least one of the two factors is above the threshold, the complement of
the high-influence set has size at most one.
-/
theorem highInfluenceFactorSet_fin_two_compl_card_le_one_of_exists_high
    {η : ℝ}
    (hhigh : ∃ j : Fin 2,
      η < coordinateInfluence Pbase (coordinateMarginal Pfiber j) (F j)) :
    ((highInfluenceFactorSet Pbase Pfiber F η)ᶜ).card ≤ 1 := by
  rcases hhigh with ⟨j, hj_high⟩
  have hj_mem : j ∈ highInfluenceFactorSet Pbase Pfiber F η := by
    simp [highInfluenceFactorSet, hj_high]
  refine Finset.card_le_one.mpr ?_
  intro a ha b hb
  by_contra hne
  fin_cases a <;> fin_cases b
  · exact hne rfl
  · fin_cases j
    · have hnot : (0 : Fin 2) ∉ highInfluenceFactorSet Pbase Pfiber F η := by
        simpa using ha
      exact hnot hj_mem
    · have hnot : (1 : Fin 2) ∉ highInfluenceFactorSet Pbase Pfiber F η := by
        simpa using hb
      exact hnot hj_mem
  · fin_cases j
    · have hnot : (0 : Fin 2) ∉ highInfluenceFactorSet Pbase Pfiber F η := by
        simpa using hb
      exact hnot hj_mem
    · have hnot : (1 : Fin 2) ∉ highInfluenceFactorSet Pbase Pfiber F η := by
        simpa using ha
      exact hnot hj_mem
  · exact hne rfl

/--
Selected-coordinate two-function averaging. If one factor has influence above `η` and the
minimum of the two influences is at most `η`, then exactly one factor needs to be replaced, so the
one-coordinate error is at most `sqrt η`. This is the constant used in the relaxed `k = 2`
truncation estimate.
-/
theorem abs_avg_baseFiberFactor_sub_avg_baseFiberAveragedProduct_le_sqrt_of_min_influence_of_exists_high
    (hPfiber : rWiseIndependentUpTo Pfiber 1)
    (hF : ∀ j : Fin 2, ∀ z : Base × A, 0 ≤ F j z ∧ F j z ≤ 1)
    {η : ℝ}
    (hmin :
      min
          (coordinateInfluence Pbase (coordinateMarginal Pfiber (0 : Fin 2)) (F 0))
          (coordinateInfluence Pbase (coordinateMarginal Pfiber (1 : Fin 2)) (F 1))
        ≤ η)
    (hhigh : ∃ j : Fin 2,
      η < coordinateInfluence Pbase (coordinateMarginal Pfiber j) (F j)) :
    |(productMass Pbase Pfiber).avg
        (indexedPointwiseProduct (baseFiberFactor F)) -
      (productMass Pbase Pfiber).avg (baseFiberAveragedProduct Pfiber F)|
      ≤ Real.sqrt η := by
  let s := highInfluenceFactorSet Pbase Pfiber F η
  have hcard :
      s.card ≤ 1 := by
    simpa [s] using
      highInfluenceFactorSet_fin_two_card_le_one_of_min_le
        Pbase Pfiber F hmin
  have hinactive :
      ∀ j : Fin 2, j ∈ sᶜ →
        coordinateInfluence Pbase (coordinateMarginal Pfiber j) (F j) ≤ η := by
    intro j hj
    exact coordinateInfluence_le_of_mem_compl_highInfluenceFactorSet
      Pbase Pfiber F (by simpa [s] using hj)
  have hinactive_l2 :
      ∀ j : Fin 2, j ∈ sᶜ →
        (productMass Pbase Pfiber).secondMoment
          (fun z : Base × (Fin 2 → A) =>
            baseFiberFactor F j z - baseFiberAverageFactor Pfiber F j z)
          ≤ η := by
    intro j hj
    rw [baseFiberAverageFactor_secondMoment_eq_coordinateInfluence]
    exact hinactive j hj
  have hbase :=
    abs_avg_baseFiberFactor_sub_avg_baseFiberAveragedProduct_le_inactive_card_sqrt
      Pbase Pfiber hPfiber (s := s) hcard F hF hinactive_l2
  have hcompl_card :
      (sᶜ.card : ℝ) ≤ 1 := by
    have hnat :
        sᶜ.card ≤ 1 := by
      simpa [s] using
        highInfluenceFactorSet_fin_two_compl_card_le_one_of_exists_high
          Pbase Pfiber F hhigh
    exact_mod_cast hnat
  calc
    |(productMass Pbase Pfiber).avg
        (indexedPointwiseProduct (baseFiberFactor F)) -
      (productMass Pbase Pfiber).avg (baseFiberAveragedProduct Pfiber F)|
        ≤ (sᶜ.card : ℝ) * Real.sqrt η := hbase
    _ ≤ 1 * Real.sqrt η :=
        mul_le_mul_of_nonneg_right hcompl_card (Real.sqrt_nonneg η)
    _ = Real.sqrt η := by ring

end TwoFunction

end FiniteProbabilityMass

end

end Invariance.Mossel
