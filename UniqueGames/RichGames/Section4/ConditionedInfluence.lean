import UniqueGames.RichGames.RestrictionEstimates
import Slice.SymmetricGroup.TwoToOneFourthMoment
import Probability.Events.MomentTail

/-!
# Fourth moments and tails of conditioned influences

For a fixed fibre `{i, i'} ↦ j`, delete the pair and work on the uniform space of
reduced two-to-one maps. The influence of the restricted truncation is pseudo-random
at degree `2d` by Lemma 4.8. Applying Theorem 2.13, interpolating the moments of
that same influence function and then applying Markov gives Lemma 4.9. The
finite-dimension bound applies when `2(n - 1) ≤ 2^(76d)`. For `d ≤ 1` the
range is limited only by `4d ≤ n - 1`.
-/

namespace UniqueGames.RichGames

open Finset Slice.SymmetricGroup
open scoped BigOperators

noncomputable section

/-- The restricted influence at the paired coordinate after inserting the fixed fibre. -/
def condInsertInfluence {m n : ℕ} [NeZero m] {i i' : Fin (2 * n)} {j : Fin n}
    (hii' : i ≠ i') (g : LongCodeRealFunc m (2 * n))
    (ρ : TwoToOne (Fin (2 * (n - 1))) (Fin (n - 1))) : ℝ :=
  longCodeInfluence (restrict g (condMapInsert (j := j) ρ hii').1) j

/-- Transfer the finite-range moment bound to the degree and dimension of the
conditioned influence used in Lemma 4.9. -/
theorem conditionedFourthMomentBound_of_small_degree_or_dimension {n d : ℕ}
    (hsize : d ≤ 1 ∨ 2 * (n - 1) ≤ 2 ^ (76 * d)) :
    TwoToOneFourthMomentBound (n - 1) (2 * d) := by
  apply twoToOneFourthMomentBound_of_small_degree_or_dimension
  rcases hsize with hd | hn
  · exact Or.inl (by omega)
  · exact Or.inr (by simpa only [show 38 * (2 * d) = 76 * d by omega] using hn)

/-- Fourth moment of the conditioned influence with the squared Lemma 4.8 error retained. -/
theorem condInsert_truncLowDegree_fourth_moment_le_of_fourthMomentBound
    (m : ℕ) [NeZero m] (hm : 2 ≤ m) (K : ℝ) (hK : 0 < K) (d : ℕ) :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ n : ℕ, 4 * d ≤ n - 1 → TwoToOneFourthMomentBound (n - 1) (2 * d) →
        ∀ {i i' : Fin (2 * n)} {j : Fin n} (hii' : i ≠ i') (f : LongCodeRealFunc m (2 * n)),
          let g := truncLowDegree m n K d f
          let G := condInsertInfluence (j := j) hii' g
          Probability.avg (fun ρ => G ρ ^ 4) ≤ 2 ^ (160 * (2 * d) ^ 2) *
            (C * Probability.avg (fun ρ => G ρ ^ 2) +
              C' / ((n : ℝ) + 1) * Probability.avg (fun z => g z ^ 4)) ^ 2 := by
  obtain ⟨C, C', hC, hC', hpr⟩ := condInsert_influence_isPseudoRandom m hm K hK d
  refine ⟨C, C', hC, hC', ?_⟩
  intro n hn hsize i i' j hii' f g G
  have hg : ∀ z, ¬ IsRoughlyBalanced m n K z → g z = 0 := by
    intro z hz
    simp [g, truncLowDegree, mem_balancedSet, hz]
  have hpr' := hpr n i i' j hii' g hg
  rw [condMaps_average_reindex hii'] at hpr'
  have hdeg : G ∈ twoToOneDegreeLE (n - 1) (2 * d) :=
    condInsert_truncLowDegree_influence_mem_degreeLE (j := j) hii' (by omega) K f
  exact hsize (by omega) G hdeg hpr'

/-- A conditional tail can be counted over the full maps subject to the pair constraint,
or measured as an event over the uniform reduced maps. -/
theorem condMaps_tail_eq_eventProb_condInsertInfluence
    {m n : ℕ} [NeZero m] {i i' : Fin (2 * n)} {j : Fin n}
    (hii' : i ≠ i') (g : LongCodeRealFunc m (2 * n)) (δ : ℝ) :
    (((condMaps n i i' j).filter fun π =>
      δ ≤ longCodeInfluence (restrict g π) j).card : ℝ) / ((condMaps n i i' j).card : ℝ) =
      Probability.eventProb (fun ρ => δ ≤ condInsertInfluence hii' g (j := j) ρ) := by
  classical
  rw [← Finset.sum_boole (R := ℝ), condMaps_average_reindex hii']
  rfl

/-- Lemma 4.9 from the two-to-one fourth-moment estimate, with the original
outer-influence fourth powers and an explicit squared finite-size error. -/
theorem condFraction_truncLowDegree_le_of_fourthMomentBound
    (m : ℕ) [NeZero m] (hm : 2 ≤ m) (K : ℝ) (hK : 0 < K) (d : ℕ) :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ n : ℕ, 4 * d ≤ n - 1 → TwoToOneFourthMomentBound (n - 1) (2 * d) →
        ∀ δ : ℝ, 0 < δ → ∀ {i i' : Fin (2 * n)} {j : Fin n}, i ≠ i' →
        ∀ f : LongCodeRealFunc m (2 * n),
          let g := truncLowDegree m n K d f
          (((condMaps n i i' j).filter fun π =>
            δ ≤ longCodeInfluence (restrict g π) j).card : ℝ) / ((condMaps n i i' j).card : ℝ)
          ≤ C / δ ^ 4 * (longCodeInfluence g i ^ 4 + longCodeInfluence g i' ^ 4) +
            C' / (δ ^ 4 * ((n : ℝ) + 1) ^ 2) * (Probability.avg (fun z => g z ^ 4)) ^ 2 := by
  classical
  obtain ⟨C₄, C₄', hC₄, hC₄', hfour⟩ :=
    condInsert_truncLowDegree_fourth_moment_le_of_fourthMomentBound m hm K hK d
  obtain ⟨Cinf, hCinf, hInf⟩ := influence_restrict_le m K hK
  let H : ℝ := 2 ^ (160 * (2 * d) ^ 2)
  let Cmain : ℝ := 512 * H ^ 3 * C₄ ^ 6 * Cinf ^ 4
  let Cerror : ℝ := 4 * H * C₄' ^ 2
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨Cmain, Cerror, by dsimp [Cmain]; positivity, by dsimp [Cerror]; positivity, ?_⟩
  intro n hn hsize δ hδ i i' j hii' f g
  let G := condInsertInfluence (j := j) hii' g
  let A : ℝ := Probability.avg G
  let B : ℝ := Probability.avg (fun ρ => G ρ ^ 2)
  let D : ℝ := Probability.avg (fun ρ => G ρ ^ 4)
  let V : ℝ := Probability.avg (fun z => g z ^ 4)
  let u : ℝ := longCodeInfluence g i
  let v : ℝ := longCodeInfluence g i'
  let e : ℝ := C₄' / ((n : ℝ) + 1) * V
  have hG : ∀ ρ, 0 ≤ G ρ := fun _ => longCodeInfluence_nonneg _ _
  have hB : 0 ≤ B := Probability.avg_nonneg (fun ρ => sq_nonneg (G ρ))
  have hV : 0 ≤ V := Probability.avg_nonneg (fun _ => by positivity)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hD : D ≤ H * (C₄ * B + e) ^ 2 := hfour n hn hsize hii' f
  have hinterp : B ^ 3 ≤ A ^ 2 * D :=
    Probability.avg_sq_pow_three_le_avg_one_sq_mul_avg_four G hG
  have hg : ∀ z, ¬ IsRoughlyBalanced m n K z → g z = 0 := by
    intro z hz
    simp [g, truncLowDegree, mem_balancedSet, hz]
  have hAle : A ≤ Cinf * (u + v) := by
    have hA := hInf n g hg j i i' hii'
    change (∑ π ∈ condMaps n i i' j, longCodeInfluence (restrict g π) j) /
      ((condMaps n i i' j).card : ℝ) ≤ Cinf * (u + v) at hA
    rw [condMaps_average_reindex hii'] at hA
    exact hA
  have hsplit : D ≤ Cmain * (u ^ 4 + v ^ 4) + 4 * H * e ^ 2 :=
    Probability.fourthMoment_le_of_interpolation_add (Probability.avg_nonneg hG) hB
      (longCodeInfluence_nonneg g i) (longCodeInfluence_nonneg g i') hC₄.le hH.le he hAle hinterp hD
  have herror : 4 * H * e ^ 2 = Cerror / ((n : ℝ) + 1) ^ 2 * V ^ 2 := by
    dsimp only [Cerror, e]
    rw [mul_pow, div_pow]
    ring
  have hDfinal : D ≤ Cmain * (u ^ 4 + v ^ 4) + Cerror / ((n : ℝ) + 1) ^ 2 * V ^ 2 := by
    rw [herror] at hsplit
    exact hsplit
  have htail : Probability.eventProb (fun ρ => δ ≤ G ρ) ≤ D / δ ^ 4 := by
    simpa only [abs_of_nonneg (hG _)] using Probability.eventProb_ge_le_avg_pow_div G hδ 4
  rw [condMaps_tail_eq_eventProb_condInsertInfluence hii' g δ]
  calc
    _ ≤ D / δ ^ 4 := htail
    _ ≤ (Cmain * (u ^ 4 + v ^ 4) + Cerror / ((n : ℝ) + 1) ^ 2 * V ^ 2) / δ ^ 4 :=
      div_le_div_of_nonneg_right hDfinal (by positivity)
    _ = Cmain / δ ^ 4 * (u ^ 4 + v ^ 4) + Cerror / (δ ^ 4 * ((n : ℝ) + 1) ^ 2) * V ^ 2 := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- Specialization to the verified two-to-one fourth-moment range. -/
theorem condInsert_truncLowDegree_fourth_moment_le_of_small_degree_or_dimension
    (m : ℕ) [NeZero m] (hm : 2 ≤ m) (K : ℝ) (hK : 0 < K) (d : ℕ) :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ n : ℕ, 4 * d ≤ n - 1 → (d ≤ 1 ∨ 2 * (n - 1) ≤ 2 ^ (76 * d)) →
        ∀ {i i' : Fin (2 * n)} {j : Fin n} (hii' : i ≠ i') (f : LongCodeRealFunc m (2 * n)),
          let g := truncLowDegree m n K d f
          let G := condInsertInfluence (j := j) hii' g
          Probability.avg (fun ρ => G ρ ^ 4) ≤ 2 ^ (160 * (2 * d) ^ 2) *
            (C * Probability.avg (fun ρ => G ρ ^ 2) +
              C' / ((n : ℝ) + 1) * Probability.avg (fun z => g z ^ 4)) ^ 2 := by
  obtain ⟨C, C', hC, hC', h⟩ := condInsert_truncLowDegree_fourth_moment_le_of_fourthMomentBound m hm K hK d
  exact ⟨C, C', hC, hC', fun n hn hsize => h n hn (conditionedFourthMomentBound_of_small_degree_or_dimension hsize)⟩

/-- Specialization to the verified two-to-one fourth-moment range. -/
theorem condFraction_truncLowDegree_le_of_small_degree_or_dimension
    (m : ℕ) [NeZero m] (hm : 2 ≤ m) (K : ℝ) (hK : 0 < K) (d : ℕ) :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ n : ℕ, 4 * d ≤ n - 1 → (d ≤ 1 ∨ 2 * (n - 1) ≤ 2 ^ (76 * d)) →
        ∀ δ : ℝ, 0 < δ → ∀ {i i' : Fin (2 * n)} {j : Fin n}, i ≠ i' →
        ∀ f : LongCodeRealFunc m (2 * n),
          let g := truncLowDegree m n K d f
          (((condMaps n i i' j).filter fun π =>
            δ ≤ longCodeInfluence (restrict g π) j).card : ℝ) / ((condMaps n i i' j).card : ℝ)
          ≤ C / δ ^ 4 * (longCodeInfluence g i ^ 4 + longCodeInfluence g i' ^ 4) +
            C' / (δ ^ 4 * ((n : ℝ) + 1) ^ 2) * (Probability.avg (fun z => g z ^ 4)) ^ 2 := by
  obtain ⟨C, C', hC, hC', h⟩ := condFraction_truncLowDegree_le_of_fourthMomentBound m hm K hK d
  exact ⟨C, C', hC, hC', fun n hn hsize => h n hn (conditionedFourthMomentBound_of_small_degree_or_dimension hsize)⟩

end

end UniqueGames.RichGames
