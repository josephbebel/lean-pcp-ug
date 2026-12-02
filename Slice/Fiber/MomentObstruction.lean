import Slice.Fiber.ProfileIntersections

/-!
# The first two fiber moments do not determine the coordinate profile norm

Two left-compressed families of eleven triples on seven coordinates have
the same sum and sum of squares of their fiber counts. Their coordinate
profiles have different squared norms.
-/

namespace Slice

open scoped BigOperators

/-- An eleven-triple family in which all triples contain zero. -/
def fiberMomentWitnessA : Finset (Slice 7 3) :=
  {⟨{0, 1, 2}, by decide⟩, ⟨{0, 1, 3}, by decide⟩, ⟨{0, 1, 4}, by decide⟩,
    ⟨{0, 1, 5}, by decide⟩, ⟨{0, 1, 6}, by decide⟩, ⟨{0, 2, 3}, by decide⟩,
    ⟨{0, 2, 4}, by decide⟩, ⟨{0, 2, 5}, by decide⟩, ⟨{0, 2, 6}, by decide⟩,
    ⟨{0, 3, 4}, by decide⟩, ⟨{0, 3, 5}, by decide⟩}

/-- All triples in the first five positions, together with `{0, 1, 5}`. -/
def fiberMomentWitnessB : Finset (Slice 7 3) :=
  {⟨{0, 1, 2}, by decide⟩, ⟨{0, 1, 3}, by decide⟩, ⟨{0, 1, 4}, by decide⟩,
    ⟨{0, 1, 5}, by decide⟩, ⟨{0, 2, 3}, by decide⟩, ⟨{0, 2, 4}, by decide⟩,
    ⟨{0, 3, 4}, by decide⟩, ⟨{1, 2, 3}, by decide⟩, ⟨{1, 2, 4}, by decide⟩,
    ⟨{1, 3, 4}, by decide⟩, ⟨{2, 3, 4}, by decide⟩}

theorem fiberMomentWitnessA_leftCompressed : LeftCompressed fiberMomentWitnessA := by
  unfold LeftCompressed
  decide

theorem fiberMomentWitnessB_leftCompressed : LeftCompressed fiberMomentWitnessB := by
  unfold LeftCompressed
  decide

theorem fiberMomentWitnesses_first_moments :
    (∑ F : Slice 7 2, fiberCount (by decide : 0 < 3) fiberMomentWitnessA F) = 33 ∧
      (∑ F : Slice 7 2, fiberCount (by decide : 0 < 3) fiberMomentWitnessB F) = 33 := by
  decide

theorem fiberMomentWitnesses_second_moments :
    (∑ F : Slice 7 2, fiberCount (by decide : 0 < 3) fiberMomentWitnessA F ^ 2) = 99 ∧
      (∑ F : Slice 7 2, fiberCount (by decide : 0 < 3) fiberMomentWitnessB F ^ 2) = 99 := by
  decide

theorem sum_sq_conditionalExpectation_indicator_seven_three (U : Finset (Slice 7 3)) :
    (∑ i : Fin 7, conditionalExpectation (indicator U) i ^ 2) =
      ((∑ i : Fin 7, ((U.filter (fun S => i ∈ S.val)).card ^ 2) : ℕ) : ℝ) / 225 := by
  simp_rw [conditionalExpectation_indicator_eq_card_filter (by decide : 0 < 3) (by decide : 3 ≤ 7),
    div_pow, ← Finset.sum_div]
  push_cast
  norm_num [Nat.choose]

theorem fiberMomentWitnesses_profile_norms :
    (∑ i : Fin 7, conditionalExpectation (indicator fiberMomentWitnessA) i ^ 2) = 209 / 225 ∧
      (∑ i : Fin 7, conditionalExpectation (indicator fiberMomentWitnessB) i ^ 2) = 207 / 225 := by
  have hA : (∑ i : Fin 7, ((fiberMomentWitnessA.filter (fun S => i ∈ S.val)).card ^ 2)) = 209 :=
    by decide
  have hB : (∑ i : Fin 7, ((fiberMomentWitnessB.filter (fun S => i ∈ S.val)).card ^ 2)) = 207 :=
    by decide
  simp_rw [sum_sq_conditionalExpectation_indicator_seven_three, hA, hB]
  norm_num

theorem exists_leftCompressed_same_fiberMoments_different_profileNorm :
    ∃ U V : Finset (Slice 7 3), LeftCompressed U ∧ LeftCompressed V ∧
      (∑ F : Slice 7 2, fiberCount (by decide : 0 < 3) U F) =
        (∑ F : Slice 7 2, fiberCount (by decide : 0 < 3) V F) ∧
      (∑ F : Slice 7 2, fiberCount (by decide : 0 < 3) U F ^ 2) =
        (∑ F : Slice 7 2, fiberCount (by decide : 0 < 3) V F ^ 2) ∧
      (∑ i : Fin 7, conditionalExpectation (indicator U) i ^ 2) ≠
        (∑ i : Fin 7, conditionalExpectation (indicator V) i ^ 2) := by
  refine ⟨fiberMomentWitnessA, fiberMomentWitnessB, fiberMomentWitnessA_leftCompressed,
    fiberMomentWitnessB_leftCompressed, ?_, ?_, ?_⟩
  · rw [fiberMomentWitnesses_first_moments.1, fiberMomentWitnesses_first_moments.2]
  · rw [fiberMomentWitnesses_second_moments.1, fiberMomentWitnesses_second_moments.2]
  · rw [fiberMomentWitnesses_profile_norms.1, fiberMomentWitnesses_profile_norms.2]
    norm_num

end Slice
