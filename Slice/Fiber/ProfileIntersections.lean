import ForMathlib.Combinatorics.IncidenceProducts
import Slice.Conditional.Expectation
import Slice.Conditional.MeanIndicator
import Slice.Fiber.ThresholdCharacterization

/-!
# Exact intersection formulas for coordinate profiles

The coordinate profile of a slice family records its density conditional
on each coordinate being present. Its squared norm is a normalized sum of
pairwise intersection sizes. For left-compressed families it can also be
computed by intersecting the initial segments on pairs of fibers.
-/

namespace Slice

open scoped BigOperators

noncomputable section

variable {n r : ℕ}

theorem conditionalExpectation_indicator_eq_card_filter (hr : 0 < r) (hrn : r ≤ n)
    (U : Finset (Slice n r)) (i : Fin n) :
    conditionalExpectation (indicator U) i =
      ((U.filter (fun S => i ∈ S.val)).card : ℝ) / (n - 1).choose (r - 1) := by
  rw [← conditionalMean_eq_conditionalExpectation hr hrn, conditionalMean_indicator hr hrn,
    card_slices_containing hr]

/-- The coordinates added to a fiber base at ranks strictly below its
threshold. -/
def thresholdPositions (hr : 0 < r) (U : Finset (Slice n r)) (F : Slice n (r - 1)) :
    Finset (Fin n) :=
  Finset.univ.filter (fun i => i ∉ F.val ∧ fiberRank F i < fiberCount hr U F)

/-- Erasing a fixed position is a bijection from the members of a
left-compressed family containing it to the fibers whose threshold includes it. -/
theorem card_filter_mem_thresholdPositions (hr : 0 < r) (U : Finset (Slice n r))
    (hU : LeftCompressed U) (i : Fin n) :
    (Finset.univ.filter (fun F => i ∈ thresholdPositions hr U F)).card =
      (U.filter (fun S => i ∈ S.val)).card := by
  classical
  symm
  refine Finset.card_bij
    (fun S hS => ⟨S.val.erase i, by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hS).2, S.property]⟩) ?_ ?_ ?_
  · intro S hS
    obtain ⟨hSU, hi⟩ := Finset.mem_filter.mp hS
    let F : Slice n (r - 1) := ⟨S.val.erase i, by rw [Finset.card_erase_of_mem hi, S.property]⟩
    have hnot : i ∉ F.val := by simp [F]
    have hback : fiberMember hr F i hnot = S :=
      Subtype.ext (Finset.insert_erase hi)
    have hlt := (leftCompressed_threshold_characterization hr U hU F i hnot).1
      (hback.symm ▸ hSU)
    change F ∈ _
    simpa [thresholdPositions] using And.intro hnot hlt
  · intro S hS T hT h
    have hiS := (Finset.mem_filter.mp hS).2
    have hiT := (Finset.mem_filter.mp hT).2
    apply Subtype.ext
    rw [← Finset.insert_erase hiS, ← Finset.insert_erase hiT]
    exact congrArg (insert i : Finset (Fin n) → Finset (Fin n)) (congrArg Subtype.val h)
  · intro F hF
    obtain ⟨hnot, hlt⟩ : i ∉ F.val ∧ fiberRank F i < fiberCount hr U F := by
      simpa [thresholdPositions] using hF
    let S := fiberMember hr F i hnot
    have hSU := (leftCompressed_threshold_characterization hr U hU F i hnot).2 hlt
    refine ⟨S, Finset.mem_filter.mpr ⟨hSU, by simp [S, fiberMember]⟩, ?_⟩
    apply Subtype.ext
    simp [S, fiberMember, Finset.erase_insert hnot]

/-- The dot product of two normalized coordinate profiles equals their
sum of intersections divided by the square of the number of slices through a coordinate. -/
theorem sum_conditionalExpectation_indicator_mul_eq_sum_inter_card
    (hr : 0 < r) (hrn : r ≤ n) (U V : Finset (Slice n r)) :
    (∑ i : Fin n, conditionalExpectation (indicator U) i *
      conditionalExpectation (indicator V) i) =
      (∑ S ∈ U, ∑ T ∈ V, ((S.val ∩ T.val).card : ℝ)) /
        (((n - 1).choose (r - 1) : ℝ) ^ 2) := by
  simp_rw [conditionalExpectation_indicator_eq_card_filter hr hrn, div_mul_div_comm,
    ← sq, ← Finset.sum_div]
  congr 1
  exact_mod_cast Finset.sum_filter_card_mul_filter_card_eq_sum_inter_card U V Subtype.val Subtype.val

/-- For left-compressed families, the same dot product is the normalized
sum of intersections of the two families' threshold segments. -/
theorem sum_conditionalExpectation_indicator_mul_eq_sum_threshold_inter_card
    (hr : 0 < r) (hrn : r ≤ n) (U V : Finset (Slice n r))
    (hU : LeftCompressed U) (hV : LeftCompressed V) :
    (∑ i : Fin n, conditionalExpectation (indicator U) i *
      conditionalExpectation (indicator V) i) =
      (∑ F : Slice n (r - 1), ∑ G : Slice n (r - 1),
        ((thresholdPositions hr U F ∩ thresholdPositions hr V G).card : ℝ)) /
        (((n - 1).choose (r - 1) : ℝ) ^ 2) := by
  simp_rw [conditionalExpectation_indicator_eq_card_filter hr hrn,
    ← card_filter_mem_thresholdPositions hr U hU, ← card_filter_mem_thresholdPositions hr V hV,
    div_mul_div_comm, ← sq, ← Finset.sum_div]
  congr 1
  exact_mod_cast Finset.sum_filter_card_mul_filter_card_eq_sum_inter_card
    Finset.univ Finset.univ (thresholdPositions hr U) (thresholdPositions hr V)

end

end Slice
