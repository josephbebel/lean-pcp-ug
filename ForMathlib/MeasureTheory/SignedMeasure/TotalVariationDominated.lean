import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Bounding the total variation of a signed measure by a dominating measure

If a measure `μ` dominates the set function `t ↦ |s t|` of a signed measure `s` on measurable
sets, then `s.totalVariation ≤ μ` (`totalVariation_le_of_forall_abs_le`). The proof splits each
set along a Hahn decomposition of `s`.
-/

namespace ForMathlib

open scoped NNReal ENNReal
open _root_.MeasureTheory

noncomputable section

namespace SignedMeasure

variable {α : Type*} [MeasurableSpace α]

lemma ennreal_coe_mk_eq_ofReal {r : ℝ} (hr : 0 ≤ r) :
    ((↑) : ℝ≥0 → ℝ≥0∞) ⟨r, hr⟩ = ENNReal.ofReal r := by
  -- `ENNReal.ofReal r = (Real.toNNReal r : ℝ≥0∞)` and for `r ≥ 0`, `Real.toNNReal r = ⟨r,hr⟩`.
  unfold ENNReal.ofReal
  congr
  simp [max_eq_left hr]

/-- If `ENNReal.ofReal |s t| ≤ μ t` for every measurable `t`, then `s.totalVariation ≤ μ`. -/
theorem totalVariation_le_of_forall_abs_le (s : MeasureTheory.SignedMeasure α) (μ : Measure α)
    (h : ∀ t : Set α, MeasurableSet t → ENNReal.ofReal |s t| ≤ μ t) :
    s.totalVariation ≤ μ := by
  classical
  -- It suffices to prove the inequality on measurable sets.
  refine (MeasureTheory.Measure.le_iff).2 ?_
  intro t ht
  -- Choose the Hahn decomposition coming from the Jordan decomposition.
  obtain ⟨i, hi₁, hi₂, hi₃, hpos, hneg⟩ := s.toJordanDecomposition_spec
  -- Split `t` along `i`.
  have hti : MeasurableSet (i ∩ t) := hi₁.inter ht
  have htci : MeasurableSet (iᶜ ∩ t) := hi₁.compl.inter ht

  have hpos_le : s.toJordanDecomposition.posPart t ≤ μ (i ∩ t) := by
    -- `posPart t = s (i ∩ t)` (as an `ENNReal`), and `s (i ∩ t) ≥ 0` on `i`.
    have hnonneg : 0 ≤ s (i ∩ t) := by
      -- `0 ≤[i] s` implies nonneg on measurable subsets of `i`.
      have hi₂' : (0 : MeasureTheory.SignedMeasure α).restrict i t ≤ s.restrict i t := hi₂ t ht
      have : 0 ≤ s.restrict i t := by simpa using hi₂'
      -- `s.restrict i t = s (t ∩ i)`.
      simpa [MeasureTheory.VectorMeasure.restrict_apply, hi₁, ht, Set.inter_comm,
        Set.inter_left_comm, Set.inter_assoc] using this
    have habs : ENNReal.ofReal (s (i ∩ t)) ≤ μ (i ∩ t) := by
      -- Use the domination assumption and drop the absolute value (since the term is nonnegative).
      simpa [abs_of_nonneg hnonneg] using h (i ∩ t) hti
    -- Unfold `posPart` via the `toMeasureOfZeroLE` description.
    have : s.toJordanDecomposition.posPart t =
        ((↑) : ℝ≥0 → ℝ≥0∞) ⟨s (i ∩ t), hnonneg⟩ := by
      calc
        s.toJordanDecomposition.posPart t
            = ((↑) : ℝ≥0 → ℝ≥0∞) (NNReal.mk (s (i ∩ t)) hnonneg) := by
                simp only [hpos, ht, SignedMeasure.toMeasureOfZeroLE_apply]
        _ = ((↑) : ℝ≥0 → ℝ≥0∞) ⟨s (i ∩ t), hnonneg⟩ := by
                rw [show NNReal.mk (s (i ∩ t)) hnonneg = (⟨s (i ∩ t), hnonneg⟩ : NNReal) by rfl]
    -- Rewrite and apply the bound.
    simpa [this, ennreal_coe_mk_eq_ofReal hnonneg] using habs

  have hneg_le : s.toJordanDecomposition.negPart t ≤ μ (iᶜ ∩ t) := by
    -- `negPart t = - s (iᶜ ∩ t)` (as an `ENNReal`), and `s (iᶜ ∩ t) ≤ 0` on `iᶜ`.
    have hnonpos : s (iᶜ ∩ t) ≤ 0 := by
      -- `s ≤[iᶜ] 0` implies nonpos on measurable subsets of `iᶜ`.
      have hi₃' : s.restrict iᶜ t ≤ (0 : MeasureTheory.SignedMeasure α).restrict iᶜ t := hi₃ t ht
      have : s.restrict iᶜ t ≤ 0 := by simpa using hi₃'
      simpa [MeasureTheory.VectorMeasure.restrict_apply, hi₁.compl, ht, Set.inter_comm,
        Set.inter_left_comm, Set.inter_assoc] using this
    have hnonneg : 0 ≤ -s (iᶜ ∩ t) := by linarith
    have habs : ENNReal.ofReal (-s (iᶜ ∩ t)) ≤ μ (iᶜ ∩ t) := by
      -- Use the domination assumption and rewrite `|s|` on a nonpositive number.
      have : ENNReal.ofReal |s (iᶜ ∩ t)| ≤ μ (iᶜ ∩ t) := h (iᶜ ∩ t) htci
      -- `|x| = -x` for `x ≤ 0`.
      simpa [abs_of_nonpos hnonpos] using this
    have : s.toJordanDecomposition.negPart t =
        ((↑) : ℝ≥0 → ℝ≥0∞) ⟨-s (iᶜ ∩ t), hnonneg⟩ := by
      calc
        s.toJordanDecomposition.negPart t
            = ((↑) : ℝ≥0 → ℝ≥0∞) (NNReal.mk (-s (iᶜ ∩ t)) hnonneg) := by
                simp only [hneg, ht, SignedMeasure.toMeasureOfLEZero_apply]
        _ = ((↑) : ℝ≥0 → ℝ≥0∞) ⟨-s (iᶜ ∩ t), hnonneg⟩ := by
                rw [show NNReal.mk (-s (iᶜ ∩ t)) hnonneg = (⟨-s (iᶜ ∩ t), hnonneg⟩ : NNReal) by rfl]
    simpa [this, ennreal_coe_mk_eq_ofReal hnonneg] using habs

  -- Combine: `|s| t = posPart t + negPart t ≤ μ (i ∩ t) + μ (iᶜ ∩ t) = μ t`.
  have hsplit : μ (i ∩ t) + μ (iᶜ ∩ t) = μ t := by
    -- `μ (t ∩ i) + μ (t \ i) = μ t` and `t \ i = t ∩ iᶜ`.
    have h := (MeasureTheory.measure_inter_add_sdiff (μ := μ) (s := t) (t := i) hi₁)
    simpa [Set.inter_comm, Set.sdiff_eq, Set.inter_assoc, Set.inter_left_comm, Set.inter_right_comm] using h

  calc
    s.totalVariation t
        = s.toJordanDecomposition.posPart t + s.toJordanDecomposition.negPart t := by
            simp [MeasureTheory.SignedMeasure.totalVariation]
    _ ≤ μ (i ∩ t) + μ (iᶜ ∩ t) := add_le_add hpos_le hneg_le
    _ = μ t := hsplit

end SignedMeasure

end

end ForMathlib
