import Grassmann.BilinearForms.Fano.Affine.ActiveLineSeparation
import Grassmann.BilinearForms.Fano.Affine.JointOverlapAgreement
import Grassmann.BilinearForms.Fano.Affine.SemanticConflict
import Grassmann.BilinearForms.Fano.Affine.SharpSemanticDecoder

/-!
# Charging semantic Fano conflicts to overlap disagreement

A semantic activity conflict between two planes through a Fano point forces their two selected
overlap sketches to differ, and two distinct Boolean functions on `Fin q → F2` have Hamming
distance at least `(2 ^ q)⁻¹`. Hence the semantic conflict rate is at most `2 ^ (q + 1)` times
the overlap-selection error. Combined with the sharp decoder of
`Grassmann.BilinearForms.Fano.Affine.SharpSemanticDecoder`, this bounds the active-pattern
disagreement of the decoded row normal
(`exists_fanoAffineLocalCrosses_decodedPattern_add_sliceError_le`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

attribute [local instance] Classical.propDecidable

/-- A semantically active selected-plane overlap is nonconstant. -/
theorem fanoAffineJointSemanticActiveOverlap_not_constant
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (x : FanoPlanePoint n)
    (hactive : x ∈ fanoAffineJointSemanticActivePoints g localCross n) :
    ¬IsConstantRowSketch
      (fanoAffineJointSelectedPlaneOverlapSketch g localCross n x) := by
  have hlineActive :
      (fanoAffineJointSemanticPlaneCross g localCross n).AffineRowLineActive
        (fanoPlanePointCoordinate n x) :=
    (Finset.mem_filter.mp hactive).2
  have hnonconstant :=
    Cross.not_constant_affineRowLineRestriction_of_semanticRowNormalize_active
      (fanoAffineJointSelectedPlaneCross g localCross n)
      (fanoAffineJointSelectedPlaneCoordinate g localCross n)
      (fanoPlanePointCoordinate n x) hlineActive
  rw [← fanoAffineJointSemanticPlaneOverlapSketch_eq_selected]
  exact hnonconstant

/-- A semantically active selected-plane overlap does not factor through any
nonzero column parity. -/
theorem fanoAffineJointSemanticActiveOverlap_not_columnParity
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (x : FanoPlanePoint n)
    (hactive : x ∈ fanoAffineJointSemanticActivePoints g localCross n) :
    ¬IsColumnParityRowSketch
      (fanoAffineJointSelectedPlaneOverlapSketch g localCross n x) := by
  have hlineActive :
      (fanoAffineJointSemanticPlaneCross g localCross n).AffineRowLineActive
        (fanoPlanePointCoordinate n x) :=
    (Finset.mem_filter.mp hactive).2
  have hnotParity :=
    Cross.not_columnParity_affineRowLineRestriction_of_semanticRowNormalize_active
      (fanoAffineJointSelectedPlaneCross g localCross n)
      (fanoAffineJointSelectedPlaneCoordinate g localCross n)
      (fanoPlanePointCoordinate n x) hlineActive
  rw [← fanoAffineJointSemanticPlaneOverlapSketch_eq_selected]
  exact hnotParity

/-- Distinct `Sign`-valued functions on a finite nonempty type have Hamming distance at least
`1 / card`, the mass of one point under the uniform measure. -/
theorem inv_card_le_hammingDistance_of_ne
    {α : Type*} [Fintype α] [Nonempty α] (f h : α → Sign)
    (hne : f ≠ h) :
    (Fintype.card α : ℝ)⁻¹ ≤ hammingDistance f h := by
  by_contra hsmall
  apply hne
  exact eq_of_hammingDistance_lt_inv_card (lt_of_not_ge hsmall)

/-- A semantic conflict with a constant endpoint forces the two overlap
sketches to differ. -/
theorem semanticActiveConflict_overlap_ne_of_constant_endpoint
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x)
    (hconflict :
      FanoAffineJointSemanticActiveConflict g localCross x n m)
    (hconstant :
      IsConstantRowSketch
          (fanoAffineJointSelectedPlaneOverlapSketch
            g localCross n.1 ⟨x, n.2⟩) ∨
        IsConstantRowSketch
          (fanoAffineJointSelectedPlaneOverlapSketch
            g localCross m.1 ⟨x, m.2⟩)) :
    fanoAffineJointSelectedPlaneOverlapSketch g localCross n.1 ⟨x, n.2⟩ ≠
      fanoAffineJointSelectedPlaneOverlapSketch g localCross m.1 ⟨x, m.2⟩ := by
  let nActive : Prop :=
    ⟨x, n.2⟩ ∈ fanoAffineJointSemanticActivePoints g localCross n.1
  let mActive : Prop :=
    ⟨x, m.2⟩ ∈ fanoAffineJointSemanticActivePoints g localCross m.1
  change nActive ≠ mActive at hconflict
  rcases hconstant with hnConstant | hmConstant
  · have hnInactive : ¬nActive := by
      intro hnActive
      exact (fanoAffineJointSemanticActiveOverlap_not_constant
        g localCross n.1 ⟨x, n.2⟩ hnActive) hnConstant
    have hmActive : mActive := by
      by_contra hmInactive
      apply hconflict
      exact propext ⟨fun hn ↦ False.elim (hnInactive hn),
        fun hm ↦ False.elim (hmInactive hm)⟩
    intro heq
    have hmNonconstant := fanoAffineJointSemanticActiveOverlap_not_constant
      g localCross m.1 ⟨x, m.2⟩ hmActive
    apply hmNonconstant
    rw [← heq]
    exact hnConstant
  · have hmInactive : ¬mActive := by
      intro hmActive
      exact (fanoAffineJointSemanticActiveOverlap_not_constant
        g localCross m.1 ⟨x, m.2⟩ hmActive) hmConstant
    have hnActive : nActive := by
      by_contra hnInactive
      apply hconflict
      exact propext ⟨fun hn ↦ False.elim (hnInactive hn),
        fun hm ↦ False.elim (hmInactive hm)⟩
    intro heq
    have hnNonconstant := fanoAffineJointSemanticActiveOverlap_not_constant
      g localCross n.1 ⟨x, n.2⟩ hnActive
    apply hnNonconstant
    rw [heq]
    exact hmConstant

/-- Every semantic activity conflict forces the two selected overlap sketches to differ. -/
theorem semanticActiveConflict_overlap_ne
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x)
    (hconflict :
      FanoAffineJointSemanticActiveConflict g localCross x n m) :
    fanoAffineJointSelectedPlaneOverlapSketch g localCross n.1 ⟨x, n.2⟩ ≠
      fanoAffineJointSelectedPlaneOverlapSketch g localCross m.1 ⟨x, m.2⟩ := by
  let nActive : Prop :=
    ⟨x, n.2⟩ ∈ fanoAffineJointSemanticActivePoints g localCross n.1
  let mActive : Prop :=
    ⟨x, m.2⟩ ∈ fanoAffineJointSemanticActivePoints g localCross m.1
  change nActive ≠ mActive at hconflict
  by_cases hnActive : nActive
  · have hmInactive : ¬mActive := by
      intro hmActive
      apply hconflict
      exact propext ⟨fun _ ↦ hmActive, fun _ ↦ hnActive⟩
    have hmLineInactive :
        ¬(fanoAffineJointSemanticPlaneCross g localCross m.1).AffineRowLineActive
          (fanoPlanePointCoordinate m.1 ⟨x, m.2⟩) := by
      intro hmLineActive
      apply hmInactive
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmLineActive⟩
    have hmClassification :=
      fanoAffineJointSelectedPlaneOverlap_semanticInactiveClassification
        g localCross m.1 ⟨x, m.2⟩ hmLineInactive
    intro heq
    rcases hmClassification with hmConstant | hmParity
    · exact (fanoAffineJointSemanticActiveOverlap_not_constant
        g localCross n.1 ⟨x, n.2⟩ hnActive) (by rw [heq]; exact hmConstant)
    · apply fanoAffineJointSemanticActiveOverlap_not_columnParity
        g localCross n.1 ⟨x, n.2⟩ hnActive
      obtain ⟨v, _hv, profile, hprofile⟩ := hmParity
      refine ⟨v, profile, ?_⟩
      rw [heq]
      exact hprofile
  · have hmActive : mActive := by
      by_contra hmInactive
      apply hconflict
      exact propext ⟨fun hn ↦ False.elim (hnActive hn),
        fun hm ↦ False.elim (hmInactive hm)⟩
    have hnLineInactive :
        ¬(fanoAffineJointSemanticPlaneCross g localCross n.1).AffineRowLineActive
          (fanoPlanePointCoordinate n.1 ⟨x, n.2⟩) := by
      intro hnLineActive
      apply hnActive
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnLineActive⟩
    have hnClassification :=
      fanoAffineJointSelectedPlaneOverlap_semanticInactiveClassification
        g localCross n.1 ⟨x, n.2⟩ hnLineInactive
    intro heq
    rcases hnClassification with hnConstant | hnParity
    · exact (fanoAffineJointSemanticActiveOverlap_not_constant
        g localCross m.1 ⟨x, m.2⟩ hmActive) (by rw [← heq]; exact hnConstant)
    · apply fanoAffineJointSemanticActiveOverlap_not_columnParity
        g localCross m.1 ⟨x, m.2⟩ hmActive
      obtain ⟨v, _hv, profile, hprofile⟩ := hnParity
      refine ⟨v, profile, ?_⟩
      rw [← heq]
      exact hprofile

/-- A semantic conflict in which one endpoint's overlap sketch is constant costs at least
`(2 ^ q)⁻¹` in overlap Hamming distance. -/
theorem inv_two_pow_le_overlapDistance_of_semanticConflict_of_constant_endpoint
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x)
    (hconflict :
      FanoAffineJointSemanticActiveConflict g localCross x n m)
    (hconstant :
      IsConstantRowSketch
          (fanoAffineJointSelectedPlaneOverlapSketch
            g localCross n.1 ⟨x, n.2⟩) ∨
        IsConstantRowSketch
          (fanoAffineJointSelectedPlaneOverlapSketch
            g localCross m.1 ⟨x, m.2⟩)) :
    ((2 : ℝ) ^ q)⁻¹ ≤ hammingDistance
      (fanoAffineJointSelectedPlaneOverlapSketch g localCross n.1 ⟨x, n.2⟩)
      (fanoAffineJointSelectedPlaneOverlapSketch g localCross m.1 ⟨x, m.2⟩) := by
  have hne := semanticActiveConflict_overlap_ne_of_constant_endpoint
    g localCross x n m hconflict hconstant
  have hatom := inv_card_le_hammingDistance_of_ne
    (fanoAffineJointSelectedPlaneOverlapSketch g localCross n.1 ⟨x, n.2⟩)
    (fanoAffineJointSelectedPlaneOverlapSketch g localCross m.1 ⟨x, m.2⟩) hne
  have hcard : Fintype.card (Fin q → F2) = 2 ^ q := by
    rw [← Nat.card_eq_fintype_card, Nat.card_fun]
    norm_num
  rw [hcard] at hatom
  norm_num at hatom ⊢
  exact hatom

/-- Every semantic conflict costs at least `(2 ^ q)⁻¹` in overlap Hamming distance. -/
theorem inv_two_pow_le_overlapDistance_of_semanticConflict
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (n m : FanoPlanesThroughPoint x)
    (hconflict :
      FanoAffineJointSemanticActiveConflict g localCross x n m) :
    ((2 : ℝ) ^ q)⁻¹ ≤ hammingDistance
      (fanoAffineJointSelectedPlaneOverlapSketch g localCross n.1 ⟨x, n.2⟩)
      (fanoAffineJointSelectedPlaneOverlapSketch g localCross m.1 ⟨x, m.2⟩) := by
  have hne := semanticActiveConflict_overlap_ne
    g localCross x n m hconflict
  have hatom := inv_card_le_hammingDistance_of_ne
    (fanoAffineJointSelectedPlaneOverlapSketch g localCross n.1 ⟨x, n.2⟩)
    (fanoAffineJointSelectedPlaneOverlapSketch g localCross m.1 ⟨x, m.2⟩) hne
  have hcard : Fintype.card (Fin q → F2) = 2 ^ q := by
    rw [← Nat.card_eq_fintype_card, Nat.card_fun]
    norm_num
  rw [hcard] at hatom
  norm_num at hatom ⊢
  exact hatom

/-- The semantic conflict rate is at most `2 ^ q` times the average pairwise Hamming disagreement
of the selected overlap sketches. -/
theorem fanoAffineJointSemanticActiveConflictRate_le_two_pow_mul_pairwise
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffineJointSemanticActiveConflictRate g localCross ≤
      (2 : ℝ) ^ q * fanoAveragePairwiseSketchDisagreement
        (fanoAffineJointSelectedOverlapFamily g localCross) := by
  unfold fanoAffineJointSemanticActiveConflictRate
    fanoPointSemanticActiveConflictRate
  calc
    Probability.avg (fun x : NonzeroVector 3 ↦
        Probability.avg (fun n : FanoPlanesThroughPoint x ↦
          Probability.avg (fun m : FanoPlanesThroughPoint x ↦
            if FanoAffineJointSemanticActiveConflict g localCross x n m
            then 1 else 0))) ≤
        Probability.avg (fun x : NonzeroVector 3 ↦
          Probability.avg (fun n : FanoPlanesThroughPoint x ↦
            Probability.avg (fun m : FanoPlanesThroughPoint x ↦
              (2 : ℝ) ^ q * hammingDistance
                (fanoAffineJointSelectedPlaneOverlapSketch
                  g localCross n.1 ⟨x, n.2⟩)
                (fanoAffineJointSelectedPlaneOverlapSketch
                  g localCross m.1 ⟨x, m.2⟩)))) := by
      apply Probability.avg_le_avg
      intro x
      apply Probability.avg_le_avg
      intro n
      apply Probability.avg_le_avg
      intro m
      by_cases hconflict :
          FanoAffineJointSemanticActiveConflict g localCross x n m
      · rw [ite_eq_left hconflict]
        have hatom :=
          inv_two_pow_le_overlapDistance_of_semanticConflict
            g localCross x n m hconflict
        have hscaleNonneg : 0 ≤ (2 : ℝ) ^ q := by positivity
        calc
          (1 : ℝ) = (2 : ℝ) ^ q * (((2 : ℝ) ^ q)⁻¹) := by
            rw [mul_inv_cancel₀]
            positivity
          _ ≤ (2 : ℝ) ^ q * hammingDistance
                (fanoAffineJointSelectedPlaneOverlapSketch
                  g localCross n.1 ⟨x, n.2⟩)
                (fanoAffineJointSelectedPlaneOverlapSketch
                  g localCross m.1 ⟨x, m.2⟩) :=
            mul_le_mul_of_nonneg_left hatom hscaleNonneg
      · rw [ite_eq_right hconflict]
        exact mul_nonneg (by positivity) (hammingDistance_nonneg _ _)
    _ = (2 : ℝ) ^ q * fanoAveragePairwiseSketchDisagreement
        (fanoAffineJointSelectedOverlapFamily g localCross) := by
      unfold fanoAveragePairwiseSketchDisagreement
        fanoPointPairwiseSketchDisagreement fanoSketchDisagreementRow
        fanoLocalLabelAtPoint fanoAffineJointSelectedOverlapFamily
      simp_rw [Probability.avg_mul_left]

/-- The semantic conflict rate is at most `2 ^ (q + 1)` times the overlap-selection error. -/
theorem fanoAffineJointSemanticActiveConflictRate_le_two_pow_succ_mul_overlapError
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffineJointSemanticActiveConflictRate g localCross ≤
      (2 : ℝ) ^ (q + 1) *
        fanoAffineJointSelectedOverlapError g localCross := by
  calc
    fanoAffineJointSemanticActiveConflictRate g localCross ≤
        (2 : ℝ) ^ q * fanoAveragePairwiseSketchDisagreement
          (fanoAffineJointSelectedOverlapFamily g localCross) :=
      fanoAffineJointSemanticActiveConflictRate_le_two_pow_mul_pairwise
        g localCross
    _ ≤ (2 : ℝ) ^ q *
        (2 * fanoAffineJointSelectedOverlapError g localCross) := by
      exact mul_le_mul_of_nonneg_left
        (fanoAffineJointSelectedOverlapPairwiseDisagreement_le g localCross)
        (by positivity)
    _ = (2 : ℝ) ^ (q + 1) *
        fanoAffineJointSelectedOverlapError g localCross := by
      rw [pow_succ]
      ring

/-- The decoded row normal has active-pattern disagreement rate at most `3 * 2 ^ q` times the
overlap-selection error. -/
theorem decodedActivePatternDisagreementRate_le_three_mul_two_pow_mul_overlapError
    {q : ℕ} (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffineJointActivePatternDisagreementRate g localCross
        (fanoAffineJointDecodedRowNormal g localCross) ≤
      3 * (2 : ℝ) ^ q *
        fanoAffineJointSelectedOverlapError g localCross := by
  calc
    fanoAffineJointActivePatternDisagreementRate g localCross
        (fanoAffineJointDecodedRowNormal g localCross) ≤
        (3 : ℝ) / 2 *
          fanoAffineJointSemanticActiveConflictRate g localCross :=
      decodedActivePatternDisagreementRate_le_three_halves_mul_conflictRate
        g localCross
    _ ≤ (3 : ℝ) / 2 * ((2 : ℝ) ^ (q + 1) *
        fanoAffineJointSelectedOverlapError g localCross) := by
      exact mul_le_mul_of_nonneg_left
        (fanoAffineJointSemanticActiveConflictRate_le_two_pow_succ_mul_overlapError
          g localCross) (by norm_num)
    _ = 3 * (2 : ℝ) ^ q *
        fanoAffineJointSelectedOverlapError g localCross := by
      rw [pow_succ]
      ring

/-- There are local crosses for which the active-pattern disagreement rate of the decoded row
normal plus `3 * 2 ^ q` times the selected affine-slice error is at most
`2700 * 2 ^ q * √√(42 * highRankTail g)`. -/
theorem exists_fanoAffineLocalCrosses_decodedPattern_add_sliceError_le
    {q : ℕ} (g : MatrixSpace 3 q → Sign) :
    ∃ localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q,
      fanoAffineJointActivePatternDisagreementRate g localCross
          (fanoAffineJointDecodedRowNormal g localCross) +
          3 * (2 : ℝ) ^ q *
            fanoAffineJointSelectedSliceError g localCross ≤
        2700 * (2 : ℝ) ^ q * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) := by
  obtain ⟨localCross, hjoint⟩ :=
    exists_fanoAffineLocalCrosses_jointOverlap_add_sliceError_le g
  refine ⟨localCross, ?_⟩
  calc
    fanoAffineJointActivePatternDisagreementRate g localCross
          (fanoAffineJointDecodedRowNormal g localCross) +
        3 * (2 : ℝ) ^ q * fanoAffineJointSelectedSliceError g localCross ≤
        3 * (2 : ℝ) ^ q *
            fanoAffineJointSelectedOverlapError g localCross +
          3 * (2 : ℝ) ^ q *
            fanoAffineJointSelectedSliceError g localCross := by
      exact add_le_add
        (decodedActivePatternDisagreementRate_le_three_mul_two_pow_mul_overlapError
          g localCross) (le_refl _)
    _ = 3 * (2 : ℝ) ^ q *
        (fanoAffineJointSelectedOverlapError g localCross +
          fanoAffineJointSelectedSliceError g localCross) := by
      ring
    _ ≤ 3 * (2 : ℝ) ^ q *
        (900 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ))))) := by
      exact mul_le_mul_of_nonneg_left hjoint (by positivity)
    _ = 2700 * (2 : ℝ) ^ q * Real.sqrt (Real.sqrt
        (42 * highRankTail (fun T ↦ (g T : ℝ)))) := by
      ring

end
end Grassmann.BilinearForms
