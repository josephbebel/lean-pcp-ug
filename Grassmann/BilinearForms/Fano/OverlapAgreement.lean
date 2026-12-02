import Grassmann.BilinearForms.Fano.PlaneIncidence
import Grassmann.BilinearForms.Cross.Distance
import Probability.Average.Fubini

/-!
# Agreement decoding on Fano-plane overlaps

This file is part of the Fano-plane localization for three row coordinates.  A nonzero row direction
lies on exactly three Fano planes.  Given one label for that direction from each incident plane,
choosing the best of the three labels produces a single point label whose disagreement is bounded by
the pairwise disagreement of the local plane labels (`fanoPoint_decodingError_le_pairwise`).
Averaging over the Fano incidences, with a plane sampled first and then a point of that plane,
gives `fanoPlanePointDecodingError_le_pairwise`.

The same decoder is then applied to one-row sketches `FanoRowSketch q` with Hamming distance, and
to their lifts to functions on `3 × q` matrices along the row readout of the point.  If the lifted
local sketches are close on average to one function `g`, the decoded sketches have average error at
most twice that distance (`avg_fanoLiftedRowSketch_decodingError_le_two_mul_commonAmbient`); if
the pairwise disagreement vanishes, every local sketch equals the decoded one.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The seven nonzero vectors in three dimensions form a nonempty type. -/
noncomputable instance : Nonempty (NonzeroVector 3) :=
  Fintype.card_pos_iff.mp (by
    rw [card_nonzeroVector_three]
    norm_num)

/-- Every Fano plane contains a nonzero point. -/
noncomputable instance (n : NonzeroVector 3) : Nonempty (FanoPlanePoint n) :=
  Fintype.card_pos_iff.mp (by
    rw [card_fanoPlanePoint]
    norm_num)

/-- Each nonzero Fano point lies on a nonempty family of planes. -/
noncomputable instance (x : NonzeroVector 3) : Nonempty (FanoPlanesThroughPoint x) :=
  Fintype.card_pos_iff.mp (by
    rw [card_fanoPlanesThroughPoint]
    norm_num)

/-- Uniform Fano incidence averages commute when an arbitrary weight depends
on both the plane and its incident point. -/
theorem avg_avg_fanoIncidence_comm
    (weight : (n : NonzeroVector 3) → FanoPlanePoint n → ℝ) :
    Probability.avg (fun n : NonzeroVector 3 ↦
      Probability.avg (fun x : FanoPlanePoint n ↦ weight n x)) =
      Probability.avg (fun x : NonzeroVector 3 ↦
        Probability.avg (fun n : FanoPlanesThroughPoint x ↦
          weight n.1 ⟨x, n.2⟩)) := by
  have hsum :
      (∑ n : NonzeroVector 3, ∑ x : FanoPlanePoint n, weight n x) =
        ∑ x : NonzeroVector 3, ∑ n : FanoPlanesThroughPoint x,
          weight n.1 ⟨x, n.2⟩ := by
    let incidenceWeight : FanoIncidence → ℝ :=
      fun incidence ↦ weight incidence.1 incidence.2
    calc
      (∑ n : NonzeroVector 3, ∑ x : FanoPlanePoint n, weight n x) =
          ∑ incidence : FanoIncidence, incidenceWeight incidence := by
        rw [Fintype.sum_sigma]
      _ = ∑ incidence : FanoReverseIncidence,
          incidenceWeight (fanoIncidenceCommEquiv.symm incidence) := by
        exact (Equiv.sum_comp fanoIncidenceCommEquiv.symm incidenceWeight).symm
      _ = ∑ x : NonzeroVector 3, ∑ n : FanoPlanesThroughPoint x,
          weight n.1 ⟨x, n.2⟩ := by
        rw [Fintype.sum_sigma]
        rfl
  unfold Probability.avg
  simp_rw [card_fanoPlanePoint, card_fanoPlanesThroughPoint]
  rw [card_nonzeroVector_three]
  rw [← Finset.sum_div, ← Finset.sum_div]
  rw [hsum]

/-- On a nonempty finite set, some value is at most the uniform average. -/
theorem exists_le_avg {β : Type*} [Fintype β] [Nonempty β] (f : β → ℝ) :
    ∃ b : β, f b ≤ Probability.avg f := by
  classical
  obtain ⟨b, _, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset β) f Finset.univ_nonempty
  refine ⟨b, ?_⟩
  rw [← Probability.avg_const (α := β) (f b)]
  apply Probability.avg_le_avg
  intro x
  exact hmin x (Finset.mem_univ x)

/-- The label assigned to a Fano point by one of its incident planes. -/
def fanoLocalLabelAtPoint {α : Type*}
    (label : (n : NonzeroVector 3) → FanoPlanePoint n → α)
    (x : NonzeroVector 3) (n : FanoPlanesThroughPoint x) : α :=
  label n.1 ⟨x, n.2⟩

/-- The disagreement of one incident plane label with all three labels at a
fixed Fano point. -/
def fanoPlaneDisagreementRow {α : Type*} [DecidableEq α]
    (label : (n : NonzeroVector 3) → FanoPlanePoint n → α)
    (x : NonzeroVector 3) (n : FanoPlanesThroughPoint x) : ℝ :=
  Probability.avg (fun m : FanoPlanesThroughPoint x ↦
    if fanoLocalLabelAtPoint label x n = fanoLocalLabelAtPoint label x m then 0 else 1)

/-- Pairwise disagreement among the three plane labels incident to a fixed
Fano point. -/
def fanoPointPairwiseDisagreement {α : Type*} [DecidableEq α]
    (label : (n : NonzeroVector 3) → FanoPlanePoint n → α)
    (x : NonzeroVector 3) : ℝ :=
  Probability.avg (fanoPlaneDisagreementRow label x)

/-- Choose an incident plane whose disagreement row is no larger than the
mean of the three disagreement rows. -/
def fanoReferencePlane {α : Type*} [DecidableEq α]
    (label : (n : NonzeroVector 3) → FanoPlanePoint n → α)
    (x : NonzeroVector 3) : FanoPlanesThroughPoint x :=
  Classical.choose (exists_le_avg (fanoPlaneDisagreementRow label x))

/-- Decode one global label at a Fano point by taking the label of its best
incident reference plane. -/
def fanoDecodedPointLabel {α : Type*} [DecidableEq α]
    (label : (n : NonzeroVector 3) → FanoPlanePoint n → α)
    (x : NonzeroVector 3) : α :=
  fanoLocalLabelAtPoint label x (fanoReferencePlane label x)

/-- The decoded point label disagrees with at most the pairwise disagreement
of the three incident plane labels. -/
theorem fanoPoint_decodingError_le_pairwise {α : Type*} [DecidableEq α]
    (label : (n : NonzeroVector 3) → FanoPlanePoint n → α)
    (x : NonzeroVector 3) :
    Probability.avg (fun n : FanoPlanesThroughPoint x ↦
      if fanoLocalLabelAtPoint label x n = fanoDecodedPointLabel label x
        then 0 else 1) ≤
      fanoPointPairwiseDisagreement label x := by
  have href := Classical.choose_spec
    (exists_le_avg (fanoPlaneDisagreementRow label x))
  rw [fanoDecodedPointLabel]
  change Probability.avg (fun n : FanoPlanesThroughPoint x ↦
      if fanoLocalLabelAtPoint label x n =
        fanoLocalLabelAtPoint label x (fanoReferencePlane label x)
      then 0 else 1) ≤ fanoPointPairwiseDisagreement label x
  rw [show (fun n : FanoPlanesThroughPoint x ↦
      if fanoLocalLabelAtPoint label x n =
        fanoLocalLabelAtPoint label x (fanoReferencePlane label x)
      then (0 : ℝ) else 1) =
      (fun n : FanoPlanesThroughPoint x ↦
        if fanoLocalLabelAtPoint label x (fanoReferencePlane label x) =
          fanoLocalLabelAtPoint label x n then 0 else 1) by
    funext n
    by_cases h : fanoLocalLabelAtPoint label x n =
        fanoLocalLabelAtPoint label x (fanoReferencePlane label x)
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · have h' : fanoLocalLabelAtPoint label x (fanoReferencePlane label x) ≠
          fanoLocalLabelAtPoint label x n := Ne.symm h
      rw [ite_eq_right h, ite_eq_right h']]
  exact href

/-- Average disagreement between the local plane labels and the decoded
global Fano-point labels, in plane-then-point sampling order. -/
def fanoPlanePointDecodingError {α : Type*} [DecidableEq α]
    (label : (n : NonzeroVector 3) → FanoPlanePoint n → α) : ℝ :=
  Probability.avg (fun n : NonzeroVector 3 ↦
    Probability.avg (fun x : FanoPlanePoint n ↦
      if label n x = fanoDecodedPointLabel label x.1 then 0 else 1))

/-- Average pairwise disagreement of local plane labels, sampled at a Fano
point and then at two independent incident planes. -/
def fanoAveragePairwiseDisagreement {α : Type*} [DecidableEq α]
    (label : (n : NonzeroVector 3) → FanoPlanePoint n → α) : ℝ :=
  Probability.avg (fanoPointPairwiseDisagreement label)

/-- Quantitative Fano overlap agreement: local labels on the seven planes
decode to one global point labeling, with average error at most their local
pairwise inconsistency. -/
theorem fanoPlanePointDecodingError_le_pairwise {α : Type*} [DecidableEq α]
    (label : (n : NonzeroVector 3) → FanoPlanePoint n → α) :
    fanoPlanePointDecodingError label ≤ fanoAveragePairwiseDisagreement label := by
  unfold fanoPlanePointDecodingError fanoAveragePairwiseDisagreement
  rw [avg_avg_fanoIncidence_comm]
  apply Probability.avg_le_avg
  intro x
  exact fanoPoint_decodingError_le_pairwise label x

/-- A Boolean sketch on the one-row overlap represented by a Fano point. -/
abbrev FanoRowSketch (q : ℕ) := (Fin q → F2) → Sign

/-- The Hamming-disagreement row of one incident plane's overlap sketch. -/
def fanoSketchDisagreementRow {q : ℕ}
    (sketch : (n : NonzeroVector 3) → FanoPlanePoint n → FanoRowSketch q)
    (x : NonzeroVector 3) (n : FanoPlanesThroughPoint x) : ℝ :=
  Probability.avg (fun m : FanoPlanesThroughPoint x ↦
    hammingDistance (fanoLocalLabelAtPoint sketch x n)
      (fanoLocalLabelAtPoint sketch x m))

/-- Pairwise Hamming disagreement among the three overlap sketches at a
Fano point. -/
def fanoPointPairwiseSketchDisagreement {q : ℕ}
    (sketch : (n : NonzeroVector 3) → FanoPlanePoint n → FanoRowSketch q)
    (x : NonzeroVector 3) : ℝ :=
  Probability.avg (fanoSketchDisagreementRow sketch x)

/-- Choose an incident plane minimizing average Hamming disagreement with
the other two overlap sketches. -/
def fanoReferenceSketchPlane {q : ℕ}
    (sketch : (n : NonzeroVector 3) → FanoPlanePoint n → FanoRowSketch q)
    (x : NonzeroVector 3) : FanoPlanesThroughPoint x :=
  Classical.choose (exists_le_avg (fanoSketchDisagreementRow sketch x))

/-- The decoded global one-row sketch at a Fano point. -/
def fanoDecodedRowSketch {q : ℕ}
    (sketch : (n : NonzeroVector 3) → FanoPlanePoint n → FanoRowSketch q)
    (x : NonzeroVector 3) : FanoRowSketch q :=
  fanoLocalLabelAtPoint sketch x (fanoReferenceSketchPlane sketch x)

/-- Hamming-metric overlap decoding at one point: the decoded sketch has
average error at most the pairwise sketch inconsistency. -/
theorem fanoPoint_sketchDecodingError_le_pairwise {q : ℕ}
    (sketch : (n : NonzeroVector 3) → FanoPlanePoint n → FanoRowSketch q)
    (x : NonzeroVector 3) :
    Probability.avg (fun n : FanoPlanesThroughPoint x ↦
      hammingDistance (fanoLocalLabelAtPoint sketch x n)
        (fanoDecodedRowSketch sketch x)) ≤
      fanoPointPairwiseSketchDisagreement sketch x := by
  have href := Classical.choose_spec
    (exists_le_avg (fanoSketchDisagreementRow sketch x))
  rw [fanoDecodedRowSketch]
  rw [show (fun n : FanoPlanesThroughPoint x ↦
      hammingDistance (fanoLocalLabelAtPoint sketch x n)
        (fanoLocalLabelAtPoint sketch x (fanoReferenceSketchPlane sketch x))) =
      (fun n : FanoPlanesThroughPoint x ↦
        hammingDistance
          (fanoLocalLabelAtPoint sketch x (fanoReferenceSketchPlane sketch x))
          (fanoLocalLabelAtPoint sketch x n)) by
    funext n
    exact hammingDistance_symm _ _]
  exact href

/-- Average Hamming error of the decoded global point sketches, sampled in
plane-then-point order. -/
def fanoPlanePointSketchDecodingError {q : ℕ}
    (sketch : (n : NonzeroVector 3) → FanoPlanePoint n → FanoRowSketch q) : ℝ :=
  Probability.avg (fun n : NonzeroVector 3 ↦
    Probability.avg (fun x : FanoPlanePoint n ↦
      hammingDistance (sketch n x) (fanoDecodedRowSketch sketch x.1)))

/-- Average pairwise Hamming inconsistency of the three local overlap
sketches at each Fano point. -/
def fanoAveragePairwiseSketchDisagreement {q : ℕ}
    (sketch : (n : NonzeroVector 3) → FanoPlanePoint n → FanoRowSketch q) : ℝ :=
  Probability.avg (fanoPointPairwiseSketchDisagreement sketch)

/-- The decoded one-row sketches have average Hamming error (a plane sampled first, then one of its
points) at most the average pairwise disagreement of the local sketches. -/
theorem fanoPlanePointSketchDecodingError_le_pairwise {q : ℕ}
    (sketch : (n : NonzeroVector 3) → FanoPlanePoint n → FanoRowSketch q) :
    fanoPlanePointSketchDecodingError sketch ≤
      fanoAveragePairwiseSketchDisagreement sketch := by
  unfold fanoPlanePointSketchDecodingError
    fanoAveragePairwiseSketchDisagreement
  rw [avg_avg_fanoIncidence_comm]
  apply Probability.avg_le_avg
  intro x
  exact fanoPoint_sketchDecodingError_le_pairwise sketch x

/-- Pairwise overlap inconsistency is at most twice the average distance to
any proposed common overlap sketch. -/
theorem fanoPoint_pairwiseSketchDisagreement_le_anchor {q : ℕ}
    (sketch : (n : NonzeroVector 3) → FanoPlanePoint n → FanoRowSketch q)
    (x : NonzeroVector 3) (anchor : FanoRowSketch q) :
    fanoPointPairwiseSketchDisagreement sketch x ≤
      2 * Probability.avg (fun n : FanoPlanesThroughPoint x ↦
        hammingDistance (fanoLocalLabelAtPoint sketch x n) anchor) := by
  unfold fanoPointPairwiseSketchDisagreement fanoSketchDisagreementRow
  calc
    Probability.avg (fun n : FanoPlanesThroughPoint x ↦
        Probability.avg (fun m : FanoPlanesThroughPoint x ↦
          hammingDistance (fanoLocalLabelAtPoint sketch x n)
            (fanoLocalLabelAtPoint sketch x m))) ≤
        Probability.avg (fun n : FanoPlanesThroughPoint x ↦
          Probability.avg (fun m : FanoPlanesThroughPoint x ↦
            hammingDistance (fanoLocalLabelAtPoint sketch x n) anchor +
              hammingDistance anchor (fanoLocalLabelAtPoint sketch x m))) := by
      apply Probability.avg_le_avg
      intro n
      apply Probability.avg_le_avg
      intro m
      exact hammingDistance_triangle _ anchor _
    _ = 2 * Probability.avg (fun n : FanoPlanesThroughPoint x ↦
        hammingDistance (fanoLocalLabelAtPoint sketch x n) anchor) := by
      simp_rw [Probability.avg_add, Probability.avg_const]
      rw [show Probability.avg (fun m : FanoPlanesThroughPoint x ↦
          hammingDistance anchor (fanoLocalLabelAtPoint sketch x m)) =
          Probability.avg (fun m : FanoPlanesThroughPoint x ↦
            hammingDistance (fanoLocalLabelAtPoint sketch x m) anchor) by
        apply Probability.avg_eq_of_const
        intro m
        exact hammingDistance_symm _ _]
      ring

/-- If every local overlap sketch is close to a proposed global point
sketch, the Fano decoder loses at most a factor two in average Hamming error. -/
theorem fanoPlanePointSketchDecodingError_le_two_mul_anchor {q : ℕ}
    (sketch : (n : NonzeroVector 3) → FanoPlanePoint n → FanoRowSketch q)
    (anchor : NonzeroVector 3 → FanoRowSketch q) :
    fanoPlanePointSketchDecodingError sketch ≤
      2 * Probability.avg (fun n : NonzeroVector 3 ↦
        Probability.avg (fun x : FanoPlanePoint n ↦
          hammingDistance (sketch n x) (anchor x.1))) := by
  apply le_trans (fanoPlanePointSketchDecodingError_le_pairwise sketch)
  unfold fanoAveragePairwiseSketchDisagreement
  apply le_trans (Probability.avg_le_avg (fun x ↦
    fanoPoint_pairwiseSketchDisagreement_le_anchor sketch x (anchor x)))
  rw [Probability.avg_mul_left]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [avg_avg_fanoIncidence_comm]
  rfl

/-- Lifting two one-row sketches along the same nonzero row readout exactly
preserves their normalized Hamming distance. -/
theorem hammingDistance_comp_nonzeroRowReadout {p q : ℕ}
    (u : NonzeroVector p) (f g : FanoRowSketch q) :
    hammingDistance
        (fun T : MatrixSpace p q ↦ f (rowReadout u.1 T))
        (fun T : MatrixSpace p q ↦ g (rowReadout u.1 T)) =
      hammingDistance f g := by
  unfold hammingDistance
  change Probability.avg (fun T : MatrixSpace p q ↦
      (if f (rowReadoutLinear u.1 T) = g (rowReadoutLinear u.1 T) then 0 else 1)) =
    Probability.avg (fun z ↦ if f z = g z then 0 else 1)
  exact Grassmann.avg_comp_surjective_linearMap
    (rowReadoutLinear u.1) (rowReadoutLinear_surjective u.2)
    (fun z ↦ if f z = g z then 0 else 1)

/-- The ambient lift of the overlap sketch supplied by a Fano plane at one
of its incident points. -/
def fanoLiftedRowSketch {q : ℕ}
    (sketch : (n : NonzeroVector 3) → FanoPlanePoint n → FanoRowSketch q)
    (n : NonzeroVector 3) (x : FanoPlanePoint n) : MatrixSpace 3 q → Sign :=
  fun T ↦ sketch n x (rowReadout x.1.1 T)

/-- The ambient lift of the decoded global sketch at a Fano point. -/
def fanoLiftedDecodedRowSketch {q : ℕ}
    (sketch : (n : NonzeroVector 3) → FanoPlanePoint n → FanoRowSketch q)
    (x : NonzeroVector 3) : MatrixSpace 3 q → Sign :=
  fun T ↦ fanoDecodedRowSketch sketch x (rowReadout x.1 T)

/-- The sketch-decoding error equals the average Hamming error, on `3 × q` matrices, of the
corresponding lifted one-row functions. -/
theorem avg_fanoLiftedRowSketch_decodingError_eq {q : ℕ}
    (sketch : (n : NonzeroVector 3) → FanoPlanePoint n → FanoRowSketch q) :
    Probability.avg (fun n : NonzeroVector 3 ↦
      Probability.avg (fun x : FanoPlanePoint n ↦
        hammingDistance (fanoLiftedRowSketch sketch n x)
          (fanoLiftedDecodedRowSketch sketch x.1))) =
      fanoPlanePointSketchDecodingError sketch := by
  unfold fanoPlanePointSketchDecodingError
  apply Probability.avg_eq_of_const
  intro n
  apply Probability.avg_eq_of_const
  intro x
  exact hammingDistance_comp_nonzeroRowReadout x.1
    (sketch n x) (fanoDecodedRowSketch sketch x.1)

/-- After lifting to functions on `3 × q` matrices, the average Hamming error of the decoded row
functions is still at most the average pairwise sketch disagreement. -/
theorem avg_fanoLiftedRowSketch_decodingError_le_pairwise {q : ℕ}
    (sketch : (n : NonzeroVector 3) → FanoPlanePoint n → FanoRowSketch q) :
    Probability.avg (fun n : NonzeroVector 3 ↦
      Probability.avg (fun x : FanoPlanePoint n ↦
        hammingDistance (fanoLiftedRowSketch sketch n x)
          (fanoLiftedDecodedRowSketch sketch x.1))) ≤
      fanoAveragePairwiseSketchDisagreement sketch := by
  rw [avg_fanoLiftedRowSketch_decodingError_eq]
  exact fanoPlanePointSketchDecodingError_le_pairwise sketch

/-- The ambient row function supplied by an incident plane at a fixed Fano
point. -/
def fanoIncidentLiftedRowSketch {q : ℕ}
    (sketch : (n : NonzeroVector 3) → FanoPlanePoint n → FanoRowSketch q)
    (x : NonzeroVector 3) (n : FanoPlanesThroughPoint x) :
    MatrixSpace 3 q → Sign :=
  fanoLiftedRowSketch sketch n.1 ⟨x, n.2⟩

/-- At one Fano point, closeness of all three lifted overlap functions to a
common ambient Boolean function controls their pairwise inconsistency. -/
theorem fanoPoint_pairwiseSketchDisagreement_le_commonAmbient {q : ℕ}
    (sketch : (n : NonzeroVector 3) → FanoPlanePoint n → FanoRowSketch q)
    (g : MatrixSpace 3 q → Sign) (x : NonzeroVector 3) :
    fanoPointPairwiseSketchDisagreement sketch x ≤
      2 * Probability.avg (fun n : FanoPlanesThroughPoint x ↦
        hammingDistance (fanoIncidentLiftedRowSketch sketch x n) g) := by
  unfold fanoPointPairwiseSketchDisagreement fanoSketchDisagreementRow
  calc
    Probability.avg (fun n : FanoPlanesThroughPoint x ↦
        Probability.avg (fun m : FanoPlanesThroughPoint x ↦
          hammingDistance (fanoLocalLabelAtPoint sketch x n)
            (fanoLocalLabelAtPoint sketch x m))) =
        Probability.avg (fun n : FanoPlanesThroughPoint x ↦
          Probability.avg (fun m : FanoPlanesThroughPoint x ↦
            hammingDistance (fanoIncidentLiftedRowSketch sketch x n)
              (fanoIncidentLiftedRowSketch sketch x m))) := by
      apply Probability.avg_eq_of_const
      intro n
      apply Probability.avg_eq_of_const
      intro m
      exact (hammingDistance_comp_nonzeroRowReadout x
        (fanoLocalLabelAtPoint sketch x n)
        (fanoLocalLabelAtPoint sketch x m)).symm
    _ ≤ Probability.avg (fun n : FanoPlanesThroughPoint x ↦
        Probability.avg (fun m : FanoPlanesThroughPoint x ↦
          hammingDistance (fanoIncidentLiftedRowSketch sketch x n) g +
            hammingDistance g (fanoIncidentLiftedRowSketch sketch x m))) := by
      apply Probability.avg_le_avg
      intro n
      apply Probability.avg_le_avg
      intro m
      exact hammingDistance_triangle _ g _
    _ = 2 * Probability.avg (fun n : FanoPlanesThroughPoint x ↦
        hammingDistance (fanoIncidentLiftedRowSketch sketch x n) g) := by
      simp_rw [Probability.avg_add, Probability.avg_const]
      rw [show Probability.avg (fun m : FanoPlanesThroughPoint x ↦
          hammingDistance g (fanoIncidentLiftedRowSketch sketch x m)) =
          Probability.avg (fun m : FanoPlanesThroughPoint x ↦
            hammingDistance (fanoIncidentLiftedRowSketch sketch x m) g) by
        apply Probability.avg_eq_of_const
        intro m
        exact hammingDistance_symm _ _]
      ring

/-- Average ambient error of the local one-row overlap functions before
Fano decoding. -/
def fanoPlanePointCommonAmbientError {q : ℕ}
    (sketch : (n : NonzeroVector 3) → FanoPlanePoint n → FanoRowSketch q)
    (g : MatrixSpace 3 q → Sign) : ℝ :=
  Probability.avg (fun n : NonzeroVector 3 ↦
    Probability.avg (fun x : FanoPlanePoint n ↦
      hammingDistance (fanoLiftedRowSketch sketch n x) g))

/-- If the lifted local overlap functions agree with one function `g` on `3 × q` matrices on
average, the decoded point functions have average Hamming error at most twice that average
distance. -/
theorem avg_fanoLiftedRowSketch_decodingError_le_two_mul_commonAmbient {q : ℕ}
    (sketch : (n : NonzeroVector 3) → FanoPlanePoint n → FanoRowSketch q)
    (g : MatrixSpace 3 q → Sign) :
    Probability.avg (fun n : NonzeroVector 3 ↦
      Probability.avg (fun x : FanoPlanePoint n ↦
        hammingDistance (fanoLiftedRowSketch sketch n x)
          (fanoLiftedDecodedRowSketch sketch x.1))) ≤
      2 * fanoPlanePointCommonAmbientError sketch g := by
  apply le_trans (avg_fanoLiftedRowSketch_decodingError_le_pairwise sketch)
  unfold fanoAveragePairwiseSketchDisagreement
    fanoPlanePointCommonAmbientError
  apply le_trans (Probability.avg_le_avg (fun x ↦
    fanoPoint_pairwiseSketchDisagreement_le_commonAmbient sketch g x))
  rw [Probability.avg_mul_left]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [avg_avg_fanoIncidence_comm]
  rfl

/-- If the average pairwise disagreement is zero, then every
plane's overlap sketch to equal the decoded global sketch at that point. -/
theorem fanoRowSketch_eq_decoded_of_pairwise_eq_zero {q : ℕ}
    (sketch : (n : NonzeroVector 3) → FanoPlanePoint n → FanoRowSketch q)
    (hpairwise : fanoAveragePairwiseSketchDisagreement sketch = 0) :
    ∀ n : NonzeroVector 3, ∀ x : FanoPlanePoint n,
      sketch n x = fanoDecodedRowSketch sketch x.1 := by
  have herrorLe : fanoPlanePointSketchDecodingError sketch ≤ 0 := by
    rw [← hpairwise]
    exact fanoPlanePointSketchDecodingError_le_pairwise sketch
  have herrorNonneg : 0 ≤ fanoPlanePointSketchDecodingError sketch := by
    unfold fanoPlanePointSketchDecodingError
    apply Probability.avg_nonneg
    intro n
    apply Probability.avg_nonneg
    intro x
    exact hammingDistance_nonneg _ _
  have herror : fanoPlanePointSketchDecodingError sketch = 0 :=
    le_antisymm herrorLe herrorNonneg
  unfold fanoPlanePointSketchDecodingError at herror
  have hplane : ∀ n : NonzeroVector 3,
      Probability.avg (fun x : FanoPlanePoint n ↦
        hammingDistance (sketch n x) (fanoDecodedRowSketch sketch x.1)) = 0 := by
    apply (Probability.avg_eq_zero_iff_of_nonneg _ (fun n ↦ ?_)).mp herror
    apply Probability.avg_nonneg
    intro x
    exact hammingDistance_nonneg _ _
  intro n x
  have hx : hammingDistance (sketch n x)
      (fanoDecodedRowSketch sketch x.1) = 0 := by
    apply (Probability.avg_eq_zero_iff_of_nonneg _ (fun y ↦
      hammingDistance_nonneg (sketch n y)
        (fanoDecodedRowSketch sketch y.1))).mp (hplane n)
  apply eq_of_hammingDistance_lt_inv_card
  rw [hx]
  positivity

end
end Grassmann.BilinearForms
