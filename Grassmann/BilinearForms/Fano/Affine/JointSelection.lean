import Grassmann.BilinearForms.Fano.Affine.SelectedOverlapAgreement

/-!
# Joint overlap and affine-slice selection

The coordinate chosen for a Fano plane has to control two quantities at once: the disagreement
of the plane's overlap sketches with the decoded point sketches, and the Hamming error of the
selected `Cross 2 q` against `g` on that affine plane. This file chooses one common ambient point
and then one coordinate per plane minimizing the sum of the two errors
(`fanoAffineJointErrorAtAmbient`, `fanoAffineJointPlaneCoordinateError`), so that both bounds
hold for the same crosses. The resulting overlap error plus slice error is at most
`900 · (42 · highRankTail g)^{1/4}`
(`exists_fanoAffineLocalCrosses_jointOverlap_add_sliceError_le`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Hamming distance from the restriction of `g` to the affine plane based at `T + U X`
(`U = fanoPlaneFrame n`) to the local cross attached to that base point. -/
def fanoAffineSliceErrorAtAmbient {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (T : MatrixSpace 3 q)
    (X : MatrixSpace 2 q) : ℝ :=
  hammingDistance
    (rowAffineRestriction g
      (T + (fanoPlaneFrame n).1 * X) (fanoPlaneFrame n).1)
    (fun Z ↦ localCross n (T + (fanoPlaneFrame n).1 * X) Z)

/-- Averaging the slice error over the ambient point `T` and the local coordinate `X` gives the
affine-local error `fanoAffineLocalCrossAverageError`. -/
theorem avg_fanoAffineSliceErrorAtAmbient_eq_localCrossAverageError {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    Probability.avg (fun T : MatrixSpace 3 q ↦
      Probability.avg (fun n : NonzeroVector 3 ↦
        Probability.avg (fanoAffineSliceErrorAtAmbient g localCross n T))) =
      fanoAffineLocalCrossAverageError g localCross := by
  calc
    Probability.avg (fun T : MatrixSpace 3 q ↦
        Probability.avg (fun n : NonzeroVector 3 ↦
          Probability.avg (fanoAffineSliceErrorAtAmbient g localCross n T))) =
        Probability.avg (fun n : NonzeroVector 3 ↦
          Probability.avg (fun T : MatrixSpace 3 q ↦
            Probability.avg (fanoAffineSliceErrorAtAmbient g localCross n T))) := by
      exact Probability.avg_avg_comm _
    _ = Probability.avg (fun n : NonzeroVector 3 ↦
        Probability.avg (fun X : MatrixSpace 2 q ↦
          Probability.avg (fun T : MatrixSpace 3 q ↦
            fanoAffineSliceErrorAtAmbient g localCross n T X))) := by
      apply Probability.avg_eq_of_const
      intro n
      exact Probability.avg_avg_comm _
    _ = Probability.avg (fun n : NonzeroVector 3 ↦
        Probability.avg (fun X : MatrixSpace 2 q ↦
          Probability.avg (fun T₀ : MatrixSpace 3 q ↦
            hammingDistance
              (rowAffineRestriction g T₀ (fanoPlaneFrame n).1)
              (fun Z ↦ localCross n T₀ Z)))) := by
      apply Probability.avg_eq_of_const
      intro n
      apply Probability.avg_eq_of_const
      intro X
      exact avg_matrix_add ((fanoPlaneFrame n).1 * X)
        (fun T₀ : MatrixSpace 3 q ↦
          hammingDistance
            (rowAffineRestriction g T₀ (fanoPlaneFrame n).1)
            (fun Z ↦ localCross n T₀ Z))
    _ = Probability.avg (fun n : NonzeroVector 3 ↦
        Probability.avg (fun T₀ : MatrixSpace 3 q ↦
          Probability.avg (fun _X : MatrixSpace 2 q ↦
            hammingDistance
              (rowAffineRestriction g T₀ (fanoPlaneFrame n).1)
              (fun Z ↦ localCross n T₀ Z)))) := by
      apply Probability.avg_eq_of_const
      intro n
      exact (Probability.avg_avg_comm _).symm
    _ = fanoAffineLocalCrossAverageError g localCross := by
      unfold fanoAffineLocalCrossAverageError fanoAffineLocalCrossError
      apply Probability.avg_eq_of_const
      intro n
      apply Probability.avg_eq_of_const
      intro T₀
      rw [Probability.avg_const]

/-- At a fixed ambient point `T`, the average over planes `n`, points `x` of `n` and local
coordinates of the distance between the overlap sketch and the decoded sketch at `x`. -/
def fanoAffinePlanePointErrorAtAmbient {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (T : MatrixSpace 3 q) : ℝ :=
  Probability.avg (fun n : NonzeroVector 3 ↦
    Probability.avg (fun x : FanoPlanePoint n ↦
      Probability.avg (fun X : MatrixSpace 2 q ↦
        hammingDistance
          (fanoAffineOverlapSketch localCross x.1 ⟨n, x.2⟩ T X)
          (fanoAffineDecodedOverlapSketch localCross x.1 T))))

/-- Exchanging incidence averages identifies the fixed-ambient plane error with the cloud
decoding error at that ambient point. -/
theorem fanoAffinePlanePointErrorAtAmbient_eq_cloud {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (T : MatrixSpace 3 q) :
    fanoAffinePlanePointErrorAtAmbient localCross T =
      fanoAffineCloudDecodingErrorAtAmbient localCross T := by
  unfold fanoAffinePlanePointErrorAtAmbient
    fanoAffineCloudDecodingErrorAtAmbient
  rw [avg_avg_fanoIncidence_comm]
  apply Probability.avg_eq_of_const
  intro x
  unfold fanoAffineOverlapCloudDecodingError
    fanoAffineOverlapCloudSketch
  symm
  exact Probability.avg_prod_eq_avg_avg
    (fun (n : FanoPlanesThroughPoint x) (X : MatrixSpace 2 q) ↦
      hammingDistance
        (fanoAffineOverlapSketch localCross x n T X)
        (fanoAffineDecodedOverlapSketch localCross x T))

/-- Joint error at one ambient point: cloud decoding error plus the average affine-slice error of
the local crosses. -/
def fanoAffineJointErrorAtAmbient {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (T : MatrixSpace 3 q) : ℝ :=
  fanoAffineCloudDecodingErrorAtAmbient localCross T +
    Probability.avg (fun n : NonzeroVector 3 ↦
      Probability.avg (fanoAffineSliceErrorAtAmbient g localCross n T))

/-- The average joint error is the average cloud decoding error plus the affine-local error. -/
theorem avg_fanoAffineJointErrorAtAmbient {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    Probability.avg (fanoAffineJointErrorAtAmbient g localCross) =
      fanoAffineAverageOverlapCloudDecodingError localCross +
        fanoAffineLocalCrossAverageError g localCross := by
  unfold fanoAffineJointErrorAtAmbient
  rw [Probability.avg_add]
  rw [show Probability.avg (fun T : MatrixSpace 3 q ↦
      fanoAffineCloudDecodingErrorAtAmbient localCross T) =
      fanoAffineAverageOverlapCloudDecodingError localCross by
    unfold fanoAffineCloudDecodingErrorAtAmbient
      fanoAffineAverageOverlapCloudDecodingError
    exact Probability.avg_avg_comm _]
  rw [avg_fanoAffineSliceErrorAtAmbient_eq_localCrossAverageError]

/-- An ambient point at which the joint error is at most its average. -/
def fanoAffineJointAmbientPoint {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    MatrixSpace 3 q :=
  Classical.choose (exists_le_avg (fanoAffineJointErrorAtAmbient g localCross))

/-- The point sketch at `x` decoded at the joint ambient point. -/
def fanoAffineJointPointSketch {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) : FanoRowSketch q :=
  fanoAffineDecodedOverlapSketch localCross x
    (fanoAffineJointAmbientPoint g localCross)

/-- Overlap error plus slice error at one coordinate `X` of the Fano plane `n`, at the joint
ambient point. -/
def fanoAffineJointPlaneCoordinateError {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (X : MatrixSpace 2 q) : ℝ :=
  Probability.avg (fun x : FanoPlanePoint n ↦
      hammingDistance
        (fanoAffineOverlapSketch localCross x.1 ⟨n, x.2⟩
          (fanoAffineJointAmbientPoint g localCross) X)
        (fanoAffineJointPointSketch g localCross x.1)) +
    fanoAffineSliceErrorAtAmbient g localCross n
      (fanoAffineJointAmbientPoint g localCross) X

/-- Averaged over planes and coordinates, the coordinate objective equals the joint error at the
joint ambient point. -/
theorem avg_fanoAffineJointPlaneCoordinateError {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    Probability.avg (fun n : NonzeroVector 3 ↦
      Probability.avg (fanoAffineJointPlaneCoordinateError g localCross n)) =
      fanoAffineJointErrorAtAmbient g localCross
        (fanoAffineJointAmbientPoint g localCross) := by
  let T := fanoAffineJointAmbientPoint g localCross
  let overlapError : (n : NonzeroVector 3) → MatrixSpace 2 q → ℝ :=
    fun n X ↦ Probability.avg (fun x : FanoPlanePoint n ↦
      hammingDistance
        (fanoAffineOverlapSketch localCross x.1 ⟨n, x.2⟩ T X)
        (fanoAffineDecodedOverlapSketch localCross x.1 T))
  let sliceError : (n : NonzeroVector 3) → MatrixSpace 2 q → ℝ :=
    fun n X ↦ fanoAffineSliceErrorAtAmbient g localCross n T X
  change Probability.avg (fun n : NonzeroVector 3 ↦
      Probability.avg (fun X : MatrixSpace 2 q ↦
        overlapError n X + sliceError n X)) =
    fanoAffineCloudDecodingErrorAtAmbient localCross T +
      Probability.avg (fun n : NonzeroVector 3 ↦ Probability.avg (sliceError n))
  calc
    Probability.avg (fun n : NonzeroVector 3 ↦
        Probability.avg (fun X : MatrixSpace 2 q ↦
          overlapError n X + sliceError n X)) =
        Probability.avg (fun n : NonzeroVector 3 ↦
          Probability.avg (overlapError n) + Probability.avg (sliceError n)) := by
      apply Probability.avg_eq_of_const
      intro n
      rw [Probability.avg_add]
    _ = Probability.avg (fun n : NonzeroVector 3 ↦ Probability.avg (overlapError n)) +
        Probability.avg (fun n : NonzeroVector 3 ↦ Probability.avg (sliceError n)) := by
      rw [Probability.avg_add]
    _ = fanoAffinePlanePointErrorAtAmbient localCross T +
        Probability.avg (fun n : NonzeroVector 3 ↦ Probability.avg (sliceError n)) := by
      apply congrArg (fun e : ℝ =>
        e + Probability.avg (fun n : NonzeroVector 3 ↦ Probability.avg (sliceError n)))
      unfold fanoAffinePlanePointErrorAtAmbient overlapError
      apply Probability.avg_eq_of_const
      intro n
      exact Probability.avg_avg_comm _
    _ = fanoAffineCloudDecodingErrorAtAmbient localCross T +
        Probability.avg (fun n : NonzeroVector 3 ↦ Probability.avg (sliceError n)) := by
      rw [fanoAffinePlanePointErrorAtAmbient_eq_cloud]

/-- A coordinate of the Fano plane `n` at which the joint coordinate objective is at most its
average. -/
def fanoAffineJointSelectedPlaneCoordinate {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) : MatrixSpace 2 q :=
  Classical.choose
    (exists_le_avg (fanoAffineJointPlaneCoordinateError g localCross n))

/-- Average over Fano planes of the joint coordinate objective at the selected coordinate. -/
def fanoAffineJointSelectedPlaneError {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) : ℝ :=
  Probability.avg (fun n : NonzeroVector 3 ↦
    fanoAffineJointPlaneCoordinateError g localCross n
      (fanoAffineJointSelectedPlaneCoordinate g localCross n))

/-- After choosing the joint ambient point and coordinates, the joint error is at most the average
cloud decoding error plus the affine-local error. -/
theorem fanoAffineJointSelectedPlaneError_le {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffineJointSelectedPlaneError g localCross ≤
      fanoAffineAverageOverlapCloudDecodingError localCross +
        fanoAffineLocalCrossAverageError g localCross := by
  calc
    fanoAffineJointSelectedPlaneError g localCross ≤
        Probability.avg (fun n : NonzeroVector 3 ↦
          Probability.avg (fanoAffineJointPlaneCoordinateError g localCross n)) := by
      unfold fanoAffineJointSelectedPlaneError
      apply Probability.avg_le_avg
      intro n
      exact Classical.choose_spec
        (exists_le_avg (fanoAffineJointPlaneCoordinateError g localCross n))
    _ = fanoAffineJointErrorAtAmbient g localCross
        (fanoAffineJointAmbientPoint g localCross) :=
      avg_fanoAffineJointPlaneCoordinateError g localCross
    _ ≤ Probability.avg (fanoAffineJointErrorAtAmbient g localCross) :=
      Classical.choose_spec
        (exists_le_avg (fanoAffineJointErrorAtAmbient g localCross))
    _ = fanoAffineAverageOverlapCloudDecodingError localCross +
        fanoAffineLocalCrossAverageError g localCross :=
      avg_fanoAffineJointErrorAtAmbient g localCross

/-- There is a family of affine-local crosses whose joint selected-plane error is at most
`900 · (42 · highRankTail g)^{1/4}`. -/
theorem exists_fanoAffineLocalCrosses_jointSelectedPlaneError_le
    {q : ℕ} (g : MatrixSpace 3 q → Sign) :
    ∃ localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q,
      fanoAffineJointSelectedPlaneError g localCross ≤
        900 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) := by
  obtain ⟨localCross, hlocal⟩ := exists_fanoAffineLocalCrosses g
  refine ⟨localCross, ?_⟩
  have hcloud : fanoAffineAverageOverlapCloudDecodingError localCross ≤
      2 * fanoAffineLocalCrossAverageError g localCross :=
    (fanoAffineAverageOverlapCloudDecodingError_le_pairwise localCross).trans
      (fanoAffineAveragePairwiseOverlapSketchDisagreement_le g localCross)
  calc
    fanoAffineJointSelectedPlaneError g localCross ≤
        fanoAffineAverageOverlapCloudDecodingError localCross +
          fanoAffineLocalCrossAverageError g localCross :=
      fanoAffineJointSelectedPlaneError_le g localCross
    _ ≤ 3 * fanoAffineLocalCrossAverageError g localCross := by
      linarith
    _ ≤ 3 * (300 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ))))) := by
      exact mul_le_mul_of_nonneg_left hlocal (by norm_num)
    _ = 900 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) := by
      ring

/-- The two-row cross selected jointly for the Fano plane `n`: the local cross at the base point
given by the joint ambient point and the jointly selected coordinate. -/
def fanoAffineJointSelectedPlaneCross {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) : Cross 2 q :=
  localCross n
    (fanoAffineJointAmbientPoint g localCross +
      (fanoPlaneFrame n).1 *
        fanoAffineJointSelectedPlaneCoordinate g localCross n)

/-- The overlap sketch of the jointly selected cross of plane `n` at one of its Fano points. -/
def fanoAffineJointSelectedPlaneOverlapSketch {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (x : FanoPlanePoint n) : FanoRowSketch q :=
  fun z ↦ fanoAffineJointSelectedPlaneCross g localCross n
    (fanoAffineJointSelectedPlaneCoordinate g localCross n +
      outerProduct (fanoPlanePointCoordinate n x).1 z)

/-- The overlap sketch of the jointly selected cross is the affine overlap sketch entering the
joint coordinate objective. -/
theorem fanoAffineJointSelectedPlaneOverlapSketch_eq {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (x : FanoPlanePoint n) :
    fanoAffineJointSelectedPlaneOverlapSketch g localCross n x =
      fanoAffineOverlapSketch localCross x.1 ⟨n, x.2⟩
        (fanoAffineJointAmbientPoint g localCross)
        (fanoAffineJointSelectedPlaneCoordinate g localCross n) := by
  funext z
  exact (fanoAffineOverlapSketch_eq_localCross localCross x.1 ⟨n, x.2⟩
    (fanoAffineJointAmbientPoint g localCross)
    (fanoAffineJointSelectedPlaneCoordinate g localCross n) z).symm

/-- Average Hamming distance between the overlap sketches of the jointly selected plane crosses
and the joint point sketches. -/
def fanoAffineJointSelectedOverlapError {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) : ℝ :=
  Probability.avg (fun n : NonzeroVector 3 ↦
    Probability.avg (fun x : FanoPlanePoint n ↦
      hammingDistance
        (fanoAffineJointSelectedPlaneOverlapSketch g localCross n x)
        (fanoAffineJointPointSketch g localCross x.1)))

/-- Average Hamming error of the jointly selected plane crosses against the restrictions of `g`
to their affine planes. -/
def fanoAffineJointSelectedSliceError {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) : ℝ :=
  Probability.avg (fun n : NonzeroVector 3 ↦
    fanoAffineSliceErrorAtAmbient g localCross n
      (fanoAffineJointAmbientPoint g localCross)
      (fanoAffineJointSelectedPlaneCoordinate g localCross n))

/-- The joint selected-plane error is the overlap error plus the slice error of the jointly
selected crosses. -/
theorem fanoAffineJointSelectedPlaneError_eq_add {q : ℕ}
    (g : MatrixSpace 3 q → Sign)
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffineJointSelectedPlaneError g localCross =
      fanoAffineJointSelectedOverlapError g localCross +
        fanoAffineJointSelectedSliceError g localCross := by
  unfold fanoAffineJointSelectedPlaneError
    fanoAffineJointPlaneCoordinateError
    fanoAffineJointSelectedOverlapError
    fanoAffineJointSelectedSliceError
  rw [Probability.avg_add]
  refine congrArg (fun e : ℝ => e + _) ?_
  apply Probability.avg_eq_of_const
  intro n
  apply Probability.avg_eq_of_const
  intro x
  rw [fanoAffineJointSelectedPlaneOverlapSketch_eq]

/-- There is a family of affine-local crosses for which the overlap error plus the slice error of
the jointly selected plane crosses is at most `900 · (42 · highRankTail g)^{1/4}`. -/
theorem exists_fanoAffineLocalCrosses_jointOverlap_add_sliceError_le
    {q : ℕ} (g : MatrixSpace 3 q → Sign) :
    ∃ localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q,
      fanoAffineJointSelectedOverlapError g localCross +
          fanoAffineJointSelectedSliceError g localCross ≤
        900 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) := by
  obtain ⟨localCross, hjoint⟩ :=
    exists_fanoAffineLocalCrosses_jointSelectedPlaneError_le g
  refine ⟨localCross, ?_⟩
  rw [← fanoAffineJointSelectedPlaneError_eq_add]
  exact hjoint

end
end Grassmann.BilinearForms
