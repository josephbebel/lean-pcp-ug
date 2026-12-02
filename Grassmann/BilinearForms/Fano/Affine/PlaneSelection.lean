import Grassmann.BilinearForms.Fano.Affine.PointSketch

/-!
# Selecting one affine generalized cross per Fano plane

The synchronized point-sketch error (`fanoAffineSynchronizedPlanePointSketchError`) is an average
over the three Fano points and all local coordinates `X` of each plane. Exchanging the averages
and minimizing selects one coordinate per plane. At that coordinate a single `Cross 2 q`,
`fanoAffineSelectedPlaneCross`, supplies all three one-row overlap sketches of the plane, and
there are local crosses for which these sketches are on average within
`600 · (42 · highRankTail g)^{1/4}` of the synchronized point sketches
(`exists_fanoAffineLocalCrosses_selectedPlanePointSketchError_le`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Mean error at one local coordinate of a Fano plane against the three
synchronized point sketches on that plane. -/
def fanoAffinePlaneCoordinateError {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (X : MatrixSpace 2 q) : ℝ :=
  Probability.avg (fun x : FanoPlanePoint n ↦
    hammingDistance
      (fanoAffineOverlapSketch localCross x.1 ⟨n, x.2⟩
        (fanoAffineSynchronizedAmbientPoint localCross) X)
      (fanoAffineSynchronizedPointSketch localCross x.1))

/-- Average of `fanoAffinePlaneCoordinateError` over Fano planes and local coordinates. -/
def fanoAffinePlaneCoordinateAverageError {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) : ℝ :=
  Probability.avg (fun n : NonzeroVector 3 ↦
    Probability.avg (fanoAffinePlaneCoordinateError localCross n))

/-- Exchanging the point and coordinate averages identifies the plane-coordinate error with the
synchronized plane-point error. -/
theorem fanoAffinePlaneCoordinateAverageError_eq_synchronizedError {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffinePlaneCoordinateAverageError localCross =
      fanoAffineSynchronizedPlanePointSketchError localCross := by
  unfold fanoAffinePlaneCoordinateAverageError fanoAffinePlaneCoordinateError
    fanoAffineSynchronizedPlanePointSketchError
  apply Probability.avg_eq_of_const
  intro n
  exact Probability.avg_avg_comm _

/-- A local coordinate at which the three-point overlap error of the Fano plane `n` is at most its
average. -/
def fanoAffineSelectedPlaneCoordinate {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) : MatrixSpace 2 q :=
  Classical.choose (exists_le_avg (fanoAffinePlaneCoordinateError localCross n))

/-- The two-row generalized cross selected for the Fano plane `n`: the local cross at the base
point given by the synchronized ambient point and the selected coordinate. -/
def fanoAffineSelectedPlaneCross {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) : Cross 2 q :=
  localCross n
    (fanoAffineSynchronizedAmbientPoint localCross +
      (fanoPlaneFrame n).1 * fanoAffineSelectedPlaneCoordinate localCross n)

/-- The one-row overlap sketch of the selected cross of plane `n` at one of its three Fano
points. -/
def fanoAffineSelectedPlaneOverlapSketch {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (x : FanoPlanePoint n) : FanoRowSketch q :=
  fun z ↦ fanoAffineSelectedPlaneCross localCross n
    (fanoAffineSelectedPlaneCoordinate localCross n +
      outerProduct (fanoPlanePointCoordinate n x).1 z)

/-- The overlap sketch of the selected plane cross is the affine overlap sketch at the
synchronized ambient point and the selected coordinate. -/
theorem fanoAffineSelectedPlaneOverlapSketch_eq_affineOverlap {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (n : NonzeroVector 3) (x : FanoPlanePoint n) :
    fanoAffineSelectedPlaneOverlapSketch localCross n x =
      fanoAffineOverlapSketch localCross x.1 ⟨n, x.2⟩
        (fanoAffineSynchronizedAmbientPoint localCross)
        (fanoAffineSelectedPlaneCoordinate localCross n) := by
  funext z
  exact (fanoAffineOverlapSketch_eq_localCross localCross x.1 ⟨n, x.2⟩
    (fanoAffineSynchronizedAmbientPoint localCross)
    (fanoAffineSelectedPlaneCoordinate localCross n) z).symm

/-- Average error of the three one-row sketches of the fixed selected cross
from each plane against the synchronized Fano-point sketches. -/
def fanoAffineSelectedPlanePointSketchError {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) : ℝ :=
  Probability.avg (fun n : NonzeroVector 3 ↦
    Probability.avg (fun x : FanoPlanePoint n ↦
      hammingDistance
        (fanoAffineSelectedPlaneOverlapSketch localCross n x)
        (fanoAffineSynchronizedPointSketch localCross x.1)))

/-- The selected plane-cross error is the average over planes of the coordinate error at the
selected coordinate. -/
theorem fanoAffineSelectedPlanePointSketchError_eq_selectedCoordinateError {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffineSelectedPlanePointSketchError localCross =
      Probability.avg (fun n : NonzeroVector 3 ↦
        fanoAffinePlaneCoordinateError localCross n
          (fanoAffineSelectedPlaneCoordinate localCross n)) := by
  unfold fanoAffineSelectedPlanePointSketchError fanoAffinePlaneCoordinateError
  apply Probability.avg_eq_of_const
  intro n
  apply Probability.avg_eq_of_const
  intro x
  rw [fanoAffineSelectedPlaneOverlapSketch_eq_affineOverlap]

/-- Selecting the coordinate in each plane does not increase the synchronized plane-point sketch
error. -/
theorem fanoAffineSelectedPlanePointSketchError_le_synchronizedError {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffineSelectedPlanePointSketchError localCross ≤
      fanoAffineSynchronizedPlanePointSketchError localCross := by
  rw [fanoAffineSelectedPlanePointSketchError_eq_selectedCoordinateError]
  rw [← fanoAffinePlaneCoordinateAverageError_eq_synchronizedError]
  unfold fanoAffinePlaneCoordinateAverageError
  apply Probability.avg_le_avg
  intro n
  exact Classical.choose_spec
    (exists_le_avg (fanoAffinePlaneCoordinateError localCross n))

/-- The selected plane-cross error is at most the average medoid-decoding error. -/
theorem fanoAffineSelectedPlanePointSketchError_le_cloud {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffineSelectedPlanePointSketchError localCross ≤
      fanoAffineAverageOverlapCloudDecodingError localCross := by
  exact (fanoAffineSelectedPlanePointSketchError_le_synchronizedError localCross).trans
    (fanoAffineSynchronizedPlanePointSketchError_le_cloud localCross)

/-- There is a family of affine-local crosses for which the selected `Cross 2 q` of each Fano
plane has its three overlap sketches within average Hamming distance
`600 · (42 · highRankTail g)^{1/4}` of the seven synchronized point sketches. -/
theorem exists_fanoAffineLocalCrosses_selectedPlanePointSketchError_le
    {q : ℕ} (g : MatrixSpace 3 q → Sign) :
    ∃ localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q,
      fanoAffineSelectedPlanePointSketchError localCross ≤
        600 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) := by
  obtain ⟨localCross, hcloud⟩ :=
    exists_fanoAffineLocalCrosses_cloudDecodingError_le g
  refine ⟨localCross, ?_⟩
  exact (fanoAffineSelectedPlanePointSketchError_le_cloud localCross).trans hcloud

end
end Grassmann.BilinearForms
