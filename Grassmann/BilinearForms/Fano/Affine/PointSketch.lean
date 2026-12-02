import Grassmann.BilinearForms.Fano.Affine.CloudDecoding

/-!
# Basepoint-independent Fano point sketches

For each Fano point `x`, choose an ambient point minimizing the affine-cloud decoding error at
`x`; evaluating the medoid decoder there gives one Boolean row sketch depending only on `x`
(`fanoAffinePointSketch`). A second version (`fanoAffineSynchronizedPointSketch`) decodes all
seven Fano points at one common ambient point. In both cases the sketch error is at most the
averaged affine-cloud decoding error, and exact Fano incidence Fubini rewrites it in
plane-then-point sampling order.

## Main results

* `exists_fanoAffineLocalCrosses_pointSketchError_le`: there are local crosses whose point
  sketches have plane-ordered error at most `600 * √√(42 * highRankTail g)`.
* `exists_fanoAffineLocalCrosses_synchronizedPointSketchError_le`: the same bound for the
  synchronized sketches.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Choose an ambient point minimizing the cloud-decoding error at one Fano
point. -/
def fanoAffineReferenceAmbientPoint {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) : MatrixSpace 3 q :=
  Classical.choose (exists_le_avg (fun T : MatrixSpace 3 q ↦
    fanoAffineOverlapCloudDecodingError localCross x T))

/-- One basepoint-independent Boolean row sketch for each Fano point. -/
def fanoAffinePointSketch {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) : FanoRowSketch q :=
  fanoAffineDecodedOverlapSketch localCross x
    (fanoAffineReferenceAmbientPoint localCross x)

/-- Mean error of the affine overlap sketches at the selected ambient point
against the single decoded Fano-point sketch. -/
def fanoAffinePointSketchIncidenceError {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) : ℝ :=
  Probability.avg (fun index : FanoAffineOverlapCloudIndex x q ↦
    hammingDistance
      (fanoAffineOverlapCloudSketch localCross x
        (fanoAffineReferenceAmbientPoint localCross x) index)
      (fanoAffinePointSketch localCross x))

/-- Selecting the best ambient point costs no more than the average
cloud-decoding error at that Fano point. -/
theorem fanoAffinePointSketchIncidenceError_le_avg {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) :
    fanoAffinePointSketchIncidenceError localCross x ≤
      Probability.avg (fun T : MatrixSpace 3 q ↦
        fanoAffineOverlapCloudDecodingError localCross x T) := by
  have hreference := Classical.choose_spec
    (exists_le_avg (fun T : MatrixSpace 3 q ↦
      fanoAffineOverlapCloudDecodingError localCross x T))
  exact hreference

/-- Expanded incident-plane/local-coordinate form of the selected-point
sketch error. -/
theorem fanoAffinePointSketchIncidenceError_eq_planeCoordinateAverage {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) :
    fanoAffinePointSketchIncidenceError localCross x =
      Probability.avg (fun n : FanoPlanesThroughPoint x ↦
        Probability.avg (fun X : MatrixSpace 2 q ↦
          hammingDistance
            (fanoAffineOverlapSketch localCross x n
              (fanoAffineReferenceAmbientPoint localCross x) X)
            (fanoAffinePointSketch localCross x))) := by
  unfold fanoAffinePointSketchIncidenceError fanoAffineOverlapCloudSketch
  exact Probability.avg_prod_eq_avg_avg
    (fun (n : FanoPlanesThroughPoint x) (X : MatrixSpace 2 q) ↦
      hammingDistance
        (fanoAffineOverlapSketch localCross x n
          (fanoAffineReferenceAmbientPoint localCross x) X)
        (fanoAffinePointSketch localCross x))

/-- Average selected-point sketch error in point-then-incidence order. -/
def fanoAffinePointSketchAverageIncidenceError {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) : ℝ :=
  Probability.avg (fanoAffinePointSketchIncidenceError localCross)

/-- The average over Fano points of the point-sketch error is at most the averaged affine-cloud
decoding error. -/
theorem fanoAffinePointSketchAverageIncidenceError_le_cloud {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffinePointSketchAverageIncidenceError localCross ≤
      fanoAffineAverageOverlapCloudDecodingError localCross := by
  unfold fanoAffinePointSketchAverageIncidenceError
    fanoAffineAverageOverlapCloudDecodingError
  apply Probability.avg_le_avg
  intro x
  exact fanoAffinePointSketchIncidenceError_le_avg localCross x

/-- Error of the basepoint-independent point sketches, sampled in plane-then-point order (a
plane, then one of its points, then a local coordinate). -/
def fanoAffinePlanePointSketchError {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) : ℝ :=
  Probability.avg (fun n : NonzeroVector 3 ↦
    Probability.avg (fun x : FanoPlanePoint n ↦
      Probability.avg (fun X : MatrixSpace 2 q ↦
        hammingDistance
          (fanoAffineOverlapSketch localCross x.1 ⟨n, x.2⟩
            (fanoAffineReferenceAmbientPoint localCross x.1) X)
          (fanoAffinePointSketch localCross x.1))))

/-- Exact Fano incidence Fubini equates plane-ordered error with the
point-ordered selected-cloud error. -/
theorem fanoAffinePlanePointSketchError_eq_pointAverage {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffinePlanePointSketchError localCross =
      fanoAffinePointSketchAverageIncidenceError localCross := by
  unfold fanoAffinePlanePointSketchError
    fanoAffinePointSketchAverageIncidenceError
  rw [avg_avg_fanoIncidence_comm]
  apply Probability.avg_eq_of_const
  intro x
  rw [fanoAffinePointSketchIncidenceError_eq_planeCoordinateAverage]
  rfl

/-- The plane-ordered point-sketch error is at most the averaged affine-cloud decoding error. -/
theorem fanoAffinePlanePointSketchError_le_cloud {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffinePlanePointSketchError localCross ≤
      fanoAffineAverageOverlapCloudDecodingError localCross := by
  rw [fanoAffinePlanePointSketchError_eq_pointAverage]
  exact fanoAffinePointSketchAverageIncidenceError_le_cloud localCross

/-- Average cloud-decoding error of all Fano points at one common ambient
point. -/
def fanoAffineCloudDecodingErrorAtAmbient {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (T : MatrixSpace 3 q) : ℝ :=
  Probability.avg (fun x : NonzeroVector 3 ↦
    fanoAffineOverlapCloudDecodingError localCross x T)

/-- Choose one ambient point minimizing the mean decoding error across all
seven Fano points simultaneously. -/
def fanoAffineSynchronizedAmbientPoint {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    MatrixSpace 3 q :=
  Classical.choose (exists_le_avg (fanoAffineCloudDecodingErrorAtAmbient localCross))

/-- One synchronized Boolean row sketch per Fano point, with all seven sketches
decoded at the same ambient point. -/
def fanoAffineSynchronizedPointSketch {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) : FanoRowSketch q :=
  fanoAffineDecodedOverlapSketch localCross x
    (fanoAffineSynchronizedAmbientPoint localCross)

/-- Mean incidence/local-coordinate error of the synchronized Fano point
sketches. -/
def fanoAffineSynchronizedPointSketchError {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) : ℝ :=
  Probability.avg (fun x : NonzeroVector 3 ↦
    Probability.avg (fun index : FanoAffineOverlapCloudIndex x q ↦
      hammingDistance
        (fanoAffineOverlapCloudSketch localCross x
          (fanoAffineSynchronizedAmbientPoint localCross) index)
        (fanoAffineSynchronizedPointSketch localCross x)))

/-- Choosing one common ambient point costs no more than the full averaged
affine-cloud decoding error. -/
theorem fanoAffineSynchronizedPointSketchError_le_cloud {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffineSynchronizedPointSketchError localCross ≤
      fanoAffineAverageOverlapCloudDecodingError localCross := by
  have hreference := Classical.choose_spec
    (exists_le_avg (fanoAffineCloudDecodingErrorAtAmbient localCross))
  apply hreference.trans_eq
  unfold fanoAffineCloudDecodingErrorAtAmbient
    fanoAffineAverageOverlapCloudDecodingError
  exact Probability.avg_avg_comm _

/-- Synchronized point-sketch error in plane-then-point incidence order. -/
def fanoAffineSynchronizedPlanePointSketchError {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) : ℝ :=
  Probability.avg (fun n : NonzeroVector 3 ↦
    Probability.avg (fun x : FanoPlanePoint n ↦
      Probability.avg (fun X : MatrixSpace 2 q ↦
        hammingDistance
          (fanoAffineOverlapSketch localCross x.1 ⟨n, x.2⟩
            (fanoAffineSynchronizedAmbientPoint localCross) X)
          (fanoAffineSynchronizedPointSketch localCross x.1))))

/-- Exact incidence Fubini converts synchronized point order to synchronized
plane order. -/
theorem fanoAffineSynchronizedPlanePointSketchError_eq_pointError {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffineSynchronizedPlanePointSketchError localCross =
      fanoAffineSynchronizedPointSketchError localCross := by
  unfold fanoAffineSynchronizedPlanePointSketchError
    fanoAffineSynchronizedPointSketchError
  rw [avg_avg_fanoIncidence_comm]
  apply Probability.avg_eq_of_const
  intro x
  symm
  unfold fanoAffineOverlapCloudSketch
  exact Probability.avg_prod_eq_avg_avg
    (fun (n : FanoPlanesThroughPoint x) (X : MatrixSpace 2 q) ↦
      hammingDistance
        (fanoAffineOverlapSketch localCross x n
          (fanoAffineSynchronizedAmbientPoint localCross) X)
        (fanoAffineSynchronizedPointSketch localCross x))

/-- The plane-ordered error of the synchronized point sketches is at most the averaged
affine-cloud decoding error. -/
theorem fanoAffineSynchronizedPlanePointSketchError_le_cloud {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffineSynchronizedPlanePointSketchError localCross ≤
      fanoAffineAverageOverlapCloudDecodingError localCross := by
  rw [fanoAffineSynchronizedPlanePointSketchError_eq_pointError]
  exact fanoAffineSynchronizedPointSketchError_le_cloud localCross

/-- There are local crosses whose basepoint-independent point sketches have plane-ordered error
at most `600 * √√(42 * highRankTail g)`. -/
theorem exists_fanoAffineLocalCrosses_pointSketchError_le
    {q : ℕ} (g : MatrixSpace 3 q → Sign) :
    ∃ localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q,
      fanoAffinePlanePointSketchError localCross ≤
        600 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) := by
  obtain ⟨localCross, hcloud⟩ :=
    exists_fanoAffineLocalCrosses_cloudDecodingError_le g
  refine ⟨localCross, ?_⟩
  exact (fanoAffinePlanePointSketchError_le_cloud localCross).trans hcloud

/-- There are local crosses whose synchronized point sketches (all seven decoded at one common
ambient point) have plane-ordered error at most `600 * √√(42 * highRankTail g)`. -/
theorem exists_fanoAffineLocalCrosses_synchronizedPointSketchError_le
    {q : ℕ} (g : MatrixSpace 3 q → Sign) :
    ∃ localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q,
      fanoAffineSynchronizedPlanePointSketchError localCross ≤
        600 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) := by
  obtain ⟨localCross, hcloud⟩ :=
    exists_fanoAffineLocalCrosses_cloudDecodingError_le g
  refine ⟨localCross, ?_⟩
  exact (fanoAffineSynchronizedPlanePointSketchError_le_cloud localCross).trans hcloud

end
end Grassmann.BilinearForms
