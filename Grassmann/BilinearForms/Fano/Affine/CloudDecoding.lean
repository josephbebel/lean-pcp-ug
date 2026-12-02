import Grassmann.BilinearForms.Fano.Affine.OverlapSketch

/-!
# Medoid decoding of affine Fano overlap sketches

At a fixed Fano point `x` and ambient point `T`, the overlap sketches along `x` form a finite
cloud indexed by a plane through `x` and a local two-row coordinate. Choosing a member with
minimum mean Hamming distance to the cloud (a medoid) gives a one-row sign function
`fanoAffineDecodedOverlapSketch` whose average distance to the cloud is at most the cloud's
pairwise disagreement. Averaged over `x` and `T`, the decoding error is at most
`600 · (42 · highRankTail g)^{1/4}` (`exists_fanoAffineLocalCrosses_cloudDecodingError_le`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Index of one affine overlap sketch at a fixed Fano point and ambient point. -/
abbrev FanoAffineOverlapCloudIndex (x : NonzeroVector 3) (q : ℕ) :=
  FanoPlanesThroughPoint x × MatrixSpace 2 q

/-- One member of the affine overlap-sketch cloud. -/
def fanoAffineOverlapCloudSketch {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (T : MatrixSpace 3 q)
    (index : FanoAffineOverlapCloudIndex x q) : FanoRowSketch q :=
  fanoAffineOverlapSketch localCross x index.1 T index.2

/-- Mean Hamming disagreement of one overlap sketch with the entire cloud. -/
def fanoAffineOverlapCloudDisagreementRow {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (T : MatrixSpace 3 q)
    (index : FanoAffineOverlapCloudIndex x q) : ℝ :=
  Probability.avg (fun other : FanoAffineOverlapCloudIndex x q ↦
    hammingDistance
      (fanoAffineOverlapCloudSketch localCross x T index)
      (fanoAffineOverlapCloudSketch localCross x T other))

/-- Pairwise mean Hamming disagreement of the affine overlap-sketch cloud. -/
def fanoAffineOverlapCloudPairwiseDisagreement {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (T : MatrixSpace 3 q) : ℝ :=
  Probability.avg (fanoAffineOverlapCloudDisagreementRow localCross x T)

/-- A cloud member minimizing its mean disagreement with all members. -/
def fanoAffineOverlapCloudReference {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (T : MatrixSpace 3 q) :
    FanoAffineOverlapCloudIndex x q :=
  Classical.choose
    (exists_le_avg (fanoAffineOverlapCloudDisagreementRow localCross x T))

/-- The decoded one-row sketch: the medoid member of the affine overlap cloud. -/
def fanoAffineDecodedOverlapSketch {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (T : MatrixSpace 3 q) : FanoRowSketch q :=
  fanoAffineOverlapCloudSketch localCross x T
    (fanoAffineOverlapCloudReference localCross x T)

/-- The decoded sketch is the overlap sketch of one plane through `x` at one local coordinate. -/
theorem fanoAffineDecodedOverlapSketch_eq_reference {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (T : MatrixSpace 3 q) :
    fanoAffineDecodedOverlapSketch localCross x T =
      fanoAffineOverlapSketch localCross x
        (fanoAffineOverlapCloudReference localCross x T).1 T
        (fanoAffineOverlapCloudReference localCross x T).2 := by
  rfl

/-- Average Hamming distance of the cloud members to the decoded medoid sketch. -/
def fanoAffineOverlapCloudDecodingError {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (T : MatrixSpace 3 q) : ℝ :=
  Probability.avg (fun index : FanoAffineOverlapCloudIndex x q ↦
    hammingDistance
      (fanoAffineOverlapCloudSketch localCross x T index)
      (fanoAffineDecodedOverlapSketch localCross x T))

/-- At a fixed Fano point and ambient point, medoid decoding error is at most
the pairwise disagreement of the affine overlap cloud. -/
theorem fanoAffineOverlapCloudDecodingError_le_pairwise {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (T : MatrixSpace 3 q) :
    fanoAffineOverlapCloudDecodingError localCross x T ≤
      fanoAffineOverlapCloudPairwiseDisagreement localCross x T := by
  have href := Classical.choose_spec
    (exists_le_avg (fanoAffineOverlapCloudDisagreementRow localCross x T))
  unfold fanoAffineOverlapCloudDecodingError fanoAffineDecodedOverlapSketch
  rw [show (fun index : FanoAffineOverlapCloudIndex x q ↦
      hammingDistance
        (fanoAffineOverlapCloudSketch localCross x T index)
        (fanoAffineOverlapCloudSketch localCross x T
          (fanoAffineOverlapCloudReference localCross x T))) =
      fun index ↦
        hammingDistance
          (fanoAffineOverlapCloudSketch localCross x T
            (fanoAffineOverlapCloudReference localCross x T))
          (fanoAffineOverlapCloudSketch localCross x T index) by
    funext index
    exact hammingDistance_symm _ _]
  exact href

/-- The cloud pairwise disagreement, written as an average over planes `n, m` through `x` and
then over local coordinates `X, Y`. -/
theorem fanoAffineOverlapCloudPairwiseDisagreement_eq_planeOrder {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q)
    (x : NonzeroVector 3) (T : MatrixSpace 3 q) :
    fanoAffineOverlapCloudPairwiseDisagreement localCross x T =
      Probability.avg (fun n : FanoPlanesThroughPoint x ↦
        Probability.avg (fun m : FanoPlanesThroughPoint x ↦
          Probability.avg (fun X : MatrixSpace 2 q ↦
            Probability.avg (fun Y : MatrixSpace 2 q ↦
              hammingDistance
                (fanoAffineOverlapSketch localCross x n T X)
                (fanoAffineOverlapSketch localCross x m T Y))))) := by
  unfold fanoAffineOverlapCloudPairwiseDisagreement
    fanoAffineOverlapCloudDisagreementRow fanoAffineOverlapCloudSketch
  calc
    Probability.avg (fun index : FanoAffineOverlapCloudIndex x q ↦
        Probability.avg (fun other : FanoAffineOverlapCloudIndex x q ↦
          hammingDistance
            (fanoAffineOverlapSketch localCross x index.1 T index.2)
            (fanoAffineOverlapSketch localCross x other.1 T other.2))) =
        Probability.avg (fun n : FanoPlanesThroughPoint x ↦
          Probability.avg (fun X : MatrixSpace 2 q ↦
            Probability.avg (fun m : FanoPlanesThroughPoint x ↦
              Probability.avg (fun Y : MatrixSpace 2 q ↦
                hammingDistance
                  (fanoAffineOverlapSketch localCross x n T X)
                  (fanoAffineOverlapSketch localCross x m T Y))))) := by
      calc
        Probability.avg (fun index : FanoAffineOverlapCloudIndex x q ↦
            Probability.avg (fun other : FanoAffineOverlapCloudIndex x q ↦
              hammingDistance
                (fanoAffineOverlapSketch localCross x index.1 T index.2)
                (fanoAffineOverlapSketch localCross x other.1 T other.2))) =
            Probability.avg (fun n : FanoPlanesThroughPoint x ↦
              Probability.avg (fun X : MatrixSpace 2 q ↦
                Probability.avg (fun other : FanoAffineOverlapCloudIndex x q ↦
                  hammingDistance
                    (fanoAffineOverlapSketch localCross x n T X)
                    (fanoAffineOverlapSketch localCross x other.1 T other.2)))) := by
          exact Probability.avg_prod_eq_avg_avg
            (fun (n : FanoPlanesThroughPoint x) (X : MatrixSpace 2 q) ↦
              Probability.avg (fun other : FanoAffineOverlapCloudIndex x q ↦
                hammingDistance
                  (fanoAffineOverlapSketch localCross x n T X)
                  (fanoAffineOverlapSketch localCross x other.1 T other.2)))
        _ = Probability.avg (fun n : FanoPlanesThroughPoint x ↦
            Probability.avg (fun X : MatrixSpace 2 q ↦
              Probability.avg (fun m : FanoPlanesThroughPoint x ↦
                Probability.avg (fun Y : MatrixSpace 2 q ↦
                  hammingDistance
                    (fanoAffineOverlapSketch localCross x n T X)
                    (fanoAffineOverlapSketch localCross x m T Y))))) := by
          apply Probability.avg_eq_of_const
          intro n
          apply Probability.avg_eq_of_const
          intro X
          exact Probability.avg_prod_eq_avg_avg
            (fun (m : FanoPlanesThroughPoint x) (Y : MatrixSpace 2 q) ↦
              hammingDistance
                (fanoAffineOverlapSketch localCross x n T X)
                (fanoAffineOverlapSketch localCross x m T Y))
    _ = Probability.avg (fun n : FanoPlanesThroughPoint x ↦
        Probability.avg (fun m : FanoPlanesThroughPoint x ↦
          Probability.avg (fun X : MatrixSpace 2 q ↦
            Probability.avg (fun Y : MatrixSpace 2 q ↦
              hammingDistance
                (fanoAffineOverlapSketch localCross x n T X)
                (fanoAffineOverlapSketch localCross x m T Y))))) := by
      apply Probability.avg_eq_of_const
      intro n
      exact Probability.avg_avg_comm _

/-- Average medoid-decoding error over Fano points and ambient points. -/
def fanoAffineAverageOverlapCloudDecodingError {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) : ℝ :=
  Probability.avg (fun x : NonzeroVector 3 ↦
    Probability.avg (fun T : MatrixSpace 3 q ↦
      fanoAffineOverlapCloudDecodingError localCross x T))

/-- Averaged over Fano points and ambient points, the cloud pairwise disagreement equals the
average overlap-sketch disagreement `fanoAffineAveragePairwiseOverlapSketchDisagreement`. -/
theorem avg_fanoAffineOverlapCloudPairwiseDisagreement_eq {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    Probability.avg (fun x : NonzeroVector 3 ↦
      Probability.avg (fun T : MatrixSpace 3 q ↦
        fanoAffineOverlapCloudPairwiseDisagreement localCross x T)) =
      fanoAffineAveragePairwiseOverlapSketchDisagreement localCross := by
  unfold fanoAffineAveragePairwiseOverlapSketchDisagreement
  apply Probability.avg_eq_of_const
  intro x
  simp_rw [fanoAffineOverlapCloudPairwiseDisagreement_eq_planeOrder]
  unfold fanoAffinePointPairwiseOverlapSketchDisagreement
  calc
    Probability.avg (fun T : MatrixSpace 3 q ↦
        Probability.avg (fun n : FanoPlanesThroughPoint x ↦
          Probability.avg (fun m : FanoPlanesThroughPoint x ↦
            Probability.avg (fun X : MatrixSpace 2 q ↦
              Probability.avg (fun Y : MatrixSpace 2 q ↦
                hammingDistance
                  (fanoAffineOverlapSketch localCross x n T X)
                  (fanoAffineOverlapSketch localCross x m T Y)))))) =
        Probability.avg (fun n : FanoPlanesThroughPoint x ↦
          Probability.avg (fun T : MatrixSpace 3 q ↦
            Probability.avg (fun m : FanoPlanesThroughPoint x ↦
              Probability.avg (fun X : MatrixSpace 2 q ↦
                Probability.avg (fun Y : MatrixSpace 2 q ↦
                  hammingDistance
                    (fanoAffineOverlapSketch localCross x n T X)
                    (fanoAffineOverlapSketch localCross x m T Y)))))) := by
      exact Probability.avg_avg_comm _
    _ = Probability.avg (fun n : FanoPlanesThroughPoint x ↦
        Probability.avg (fun m : FanoPlanesThroughPoint x ↦
          Probability.avg (fun T : MatrixSpace 3 q ↦
            Probability.avg (fun X : MatrixSpace 2 q ↦
              Probability.avg (fun Y : MatrixSpace 2 q ↦
                hammingDistance
                  (fanoAffineOverlapSketch localCross x n T X)
                  (fanoAffineOverlapSketch localCross x m T Y)))))) := by
      apply Probability.avg_eq_of_const
      intro n
      exact Probability.avg_avg_comm _

/-- The average medoid-decoding error is at most the average pairwise overlap-sketch
disagreement. -/
theorem fanoAffineAverageOverlapCloudDecodingError_le_pairwise {q : ℕ}
    (localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q) :
    fanoAffineAverageOverlapCloudDecodingError localCross ≤
      fanoAffineAveragePairwiseOverlapSketchDisagreement localCross := by
  unfold fanoAffineAverageOverlapCloudDecodingError
  apply le_trans (Probability.avg_le_avg (fun x ↦ Probability.avg_le_avg (fun T ↦
    fanoAffineOverlapCloudDecodingError_le_pairwise localCross x T)))
  exact le_of_eq (avg_fanoAffineOverlapCloudPairwiseDisagreement_eq localCross)

/-- There is a family of affine-local crosses whose average medoid-decoding error is at most
`600 · (42 · highRankTail g)^{1/4}`. -/
theorem exists_fanoAffineLocalCrosses_cloudDecodingError_le
    {q : ℕ} (g : MatrixSpace 3 q → Sign) :
    ∃ localCross : NonzeroVector 3 → MatrixSpace 3 q → Cross 2 q,
      fanoAffineAverageOverlapCloudDecodingError localCross ≤
        600 * Real.sqrt (Real.sqrt
          (42 * highRankTail (fun T ↦ (g T : ℝ)))) := by
  obtain ⟨localCross, hoverlap⟩ :=
    exists_fanoAffineLocalCrosses_pairwiseOverlapSketchDisagreement_le g
  refine ⟨localCross, ?_⟩
  exact (fanoAffineAverageOverlapCloudDecodingError_le_pairwise localCross).trans hoverlap

end
end Grassmann.BilinearForms
