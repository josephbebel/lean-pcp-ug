import Slice.LowDegreeTest.Matching.Transport

/-!
# Transporting cube points along a permutation

The cube point `matchingTransportCube M σ b` selects, in `matchingTransport M σ`, the images
of the vertices selected by `b`, so that the completion is transported by `σ`
(`matchingTransport_completion_image`).
-/

namespace Slice.LowDegreeTest

/-- The cube point that selects in `matchingTransport M σ` the image under `σ` of the vertex
selected by `b` in `M`: `true` at `k` exactly when that image is the left endpoint. -/
def matchingTransportCube {n : ℕ} (M : PerfectMatching n)
    (σ : Fin (2 * n) ≃ Fin (2 * n)) (b : BooleanCube n) : BooleanCube n :=
  fun k => decide
    (σ (matchingSelectedVertex M b k) = (matchingTransport M σ).left k)

lemma matchingTransport_selectedVertex {n : ℕ} (M : PerfectMatching n)
    (σ : Fin (2 * n) ≃ Fin (2 * n)) (b : BooleanCube n) (k : Fin n) :
    matchingSelectedVertex (matchingTransport M σ)
        (matchingTransportCube M σ b) k =
      σ (matchingSelectedVertex M b k) := by
  have hne : M.left k ≠ M.right k := ne_of_lt (M.left_lt_right k)
  have hner : M.right k ≠ M.left k := Ne.symm hne
  cases hbit : b k with
  | false =>
      by_cases hle : σ (M.left k) ≤ σ (M.right k)
      · simp [matchingTransportCube, matchingSelectedVertex, matchingTransport,
          hbit, hle, hner]
      · have hge : σ (M.right k) ≤ σ (M.left k) := le_of_not_ge hle
        simp [matchingTransportCube, matchingSelectedVertex, matchingTransport,
          hbit, hge]
  | true =>
      by_cases hle : σ (M.left k) ≤ σ (M.right k)
      · simp [matchingTransportCube, matchingSelectedVertex, matchingTransport,
          hbit, hle]
      · have hge : σ (M.right k) ≤ σ (M.left k) := le_of_not_ge hle
        simp [matchingTransportCube, matchingSelectedVertex, matchingTransport,
          hbit, hge, hne]

lemma matchingTransport_completion_image {n : ℕ} (M : PerfectMatching n)
    (σ : Fin (2 * n) ≃ Fin (2 * n)) (b : BooleanCube n) :
    (matchingCompletion (matchingTransport M σ)
      (matchingTransportCube M σ b)).1 =
      (matchingCompletion M b).1.image σ := by
  rw [show (matchingCompletion (matchingTransport M σ)
      (matchingTransportCube M σ b)).1 =
      Finset.univ.image (fun k =>
        matchingSelectedVertex (matchingTransport M σ)
          (matchingTransportCube M σ b) k) by rfl]
  rw [show (matchingCompletion M b).1 =
      Finset.univ.image (matchingSelectedVertex M b) by rfl]
  rw [Finset.image_image]
  congr 1
  funext k
  exact matchingTransport_selectedVertex M σ b k

end Slice.LowDegreeTest
