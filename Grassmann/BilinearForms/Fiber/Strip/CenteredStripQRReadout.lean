import Boolean.FiniteGroup.Cayley
import Grassmann.HGraph.Basic
import Probability.Average.Basic
import Probability.Average.Lemmas
import UniqueGames.Walk.DictatorSubspaces
import UniqueGames.Walk.DotPairingNondegenerate
import Grassmann.BilinearForms.Fiber.Strip.CenteredStripAnchor
import Grassmann.BilinearForms.Fiber.Fourier.TensorProjectionEnergy

/-! Actual QR anchor density control for the transposed P-flattening readout. -/

noncomputable section
namespace Grassmann.BilinearForms
open Grassmann.BilinearForms Boolean AffineStrips Anchors Classical
open scoped BigOperators

/-- The actual one-dimensional QR anchor for a flattened column readout. -/
def bilinearQRReadoutAnchor {n : ℕ} (B : MatrixSpace n n) : ProperCutAnchor n where
  singletonP := ⊥
  singletonQ := ⊥
  singletonR := ⊥
  bilinearPQ := ⊥
  bilinearPR := ⊥
  bilinearQR := Submodule.span F2 {B}

theorem complexity_bilinearQRReadoutAnchor_le {n : ℕ} (B : MatrixSpace n n) :
    (bilinearQRReadoutAnchor B).complexity ≤ 1 := by
  unfold ProperCutAnchor.complexity bilinearQRReadoutAnchor
  dsimp only
  rw [finrank_bot, finrank_bot]
  by_cases hB : B = 0
  · rw [hB, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
    norm_num
  · rw [finrank_span_singleton (K := F2) hB]

/-- Every frequency in the actual transposed U-flattening ruling belongs to
its original QR anchor. -/
theorem transposeFlattenU_ruling_mem_anchor {n : ℕ} (w : Fin (n*n) → F2)
    (z : Fin n → F2) :
    (tensorFlattenU n n n).symm (outerProduct w z).transpose ∈
      (bilinearQRReadoutAnchor (fun j k => w (finProdFinEquiv (j,k)))).frequencySpace := by
  apply Submodule.mem_sup_right
  refine ⟨fun i => ⟨z i • (fun j k => w (finProdFinEquiv (j,k))),
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))⟩, ?_⟩
  ext i j k
  change z i * w (finProdFinEquiv (j,k)) = w (finProdFinEquiv (j,k)) * z i
  ring

/-- The proper-cut anchor cap controls the genuine transposed U-readout
fiber; equality follows from its retained Fourier ruling. -/
theorem conditionalTransposeFlattenU_le_anchor {n : ℕ}
    (f : TensorSpace n n n → ℝ) (Delta : ℝ)
    (hAnchor : ∀ D : ProperCutAnchor n, D.complexity ≤ 2 →
      ∀ x, tensorFiberDensity D.frequencySpace f x ≤ Delta)
    (w : NonzeroVector (n*n)) (z : Fin n → F2) :
    conditionalRowAverage w.val
      (fun M : MatrixSpace (n*n) n => f ((tensorFlattenU n n n).symm M.transpose)) z ≤ Delta := by
  let D := bilinearQRReadoutAnchor (fun j k => w.val (finProdFinEquiv (j,k)))
  let g := tensorSubmoduleProjection D.frequencySpace f
  have hD : D.complexity ≤ 2 := (complexity_bilinearQRReadoutAnchor_le _).trans (by norm_num)
  have hg (x) : g x ≤ Delta := by
    dsimp [g]
    rw [tensorSubmoduleProjection_eq_fiberDensity]
    exact hAnchor D hD x
  have hcoeff (u : Fin n → F2) :
      matrixFourierCoeff (fun M : MatrixSpace (n*n) n => f ((tensorFlattenU n n n).symm M.transpose))
        (outerProduct w.val u) =
      matrixFourierCoeff (fun M : MatrixSpace (n*n) n => g ((tensorFlattenU n n n).symm M.transpose))
        (outerProduct w.val u) := by
    have he (h : TensorSpace n n n → ℝ) :
        matrixFourierCoeff (fun M : MatrixSpace (n*n) n => h ((tensorFlattenU n n n).symm M.transpose))
          (outerProduct w.val u) =
        tensorFourierCoeff h ((tensorFlattenU n n n).symm (outerProduct w.val u).transpose) := by
      rw [tensorFourierCoeff_eq_matrixFourierCoeff_tensorFlattenU, Equiv.apply_symm_apply]
      have hc := matrixFourierCoeff_transpose (fun M => h ((tensorFlattenU n n n).symm M))
        (outerProduct w.val u).transpose
      simp only [Matrix.transpose_transpose] at hc
      exact hc
    rw [he, he]
    dsimp [g]
    rw [tensorFourierCoeff_tensorSubmoduleProjection,
      ite_eq_left (transposeFlattenU_ruling_mem_anchor w.val u)]
  have heq : conditionalRowAverage w.val
      (fun M : MatrixSpace (n*n) n => f ((tensorFlattenU n n n).symm M.transpose)) z =
      conditionalRowAverage w.val
      (fun M : MatrixSpace (n*n) n => g ((tensorFlattenU n n n).symm M.transpose)) z := by
    have hi (h : MatrixSpace (n*n) n → ℝ) := Boolean.fourierInversion
      (B := UniqueGames.dotPairing (ι := Fin n)) UniqueGames.dotPairing_flip_nondegenerate
      (conditionalRowAverage w.val h) z
    rw [hi, hi]
    change (∑ u : Fin n → F2, vectorFourierCoeff (conditionalRowAverage w.val _) u *
      Grassmann.f2Sign (dotProduct u z)) =
      ∑ u : Fin n → F2, vectorFourierCoeff (conditionalRowAverage w.val _) u *
        Grassmann.f2Sign (dotProduct u z)
    simp only [vectorFourierCoeff_conditionalRowAverage w, hcoeff]
  rw [heq]
  obtain ⟨M, hM⟩ := rowReadoutLinear_surjective (q := n) w.property z
  let : Nonempty {M : MatrixSpace (n*n) n // rowReadout w.val M = z} := ⟨⟨M, hM⟩⟩
  unfold conditionalRowAverage
  calc
    _ ≤ Probability.avg (fun _ : {M : MatrixSpace (n*n) n // rowReadout w.val M = z} => Delta) :=
      Probability.avg_le_avg (fun M => hg _)
    _ = Delta := Probability.avg_const Delta

end Grassmann.BilinearForms
