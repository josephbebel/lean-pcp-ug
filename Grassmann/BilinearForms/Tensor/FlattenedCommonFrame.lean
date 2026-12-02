import Grassmann.BilinearForms.Tensor.EvaluationCells

/-!
# The flattened common frame for tensor sign subgroups

Flattening the first two coordinates identifies `F₂^{p×r×q}` with the matrix space
`F₂^{(p·r)×q}` (the `UV | W` flattening). Pure-tensor Fourier support becomes matrix degree one
under this flattening, so the matrix common-frame theorem `matrixCommonFrame` gives one common
generalized-cross frame for a whole subgroup of pure-tensor-degree-one sign functions
(`tensorFlattenedMatrixCommonFrame`). This is the first step of the exact tensor common-frame
theorem.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Precomposition with the inverse of the `UV | W` flattening, as a multiplicative homomorphism
from tensor sign functions to matrix sign functions. -/
def tensorFlattenSignHom (p r q : ℕ) :
    (TensorSpace p r q → Sign) →* (MatrixSpace (p * r) q → Sign) where
  toFun f M := f ((tensorFlattenUV p r q).symm M)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The image of a tensor sign subgroup under the `UV | W` flattening. -/
def tensorFlattenedSubgroup (p r q : ℕ)
    (H : Subgroup (TensorSpace p r q → Sign)) :
    Subgroup (MatrixSpace (p * r) q → Sign) :=
  H.map (tensorFlattenSignHom p r q)

/-- For `p, r, q ≥ 1`, every subgroup of pure-tensor-degree-one sign functions has one common
generalized-cross frame on `F₂^{(p·r)×q}` in which all its flattened members are measurable. -/
theorem tensorFlattenedMatrixCommonFrame
    (p : ℕ) (hp : 1 ≤ p) (r : ℕ) (hr : 1 ≤ r) (q : ℕ) (hq : 1 ≤ q)
    (H : Subgroup (TensorSpace p r q → Sign))
    (hdegree : ∀ h : H, IsBooleanTensorDegreeOne h.1) :
    ∃ frame : MatrixCrossFrame (p * r) q,
      ∀ h : H, frame.Measurable
        (fun M : MatrixSpace (p * r) q => h.1 ((tensorFlattenUV p r q).symm M)) := by
  let Hflat := tensorFlattenedSubgroup p r q H
  have hflatDegree : ∀ h : Hflat, IsBooleanMatrixDegreeOne h.1 := by
    intro h
    rcases (Subgroup.mem_map.mp h.2) with ⟨f, hf, hfh⟩
    have hdegreeF := (hdegree ⟨f, hf⟩).matrixDegreeOne_flattenUV
    rw [← hfh]
    exact hdegreeF
  have hpr : 1 ≤ p * r := Nat.mul_pos hp hr
  obtain ⟨frame, hframe⟩ := matrixCommonFrame (p * r) hpr q hq Hflat hflatDegree
  refine ⟨frame, ?_⟩
  intro h
  let hflat : Hflat := ⟨tensorFlattenSignHom p r q h.1,
    Subgroup.mem_map.mpr ⟨h.1, h.2, rfl⟩⟩
  exact hframe hflat

end
end Grassmann.BilinearForms
