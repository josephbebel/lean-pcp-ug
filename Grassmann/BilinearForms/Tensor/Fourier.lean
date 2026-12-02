import Grassmann.BilinearForms.MatrixCommonFrame
import Grassmann.BilinearForms.Tensor.Contractions

/-!
# Fourier support of binary three-tensors

This file defines the `UV | W` flattening `F₂^{p×r×q} ≃ F₂^{(p·r)×q}`, tensor Fourier coefficients
(the matrix Fourier coefficients of the flattened function), and pure-tensor degree one for sign
and Boolean functions on tensors. The main theorems show that pure-tensor Fourier support becomes
matrix degree one (support on matrices of rank at most one) under the flattening, since a pure
tensor `a ⊗ b ⊗ c` flattens to the rank-one matrix `(a ⊗ b) cᵀ`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Flatten the first two tensor coordinates into the row coordinate of a matrix. -/
def tensorFlattenUV (p r q : ℕ) : TensorSpace p r q ≃ MatrixSpace (p * r) q where
  toFun T n k :=
    T (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2 k
  invFun M i j k := M (finProdFinEquiv (i, j)) k
  left_inv T := by
    ext i j k
    simp
  right_inv M := by
    ext n k
    change M (finProdFinEquiv (finProdFinEquiv.symm n)) k = M n k
    rw [Equiv.apply_symm_apply]

@[simp] theorem tensorFlattenUV_apply (p r q : ℕ) (T : TensorSpace p r q)
    (n : Fin (p * r)) (k : Fin q) :
    tensorFlattenUV p r q T n k =
      T (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2 k := by
  rfl

/-- The vector `a ⊗ b ∈ F₂^{p·r}`, `(i, j) ↦ a i * b j` in flattened `UV` coordinates. -/
def tensorPairVector {p r : ℕ} (a : Fin p → F2) (b : Fin r → F2) :
    Fin (p * r) → F2 :=
  fun n => a (finProdFinEquiv.symm n).1 * b (finProdFinEquiv.symm n).2

/-- The pure tensor `a ⊗ b ⊗ c`, `(i, j, k) ↦ a i * b j * c k`. -/
def pureTensor {p r q : ℕ} (a : Fin p → F2) (b : Fin r → F2)
    (c : Fin q → F2) : TensorSpace p r q :=
  fun i j k => a i * b j * c k

@[simp] theorem tensorFlattenUV_pureTensor {p r q : ℕ}
    (a : Fin p → F2) (b : Fin r → F2) (c : Fin q → F2) :
    tensorFlattenUV p r q (pureTensor a b c) = outerProduct (tensorPairVector a b) c := by
  ext n k
  rw [tensorFlattenUV_apply]
  simp [pureTensor, tensorPairVector, outerProduct, mul_assoc]

/-- A tensor frequency is pure when it is zero or `a ⊗ b ⊗ c` with `a, b, c` nonzero. -/
def IsPureTensorFrequency {p r q : ℕ} (A : TensorSpace p r q) : Prop :=
  A = 0 ∨ ∃ a : NonzeroVector p, ∃ b : NonzeroVector r,
    ∃ c : NonzeroVector q, A = pureTensor a.1 b.1 c.1

/-- Tensor Fourier coefficients: the matrix Fourier coefficient of the flattened function at the
flattened frequency. -/
def tensorFourierCoeff {p r q : ℕ} (f : TensorSpace p r q → ℝ)
    (A : TensorSpace p r q) : ℝ :=
  matrixFourierCoeff (fun M => f ((tensorFlattenUV p r q).symm M))
    (tensorFlattenUV p r q A)

theorem tensorFourierCoeff_sum {ι : Type*} [Fintype ι] {p r q : ℕ}
    (f : ι → TensorSpace p r q → ℝ) (A : TensorSpace p r q) :
    tensorFourierCoeff (fun T => ∑ i, f i T) A =
      ∑ i, tensorFourierCoeff (f i) A := by
  unfold tensorFourierCoeff
  rw [matrixFourierCoeff_sum]

theorem tensorFourierCoeff_const_mul {p r q : ℕ} (c : ℝ)
    (f : TensorSpace p r q → ℝ) (A : TensorSpace p r q) :
    tensorFourierCoeff (fun T => c * f T) A = c * tensorFourierCoeff f A := by
  unfold tensorFourierCoeff
  rw [matrixFourierCoeff_const_mul]

/-- A sign function on tensors has pure-tensor degree one when its Fourier coefficients vanish at
every frequency that is not pure. -/
def IsBooleanTensorDegreeOne {p r q : ℕ} (g : TensorSpace p r q → Sign) : Prop :=
  ∀ A, ¬IsPureTensorFrequency A →
    tensorFourierCoeff (fun T => (g T : ℝ)) A = 0

/-- A Boolean function on tensors has pure-tensor degree one when the Fourier coefficients of its
`{0, 1}` indicator vanish at every frequency that is not pure. -/
def IsZeroOneTensorDegreeOne {p r q : ℕ} (f : TensorSpace p r q → Bool) : Prop :=
  ∀ A, ¬IsPureTensorFrequency A →
    tensorFourierCoeff (fun T => if f T then 1 else 0) A = 0

@[simp] theorem tensorFourierCoeff_comp_tensorFlattenUV_symm {p r q : ℕ}
    (f : TensorSpace p r q → ℝ) (A : MatrixSpace (p * r) q) :
    tensorFourierCoeff f ((tensorFlattenUV p r q).symm A) =
      matrixFourierCoeff (fun M => f ((tensorFlattenUV p r q).symm M)) A := by
  simp [tensorFourierCoeff]

/-- A sign function of pure-tensor degree one has matrix degree one after the `UV | W`
flattening. -/
theorem IsBooleanTensorDegreeOne.matrixDegreeOne_flattenUV {p r q : ℕ}
    {g : TensorSpace p r q → Sign} (hg : IsBooleanTensorDegreeOne g) :
    IsBooleanMatrixDegreeOne (fun M : MatrixSpace (p * r) q =>
      g ((tensorFlattenUV p r q).symm M)) := by
  intro A hA
  change matrixFourierCoeff
    (fun M => (g ((tensorFlattenUV p r q).symm M) : ℝ)) A = 0
  have hpureNot : ¬IsPureTensorFrequency ((tensorFlattenUV p r q).symm A) := by
    intro hpure
    rcases hpure with hzero | ⟨a, b, c, hpure⟩
    · have hAzero : A = 0 := by
        calc
          A = tensorFlattenUV p r q ((tensorFlattenUV p r q).symm A) :=
            (Equiv.apply_symm_apply _ A).symm
          _ = tensorFlattenUV p r q 0 := congrArg (tensorFlattenUV p r q) hzero
          _ = 0 := by
            ext n k
            rfl
      subst A
      norm_num at hA
    · have houter : A = outerProduct (tensorPairVector a.1 b.1) c.1 := by
        calc
          A = tensorFlattenUV p r q ((tensorFlattenUV p r q).symm A) :=
            (Equiv.apply_symm_apply _ A).symm
          _ = tensorFlattenUV p r q (pureTensor a.1 b.1 c.1) :=
            congrArg (tensorFlattenUV p r q) hpure
          _ = outerProduct (tensorPairVector a.1 b.1) c.1 :=
            tensorFlattenUV_pureTensor a.1 b.1 c.1
      have hrank := rank_outerProduct_le_one (tensorPairVector a.1 b.1) c.1
      rw [houter] at hA
      omega
  have hzero := hg ((tensorFlattenUV p r q).symm A) hpureNot
  rw [tensorFourierCoeff_comp_tensorFlattenUV_symm] at hzero
  exact hzero

/-- A Boolean function of pure-tensor degree one has matrix degree one after the `UV | W`
flattening. -/
theorem IsZeroOneTensorDegreeOne.matrixDegreeOne_flattenUV {p r q : ℕ}
    {f : TensorSpace p r q → Bool} (hf : IsZeroOneTensorDegreeOne f) :
    IsZeroOneMatrixDegreeOne (fun M : MatrixSpace (p * r) q =>
      f ((tensorFlattenUV p r q).symm M)) := by
  intro A hA
  change matrixFourierCoeff
    (fun M => if f ((tensorFlattenUV p r q).symm M) then 1 else 0) A = 0
  have hpureNot : ¬IsPureTensorFrequency ((tensorFlattenUV p r q).symm A) := by
    intro hpure
    rcases hpure with hzero | ⟨a, b, c, hpure⟩
    · have hAzero : A = 0 := by
        calc
          A = tensorFlattenUV p r q ((tensorFlattenUV p r q).symm A) :=
            (Equiv.apply_symm_apply _ A).symm
          _ = tensorFlattenUV p r q 0 := congrArg (tensorFlattenUV p r q) hzero
          _ = 0 := by
            ext n k
            rfl
      subst A
      norm_num at hA
    · have houter : A = outerProduct (tensorPairVector a.1 b.1) c.1 := by
        calc
          A = tensorFlattenUV p r q ((tensorFlattenUV p r q).symm A) :=
            (Equiv.apply_symm_apply _ A).symm
          _ = tensorFlattenUV p r q (pureTensor a.1 b.1 c.1) :=
            congrArg (tensorFlattenUV p r q) hpure
          _ = outerProduct (tensorPairVector a.1 b.1) c.1 :=
            tensorFlattenUV_pureTensor a.1 b.1 c.1
      have hrank := rank_outerProduct_le_one (tensorPairVector a.1 b.1) c.1
      rw [houter] at hA
      omega
  have hzero := hf ((tensorFlattenUV p r q).symm A) hpureNot
  rw [tensorFourierCoeff_comp_tensorFlattenUV_symm] at hzero
  exact hzero

end
end Grassmann.BilinearForms
