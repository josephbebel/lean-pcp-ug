import Grassmann.BilinearForms.MatrixCommonFrameAtoms

/-!
# Contractions of binary three-tensors

This file defines binary `p × r × q` tensors in coordinates, their one-factor contractions
`T(a, ·, ·)`, `T(·, b, ·)`, `T(·, ·, c)` and two-factor readouts `T(a, b, ·)`, `T(a, ·, c)`,
`T(·, b, c)`. Its main results are surjectivity of a contraction along one nonzero vector and joint
surjectivity of two contractions along distinct nonzero vectors. These are the linear-algebra inputs
to the intersection laws for Segre contraction atoms in
`Grassmann.BilinearForms.Tensor.CommonFrameAtoms`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

open scoped BigOperators

/-- Binary `p × r × q` tensors, as functions `Fin p → Fin r → Fin q → F₂`. -/
abbrev TensorSpace (p r q : ℕ) := Fin p → Fin r → Fin q → F2

/-- The contraction `T(a, ·, ·)` in the first coordinate, an `r × q` matrix. -/
def tensorContractU {p r q : ℕ} (a : Fin p → F2) (T : TensorSpace p r q) :
    MatrixSpace r q :=
  fun j k => ∑ i, a i * T i j k

/-- The contraction `T(·, b, ·)` in the second coordinate, a `p × q` matrix. -/
def tensorContractV {p r q : ℕ} (b : Fin r → F2) (T : TensorSpace p r q) :
    MatrixSpace p q :=
  fun i k => ∑ j, b j * T i j k

/-- The contraction `T(·, ·, c)` in the third coordinate, a `p × r` matrix. -/
def tensorContractW {p r q : ℕ} (c : Fin q → F2) (T : TensorSpace p r q) :
    MatrixSpace p r :=
  fun i j => ∑ k, c k * T i j k

/-- The `UV` contraction `T(a,b,·)`. -/
def tensorUVReadout {p r q : ℕ} (a : Fin p → F2) (b : Fin r → F2)
    (T : TensorSpace p r q) : Fin q → F2 :=
  rowReadout b (tensorContractU a T)

/-- The `UW` contraction `T(a,·,c)`. -/
def tensorUWReadout {p r q : ℕ} (a : Fin p → F2) (c : Fin q → F2)
    (T : TensorSpace p r q) : Fin r → F2 :=
  columnReadout (tensorContractU a T) c

/-- The `VW` contraction `T(·,b,c)`. -/
def tensorVWReadout {p r q : ℕ} (b : Fin r → F2) (c : Fin q → F2)
    (T : TensorSpace p r q) : Fin p → F2 :=
  columnReadout (tensorContractV b T) c

/-- The tensor `(i, j, k) ↦ x i * S j k` with first-coordinate factor `x` and matrix cofactor
`S`. -/
def tensorOfU {p r q : ℕ} (x : Fin p → F2) (S : MatrixSpace r q) :
    TensorSpace p r q :=
  fun i j k => x i * S j k

/-- The tensor `(i, j, k) ↦ x j * S i k` with second-coordinate factor `x` and matrix cofactor
`S`. -/
def tensorOfV {p r q : ℕ} (x : Fin r → F2) (S : MatrixSpace p q) :
    TensorSpace p r q :=
  fun i j k => x j * S i k

/-- The tensor `(i, j, k) ↦ x k * S i j` with third-coordinate factor `x` and matrix cofactor
`S`. -/
def tensorOfW {p r q : ℕ} (x : Fin q → F2) (S : MatrixSpace p r) :
    TensorSpace p r q :=
  fun i j k => x k * S i j

@[simp] theorem tensorContractU_tensorOfU {p r q : ℕ}
    (a x : Fin p → F2) (S : MatrixSpace r q) :
    tensorContractU a (tensorOfU x S) = fun j k => dotProduct a x * S j k := by
  ext j k
  simp only [tensorContractU, tensorOfU, dotProduct]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

@[simp] theorem tensorContractV_tensorOfV {p r q : ℕ}
    (b x : Fin r → F2) (S : MatrixSpace p q) :
    tensorContractV b (tensorOfV x S) = fun i k => dotProduct b x * S i k := by
  ext i k
  simp only [tensorContractV, tensorOfV, dotProduct]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

@[simp] theorem tensorContractW_tensorOfW {p r q : ℕ}
    (c x : Fin q → F2) (S : MatrixSpace p r) :
    tensorContractW c (tensorOfW x S) = fun i j => dotProduct c x * S i j := by
  ext i j
  simp only [tensorContractW, tensorOfW, dotProduct]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

@[simp] theorem tensorContractU_add {p r q : ℕ} (a : Fin p → F2)
    (T S : TensorSpace p r q) :
    tensorContractU a (T + S) = tensorContractU a T + tensorContractU a S := by
  ext j k
  simp [tensorContractU, mul_add, Finset.sum_add_distrib]

@[simp] theorem tensorContractV_add {p r q : ℕ} (b : Fin r → F2)
    (T S : TensorSpace p r q) :
    tensorContractV b (T + S) = tensorContractV b T + tensorContractV b S := by
  ext i k
  simp [tensorContractV, mul_add, Finset.sum_add_distrib]

@[simp] theorem tensorContractW_add {p r q : ℕ} (c : Fin q → F2)
    (T S : TensorSpace p r q) :
    tensorContractW c (T + S) = tensorContractW c T + tensorContractW c S := by
  ext i j
  simp [tensorContractW, mul_add, Finset.sum_add_distrib]

/-- Contracting along a nonzero first-coordinate direction realizes every matrix. -/
theorem tensorContractU_surjective {p r q : ℕ} (a : NonzeroVector p) :
    Function.Surjective (tensorContractU a.1 : TensorSpace p r q → MatrixSpace r q) := by
  obtain ⟨i, hai⟩ := exists_apply_eq_one_of_ne_zero a.2
  let x : Fin p → F2 := Pi.single i 1
  have hax : dotProduct a.1 x = 1 := by
    simp [x, dotProduct, Pi.single_apply, hai]
  intro S
  refine ⟨tensorOfU x S, ?_⟩
  rw [tensorContractU_tensorOfU, hax]
  ext j k
  simp

/-- Contracting along a nonzero second-coordinate direction realizes every matrix. -/
theorem tensorContractV_surjective {p r q : ℕ} (b : NonzeroVector r) :
    Function.Surjective (tensorContractV b.1 : TensorSpace p r q → MatrixSpace p q) := by
  obtain ⟨j, hbj⟩ := exists_apply_eq_one_of_ne_zero b.2
  let x : Fin r → F2 := Pi.single j 1
  have hbx : dotProduct b.1 x = 1 := by
    simp [x, dotProduct, Pi.single_apply, hbj]
  intro S
  refine ⟨tensorOfV x S, ?_⟩
  rw [tensorContractV_tensorOfV, hbx]
  ext i k
  simp

/-- Contracting along a nonzero third-coordinate direction realizes every matrix. -/
theorem tensorContractW_surjective {p r q : ℕ} (c : NonzeroVector q) :
    Function.Surjective (tensorContractW c.1 : TensorSpace p r q → MatrixSpace p r) := by
  obtain ⟨k, hck⟩ := exists_apply_eq_one_of_ne_zero c.2
  let x : Fin q → F2 := Pi.single k 1
  have hcx : dotProduct c.1 x = 1 := by
    simp [x, dotProduct, Pi.single_apply, hck]
  intro S
  refine ⟨tensorOfW x S, ?_⟩
  rw [tensorContractW_tensorOfW, hcx]
  ext i j
  simp

/-- Two contractions in distinct first-coordinate directions are jointly surjective. -/
theorem jointTensorContractU_surjective {p r q : ℕ} (a a' : NonzeroVector p)
    (haa' : a ≠ a') :
    Function.Surjective (fun T : TensorSpace p r q =>
      (tensorContractU a.1 T, tensorContractU a'.1 T)) := by
  have hvalue : a.1 ≠ a'.1 := by
    intro h
    exact haa' (Subtype.ext h)
  obtain ⟨x, x', hax, ha'x, hax', ha'x'⟩ :=
    exists_dualVectors_of_ne a.2 a'.2 hvalue
  rintro ⟨S, S'⟩
  refine ⟨tensorOfU x S + tensorOfU x' S', ?_⟩
  apply Prod.ext
  · change tensorContractU a.1 (tensorOfU x S + tensorOfU x' S') = S
    rw [tensorContractU_add, tensorContractU_tensorOfU, tensorContractU_tensorOfU,
      hax, hax']
    ext j k
    change 1 * S j k + 0 * S' j k = S j k
    simp
  · change tensorContractU a'.1 (tensorOfU x S + tensorOfU x' S') = S'
    rw [tensorContractU_add, tensorContractU_tensorOfU, tensorContractU_tensorOfU,
      ha'x, ha'x']
    ext j k
    change 0 * S j k + 1 * S' j k = S' j k
    simp

/-- Two contractions in distinct second-coordinate directions are jointly surjective. -/
theorem jointTensorContractV_surjective {p r q : ℕ} (b b' : NonzeroVector r)
    (hbb' : b ≠ b') :
    Function.Surjective (fun T : TensorSpace p r q =>
      (tensorContractV b.1 T, tensorContractV b'.1 T)) := by
  have hvalue : b.1 ≠ b'.1 := by
    intro h
    exact hbb' (Subtype.ext h)
  obtain ⟨x, x', hbx, hb'x, hbx', hb'x'⟩ :=
    exists_dualVectors_of_ne b.2 b'.2 hvalue
  rintro ⟨S, S'⟩
  refine ⟨tensorOfV x S + tensorOfV x' S', ?_⟩
  apply Prod.ext
  · change tensorContractV b.1 (tensorOfV x S + tensorOfV x' S') = S
    rw [tensorContractV_add, tensorContractV_tensorOfV, tensorContractV_tensorOfV,
      hbx, hbx']
    ext i k
    change 1 * S i k + 0 * S' i k = S i k
    simp
  · change tensorContractV b'.1 (tensorOfV x S + tensorOfV x' S') = S'
    rw [tensorContractV_add, tensorContractV_tensorOfV, tensorContractV_tensorOfV,
      hb'x, hb'x']
    ext i k
    change 0 * S i k + 1 * S' i k = S' i k
    simp

/-- Two contractions in distinct third-coordinate directions are jointly surjective. -/
theorem jointTensorContractW_surjective {p r q : ℕ} (c c' : NonzeroVector q)
    (hcc' : c ≠ c') :
    Function.Surjective (fun T : TensorSpace p r q =>
      (tensorContractW c.1 T, tensorContractW c'.1 T)) := by
  have hvalue : c.1 ≠ c'.1 := by
    intro h
    exact hcc' (Subtype.ext h)
  obtain ⟨x, x', hcx, hc'x, hcx', hc'x'⟩ :=
    exists_dualVectors_of_ne c.2 c'.2 hvalue
  rintro ⟨S, S'⟩
  refine ⟨tensorOfW x S + tensorOfW x' S', ?_⟩
  apply Prod.ext
  · change tensorContractW c.1 (tensorOfW x S + tensorOfW x' S') = S
    rw [tensorContractW_add, tensorContractW_tensorOfW, tensorContractW_tensorOfW,
      hcx, hcx']
    ext i j
    change 1 * S i j + 0 * S' i j = S i j
    simp
  · change tensorContractW c'.1 (tensorOfW x S + tensorOfW x' S') = S'
    rw [tensorContractW_add, tensorContractW_tensorOfW, tensorContractW_tensorOfW,
      hc'x, hc'x']
    ext i j
    change 0 * S i j + 1 * S' i j = S' i j
    simp

/-- The `UV` readout can equivalently be formed by contracting `V` first. -/
theorem tensorUVReadout_eq_rowReadout_contractV {p r q : ℕ}
    (a : Fin p → F2) (b : Fin r → F2) (T : TensorSpace p r q) :
    tensorUVReadout a b T = rowReadout a (tensorContractV b T) := by
  ext k
  simp only [tensorUVReadout, rowReadout_apply, tensorContractU, tensorContractV]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The `UW` readout can equivalently be formed by contracting `W` first. -/
theorem tensorUWReadout_eq_rowReadout_contractW {p r q : ℕ}
    (a : Fin p → F2) (c : Fin q → F2) (T : TensorSpace p r q) :
    tensorUWReadout a c T = rowReadout a (tensorContractW c T) := by
  ext j
  simp only [tensorUWReadout, columnReadout_apply, tensorContractU,
    rowReadout_apply, tensorContractW]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The `VW` readout can equivalently be formed by contracting `W` first. -/
theorem tensorVWReadout_eq_columnReadout_contractW {p r q : ℕ}
    (b : Fin r → F2) (c : Fin q → F2) (T : TensorSpace p r q) :
    tensorVWReadout b c T = columnReadout (tensorContractW c T) b := by
  ext i
  simp only [tensorVWReadout, columnReadout_apply, tensorContractV, tensorContractW]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The `UV` and `UW` readouts carry the same fully contracted scalar. -/
theorem dotProduct_tensorUVReadout_eq_dotProduct_tensorUWReadout {p r q : ℕ}
    (a : Fin p → F2) (b : Fin r → F2) (c : Fin q → F2)
    (T : TensorSpace p r q) :
    dotProduct c (tensorUVReadout a b T) = dotProduct b (tensorUWReadout a c T) := by
  exact dotProduct_rowReadout_eq_dotProduct_columnReadout b c (tensorContractU a T)

/-- The `UV` and `VW` readouts carry the same fully contracted scalar. -/
theorem dotProduct_tensorUVReadout_eq_dotProduct_tensorVWReadout {p r q : ℕ}
    (a : Fin p → F2) (b : Fin r → F2) (c : Fin q → F2)
    (T : TensorSpace p r q) :
    dotProduct c (tensorUVReadout a b T) = dotProduct a (tensorVWReadout b c T) := by
  rw [tensorUVReadout_eq_rowReadout_contractV]
  exact dotProduct_rowReadout_eq_dotProduct_columnReadout a c (tensorContractV b T)

/-- The `UW` and `VW` readouts carry the same fully contracted scalar. -/
theorem dotProduct_tensorUWReadout_eq_dotProduct_tensorVWReadout {p r q : ℕ}
    (a : Fin p → F2) (b : Fin r → F2) (c : Fin q → F2)
    (T : TensorSpace p r q) :
    dotProduct b (tensorUWReadout a c T) = dotProduct a (tensorVWReadout b c T) := by
  rw [tensorUWReadout_eq_rowReadout_contractW,
    tensorVWReadout_eq_columnReadout_contractW]
  exact dotProduct_rowReadout_eq_dotProduct_columnReadout a b (tensorContractW c T)

/-- Every nonzero column readout is surjective. -/
theorem columnReadout_surjective {p q : ℕ} (v : NonzeroVector q) :
    Function.Surjective (fun T : MatrixSpace p q => columnReadout T v.1) := by
  intro c
  obtain ⟨S, hS⟩ := rowReadoutLinear_surjective (q := p) v.2 c
  refine ⟨S.transpose, ?_⟩
  change columnReadout S.transpose v.1 = c
  rw [columnReadout_transpose]
  exact hS

/-- Two distinct nonzero column readouts are jointly surjective. -/
theorem jointColumnReadout_surjective {p q : ℕ} (v v' : NonzeroVector q)
    (hvv' : v ≠ v') :
    Function.Surjective (fun T : MatrixSpace p q =>
      (columnReadout T v.1, columnReadout T v'.1)) := by
  have hvalue : v.1 ≠ v'.1 := by
    intro h
    exact hvv' (Subtype.ext h)
  rintro ⟨c, c'⟩
  obtain ⟨S, hS⟩ := jointRowReadout_surjective v.2 v'.2 hvalue (c, c')
  refine ⟨S.transpose, ?_⟩
  simpa only [columnReadout_transpose] using hS

end
end Grassmann.BilinearForms
