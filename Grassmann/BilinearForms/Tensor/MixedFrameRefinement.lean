import Grassmann.BilinearForms.Cross.FourierExpansion
import Grassmann.BilinearForms.ConditionalRulingIdentification
import Grassmann.BilinearForms.RankOne.Reindex
import Grassmann.BilinearForms.Tensor.FlattenedCommonFrame

/-!
# Refining flattened tensor frames: the mixed case

A common frame for the `UV | W` flattening of a tensor sign subgroup is a generalized-cross frame on
`F₂^{(p·r)×q}`. This file proves the steps that refine it to a Segre frame when its row direction
is involved. If the flattened row direction `u ∈ F₂^{p·r}` is not a product `a ⊗ b`, a
pure-tensor-degree-one sign function measurable through `u` is constant
(`tensorSign_constant_of_flattened_rowMeasurable`). If the frame is a mixed cross with row
direction `a ⊗ b`, the column branch on the opposite half has no Fourier mass at nondecomposable
frequencies, so the corresponding Boolean set on `F₂^{p×r}` has matrix degree one
(`mixedColumnSelectedSet_degreeOne`). By rigidity of disjoint atoms inside an affine half cut out
by `a ⊗ b` (`pairwiseDisjoint_atoms_subset_tensorPairHalf`), its atoms are then all row atoms along
`a` or all column atoms along `b` (`exists_aligned_incidenceUnion_for_mixedColumnSelectedSet`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- A flattened `UV` vector is decomposable when it is the product of two
nonzero factor vectors. -/
def IsTensorPairVector {p r : ℕ} (u : Fin (p * r) → F2) : Prop :=
  ∃ a : NonzeroVector p, ∃ b : NonzeroVector r, u = tensorPairVector a.1 b.1

/-- The flattened product of two nonzero vectors is nonzero. -/
theorem tensorPairVector_ne_zero {p r : ℕ} (a : NonzeroVector p)
    (b : NonzeroVector r) : tensorPairVector a.1 b.1 ≠ 0 := by
  obtain ⟨i, hai⟩ := exists_apply_eq_one_of_ne_zero a.2
  obtain ⟨j, hbj⟩ := exists_apply_eq_one_of_ne_zero b.2
  intro hzero
  have hcoordinate := congrFun hzero (finProdFinEquiv (i, j))
  simp [tensorPairVector, hai, hbj] at hcoordinate

/-- Fourier coefficients of a function pulled back through a nonzero row
readout are exactly its vector Fourier coefficients. -/
theorem matrixFourierCoeff_comp_rowReadout {p q : ℕ} (u : NonzeroVector p)
    (f : (Fin q → F2) → ℝ) (w : Fin q → F2) :
    matrixFourierCoeff (fun T : MatrixSpace p q => f (rowReadout u.1 T))
      (outerProduct u.1 w) = vectorFourierCoeff f w := by
  unfold matrixFourierCoeff vectorFourierCoeff Boolean.fourierCoeff
  rw [show (fun T : MatrixSpace p q =>
      f (rowReadout u.1 T) * matrixCharacter (outerProduct u.1 w) T) =
      fun T => f (rowReadout u.1 T) *
        Grassmann.f2Sign (dotProduct w (rowReadout u.1 T)) by
    funext T
    rw [matrixCharacter_outerProduct]]
  exact avg_comp_nonzeroRowReadout u
    (fun z => f z * Grassmann.f2Sign (dotProduct w z))

/-- A function of one row readout has zero Fourier coefficient away from that
row ruling. -/
theorem matrixFourierCoeff_comp_rowReadout_eq_zero_of_not_ruling
    {p q : ℕ} (u : Fin p → F2) (f : (Fin q → F2) → ℝ)
    (A : MatrixSpace p q) (hA : ∀ w, A ≠ outerProduct u w) :
    matrixFourierCoeff (fun T => f (rowReadout u T)) A = 0 := by
  have hfunction : (fun T : MatrixSpace p q => f (rowReadout u T)) =
      fun T => ∑ w : Fin q → F2,
        vectorFourierCoeff f w * matrixCharacter (outerProduct u w) T := by
    funext T
    exact rowReadout_fourierExpansion u f T
  rw [hfunction, matrixFourierCoeff_sum]
  apply Finset.sum_eq_zero
  intro w _
  rw [matrixFourierCoeff_const_mul, matrixFourierCoeff_character]
  rw [ite_eq_right (Ne.symm (hA w)), mul_zero]

/-- A function of one column readout has zero Fourier coefficient away from
that column ruling. -/
theorem matrixFourierCoeff_comp_columnReadout_eq_zero_of_not_ruling
    {p q : ℕ} (v : Fin q → F2) (f : (Fin p → F2) → ℝ)
    (A : MatrixSpace p q) (hA : ∀ x, A ≠ outerProduct x v) :
    matrixFourierCoeff (fun T => f (columnReadout T v)) A = 0 := by
  have hfunction : (fun T : MatrixSpace p q => f (columnReadout T v)) =
      fun T => ∑ x : Fin p → F2,
        vectorFourierCoeff f x * matrixCharacter (outerProduct x v) T := by
    funext T
    exact columnReadout_fourierExpansion v f T
  rw [hfunction, matrixFourierCoeff_sum]
  apply Finset.sum_eq_zero
  intro x _
  rw [matrixFourierCoeff_const_mul, matrixFourierCoeff_character]
  rw [ite_eq_right (Ne.symm (hA x)), mul_zero]

/-- Multiplication by a fixed nonzero right factor embeds vector frequencies
as one column ruling. -/
theorem outerProduct_right_injective_of_ne_zero {p q : ℕ}
    (v : Fin q → F2) (hv : v ≠ 0) :
    Function.Injective (fun x : Fin p → F2 => outerProduct x v) := by
  intro x x' houter
  obtain ⟨j, hvj⟩ := exists_apply_eq_one_of_ne_zero hv
  funext i
  have hij := congrFun (congrFun houter i) j
  simpa [outerProduct, hvj] using hij

/-- Fourier coefficients of a function pulled back through a nonzero column
readout are its vector Fourier coefficients. -/
theorem matrixFourierCoeff_comp_columnReadout {p q : ℕ} (v : NonzeroVector q)
    (f : (Fin p → F2) → ℝ) (x : Fin p → F2) :
    matrixFourierCoeff (fun T : MatrixSpace p q => f (columnReadout T v.1))
      (outerProduct x v.1) = vectorFourierCoeff f x := by
  have hfunction : (fun T : MatrixSpace p q => f (columnReadout T v.1)) =
      fun T => ∑ y : Fin p → F2,
        vectorFourierCoeff f y * matrixCharacter (outerProduct y v.1) T := by
    funext T
    exact columnReadout_fourierExpansion v.1 f T
  rw [hfunction, matrixFourierCoeff_sum, Finset.sum_eq_single x]
  · rw [matrixFourierCoeff_const_mul, matrixFourierCoeff_character, ite_eq_left rfl, mul_one]
  · intro y _ hyx
    rw [matrixFourierCoeff_const_mul, matrixFourierCoeff_character]
    have houter : outerProduct y v.1 ≠ outerProduct x v.1 := by
      intro h
      exact hyx (outerProduct_right_injective_of_ne_zero v.1 v.2 h)
    rw [ite_eq_right houter, mul_zero]
  · simp

/-- A nonzero frequency on a nondecomposable flattened row ruling is not a
pure tensor frequency. -/
theorem not_isPureTensorFrequency_unflatten_outerProduct
    {p r q : ℕ} (u : NonzeroVector (p * r)) (w : NonzeroVector q)
    (hnot : ¬IsTensorPairVector u.1) :
    ¬IsPureTensorFrequency
      ((tensorFlattenUV p r q).symm (outerProduct u.1 w.1)) := by
  intro hpure
  rcases hpure with hzero | ⟨a, b, c, hpure⟩
  · have houterZero : outerProduct u.1 w.1 = 0 := by
      calc
        outerProduct u.1 w.1 = tensorFlattenUV p r q
            ((tensorFlattenUV p r q).symm (outerProduct u.1 w.1)) :=
          (Equiv.apply_symm_apply _ _).symm
        _ = tensorFlattenUV p r q 0 := congrArg (tensorFlattenUV p r q) hzero
        _ = 0 := by
          ext n k
          rfl
    have hnonzero : outerProduct u.1 w.1 ≠ 0 := by
      intro h
      obtain ⟨i, hui⟩ := exists_apply_eq_one_of_ne_zero u.2
      obtain ⟨j, hwj⟩ := exists_apply_eq_one_of_ne_zero w.2
      have hcoordinate := congrFun (congrFun h i) j
      simp [outerProduct, hui, hwj] at hcoordinate
    exact hnonzero houterZero
  · have houter :
        outerProduct u.1 w.1 = outerProduct (tensorPairVector a.1 b.1) c.1 := by
      calc
        outerProduct u.1 w.1 = tensorFlattenUV p r q
            ((tensorFlattenUV p r q).symm (outerProduct u.1 w.1)) :=
          (Equiv.apply_symm_apply _ _).symm
        _ = tensorFlattenUV p r q (pureTensor a.1 b.1 c.1) :=
          congrArg (tensorFlattenUV p r q) hpure
        _ = outerProduct (tensorPairVector a.1 b.1) c.1 :=
          tensorFlattenUV_pureTensor a.1 b.1 c.1
    have huPair : u.1 = tensorPairVector a.1 b.1 :=
      (outerProduct_eq_outerProduct_iff u.2 (tensorPairVector_ne_zero a b)
        w.2 c.2).1 houter |>.1
    exact hnot ⟨a, b, huPair⟩

/-- A pure-tensor-degree-one sign measurable through a nondecomposable flattened
row direction is constant. -/
theorem tensorSign_constant_of_flattened_rowMeasurable
    {p r q : ℕ} {g : TensorSpace p r q → Sign}
    (hg : IsBooleanTensorDegreeOne g) (u : NonzeroVector (p * r))
    (hnot : ¬IsTensorPairVector u.1) (phi : (Fin q → F2) → Sign)
    (hphi : ∀ M : MatrixSpace (p * r) q,
      g ((tensorFlattenUV p r q).symm M) = phi (rowReadout u.1 M)) :
    ∃ s : Sign, ∀ T, g T = s := by
  let phiReal : (Fin q → F2) → ℝ := fun z => (phi z : ℝ)
  have hcoeffZero : ∀ w : Fin q → F2, w ≠ 0 → vectorFourierCoeff phiReal w = 0 := by
    intro w hw
    let w' : NonzeroVector q := ⟨w, hw⟩
    have hpureNot := not_isPureTensorFrequency_unflatten_outerProduct u w' hnot
    have htensorZero := hg
      ((tensorFlattenUV p r q).symm (outerProduct u.1 w)) hpureNot
    rw [tensorFourierCoeff_comp_tensorFlattenUV_symm] at htensorZero
    have hfunction :
        (fun M : MatrixSpace (p * r) q =>
          (g ((tensorFlattenUV p r q).symm M) : ℝ)) =
        fun M => phiReal (rowReadout u.1 M) := by
      funext M
      exact congrArg Subtype.val (hphi M)
    rw [hfunction, matrixFourierCoeff_comp_rowReadout] at htensorZero
    exact htensorZero
  have hphiConstant : ∀ z, phiReal z = vectorFourierCoeff phiReal 0 := by
    intro z
    have hinversion := Boolean.fourierInversion
      (B := UniqueGames.dotPairing (ι := Fin q))
      UniqueGames.dotPairing_flip_nondegenerate phiReal z
    change phiReal z = ∑ w : Fin q → F2,
      vectorFourierCoeff phiReal w *
        Boolean.chi (UniqueGames.dotPairing (ι := Fin q)) w z at hinversion
    have hsum : (∑ w : Fin q → F2,
        vectorFourierCoeff phiReal w *
          Boolean.chi (UniqueGames.dotPairing (ι := Fin q)) w z) =
        vectorFourierCoeff phiReal 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro w _ hw
        rw [hcoeffZero w hw]
        simp
      · simp
    exact hinversion.trans hsum
  refine ⟨phi 0, ?_⟩
  intro T
  let M := tensorFlattenUV p r q T
  have hvalue := hphi M
  rw [Equiv.symm_apply_apply] at hvalue
  apply Subtype.ext
  calc
    (g T : ℝ) = phiReal (rowReadout u.1 M) := congrArg Subtype.val hvalue
    _ = vectorFourierCoeff phiReal 0 := hphiConstant _
    _ = phiReal 0 := (hphiConstant 0).symm
    _ = (phi 0 : ℝ) := rfl

/-- If `g` has pure-tensor degree one and its flattening is the mixed cross with row direction
`a ⊗ b`, column direction `c` and branches `φ`, `ψ`, then the zero-extended column branch
`columnBranchGate (a ⊗ b) σ ψ` has zero Fourier coefficient at every nonzero `x ∈ F₂^{p·r}` that is
not a product of two nonzero vectors. -/
theorem vectorFourierCoeff_columnBranchGate_eq_zero_of_not_tensorPair
    {p r q : ℕ} {g : TensorSpace p r q → Sign}
    (hg : IsBooleanTensorDegreeOne g) (a : NonzeroVector p)
    (b : NonzeroVector r) (c : NonzeroVector q) (sigma : F2)
    (phi : (Fin q → F2) → Sign) (psi : (Fin (p * r) → F2) → Sign)
    (hcross : ∀ M : MatrixSpace (p * r) q,
      g ((tensorFlattenUV p r q).symm M) =
        Cross.mixedCross (tensorPairVector a.1 b.1) c.1
          (tensorPairVector_ne_zero a b) c.2 sigma phi psi M)
    (x : NonzeroVector (p * r)) (hnot : ¬IsTensorPairVector x.1) :
    vectorFourierCoeff
      (columnBranchGate (tensorPairVector a.1 b.1) sigma
        (fun z => ((psi z : Sign) : ℝ))) x.1 = 0 := by
  let A : MatrixSpace (p * r) q := outerProduct x.1 c.1
  have hpureNot : ¬IsPureTensorFrequency ((tensorFlattenUV p r q).symm A) :=
    not_isPureTensorFrequency_unflatten_outerProduct x c hnot
  have hgzero := hg ((tensorFlattenUV p r q).symm A) hpureNot
  rw [tensorFourierCoeff_comp_tensorFlattenUV_symm] at hgzero
  have hsplit : (fun M : MatrixSpace (p * r) q =>
      (g ((tensorFlattenUV p r q).symm M) : ℝ)) =
      fun M =>
        rowBranchGate c.1 sigma (fun z => ((phi z : Sign) : ℝ))
            (rowReadout (tensorPairVector a.1 b.1) M) +
          columnBranchGate (tensorPairVector a.1 b.1) sigma
            (fun z => ((psi z : Sign) : ℝ)) (columnReadout M c.1) := by
    funext M
    rw [congrArg Subtype.val (hcross M)]
    exact mixedCross_eq_rowBranchGate_add_columnBranchGate
      (tensorPairVector a.1 b.1) c.1 (tensorPairVector_ne_zero a b) c.2
        sigma phi psi M
  rw [hsplit, matrixFourierCoeff_add] at hgzero
  have hrowZero : matrixFourierCoeff
      (fun M : MatrixSpace (p * r) q =>
        rowBranchGate c.1 sigma (fun z => ((phi z : Sign) : ℝ))
          (rowReadout (tensorPairVector a.1 b.1) M)) A = 0 := by
    apply matrixFourierCoeff_comp_rowReadout_eq_zero_of_not_ruling
    intro w houter
    by_cases hw : w = 0
    · subst w
      have hAne : outerProduct x.1 c.1 ≠ 0 := outerProduct_ne_zero x.2 c.2
      apply hAne
      simpa [A] using houter
    · have hxpair := (outerProduct_eq_outerProduct_iff x.2
          (tensorPairVector_ne_zero a b) c.2 hw).1 houter |>.1
      exact hnot ⟨a, b, hxpair⟩
  rw [hrowZero, zero_add] at hgzero
  rw [matrixFourierCoeff_comp_columnReadout] at hgzero
  exact hgzero

/-- The coordinate equivalence `F₂^{p×r} ≃ F₂^{p·r}` that lists the entries of a matrix. -/
def matrixVectorEquiv (p r : ℕ) : MatrixSpace p r ≃ (Fin (p * r) → F2) where
  toFun X n := X (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2
  invFun x i j := x (finProdFinEquiv (i, j))
  left_inv X := by
    ext i j
    simp
  right_inv x := by
    ext n
    exact congrArg x (Equiv.apply_symm_apply finProdFinEquiv n)

@[simp] theorem matrixVectorEquiv_outerProduct {p r : ℕ}
    (a : Fin p → F2) (b : Fin r → F2) :
    matrixVectorEquiv p r (outerProduct a b) = tensorPairVector a b := by
  ext n
  rfl

/-- Matrix flattening carries the Frobenius pairing to the standard vector
dot product. -/
theorem dotProduct_matrixVectorEquiv {p r : ℕ} (A X : MatrixSpace p r) :
    dotProduct (matrixVectorEquiv p r A) (matrixVectorEquiv p r X) =
      frobeniusPairing A X := by
  unfold dotProduct frobeniusPairing matrixVectorEquiv
  change (∑ n : Fin (p * r),
    A (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2 *
      X (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2) = _
  rw [(finProdFinEquiv.symm.sum_comp
    (fun ij : Fin p × Fin r => A ij.1 ij.2 * X ij.1 ij.2))]
  rw [Fintype.sum_prod_type]

/-- The flattened pure tensor functional is the shared scalar of the two
matrix readouts. -/
theorem dotProduct_tensorPairVector_matrixVectorEquiv {p r : ℕ}
    (a : Fin p → F2) (b : Fin r → F2) (X : MatrixSpace p r) :
    dotProduct (tensorPairVector a b) (matrixVectorEquiv p r X) =
      dotProduct b (rowReadout a X) := by
  rw [← matrixVectorEquiv_outerProduct, dotProduct_matrixVectorEquiv]
  exact frobeniusPairing_outerProduct_eq_dotProduct_rowReadout a b X

/-- Fourier coefficients are unchanged by the standard matrix/vector
coordinate equivalence. -/
theorem vectorFourierCoeff_comp_matrixVectorEquiv_symm {p r : ℕ}
    (f : MatrixSpace p r → ℝ) (A : MatrixSpace p r) :
    vectorFourierCoeff (fun x => f ((matrixVectorEquiv p r).symm x))
        (matrixVectorEquiv p r A) = matrixFourierCoeff f A := by
  unfold vectorFourierCoeff matrixFourierCoeff Boolean.fourierCoeff
  change Probability.avg (fun x => f ((matrixVectorEquiv p r).symm x) *
      Boolean.chi (UniqueGames.dotPairing (ι := Fin (p * r)))
        (matrixVectorEquiv p r A) x) =
    Probability.avg (fun X => f X * matrixCharacter A X)
  calc
    _ = Probability.avg (fun X =>
        f ((matrixVectorEquiv p r).symm (matrixVectorEquiv p r X)) *
          Boolean.chi (UniqueGames.dotPairing (ι := Fin (p * r)))
            (matrixVectorEquiv p r A) (matrixVectorEquiv p r X)) :=
      (Probability.avg_equiv (matrixVectorEquiv p r) _).symm
    _ = Probability.avg (fun X => f X * matrixCharacter A X) := by
      apply congrArg Probability.avg
      funext X
      rw [Equiv.symm_apply_apply]
      change f X * Grassmann.f2Sign
          (dotProduct (matrixVectorEquiv p r A) (matrixVectorEquiv p r X)) =
        f X * matrixCharacter A X
      rw [dotProduct_matrixVectorEquiv]
      rfl

/-- The Boolean set on `F₂^{p×r}` given by the column branch `ψ` of a mixed cross with row
direction `a ⊗ b`: `false` on the half `b ⬝ (aᵀX) = σ`, and the selected set of `ψ` off it. -/
def mixedColumnSelectedSet {p r : ℕ} (a : NonzeroVector p)
    (b : NonzeroVector r) (sigma : F2)
    (psi : (Fin (p * r) → F2) → Sign) (X : MatrixSpace p r) : Bool :=
  if dotProduct b.1 (rowReadout a.1 X) = sigma then false
  else boolSignEquiv.symm (psi (matrixVectorEquiv p r X))

/-- Mixed-branch cancellation: if `g` has pure-tensor degree one and its flattening is the mixed
cross with row direction `a ⊗ b` and column direction `c`, then `mixedColumnSelectedSet a b σ ψ` has
matrix degree one on `F₂^{p×r}`. -/
theorem mixedColumnSelectedSet_degreeOne
    {p r q : ℕ} {g : TensorSpace p r q → Sign}
    (hg : IsBooleanTensorDegreeOne g) (a : NonzeroVector p)
    (b : NonzeroVector r) (c : NonzeroVector q) (sigma : F2)
    (phi : (Fin q → F2) → Sign) (psi : (Fin (p * r) → F2) → Sign)
    (hcross : ∀ M : MatrixSpace (p * r) q,
      g ((tensorFlattenUV p r q).symm M) =
        Cross.mixedCross (tensorPairVector a.1 b.1) c.1
          (tensorPairVector_ne_zero a b) c.2 sigma phi psi M) :
    IsZeroOneMatrixDegreeOne (mixedColumnSelectedSet a b sigma psi) := by
  apply (isZeroOneMatrixDegreeOne_iff_signDegreeOne _).2
  intro A hA
  have hAne : A ≠ 0 := by
    intro hzero
    subst A
    norm_num at hA
  have hxne : matrixVectorEquiv p r A ≠ 0 := by
    intro hzero
    apply hAne
    apply (matrixVectorEquiv p r).injective
    rw [hzero]
    rfl
  let x : NonzeroVector (p * r) := ⟨matrixVectorEquiv p r A, hxne⟩
  have hxNotPair : ¬IsTensorPairVector x.1 := by
    rintro ⟨a', b', hxpair⟩
    have houter : A = outerProduct a'.1 b'.1 := by
      apply (matrixVectorEquiv p r).injective
      rw [matrixVectorEquiv_outerProduct]
      exact hxpair
    have hrank := rank_outerProduct_le_one a'.1 b'.1
    rw [houter] at hA
    omega
  have hgateVector :=
    vectorFourierCoeff_columnBranchGate_eq_zero_of_not_tensorPair
      hg a b c sigma phi psi hcross x hxNotPair
  have hgateTransport := vectorFourierCoeff_comp_matrixVectorEquiv_symm
    (fun X : MatrixSpace p r =>
      columnBranchGate (tensorPairVector a.1 b.1) sigma
        (fun z => ((psi z : Sign) : ℝ)) (matrixVectorEquiv p r X)) A
  simp only [Equiv.apply_symm_apply] at hgateTransport
  change vectorFourierCoeff
      (columnBranchGate (tensorPairVector a.1 b.1) sigma
        (fun z => ((psi z : Sign) : ℝ))) x.1 = _ at hgateTransport
  have hcolumnZero : matrixFourierCoeff
      (fun X : MatrixSpace p r =>
        columnBranchGate (tensorPairVector a.1 b.1) sigma
          (fun z => ((psi z : Sign) : ℝ)) (matrixVectorEquiv p r X)) A = 0 :=
    hgateTransport.symm.trans hgateVector
  have hrowZero : matrixFourierCoeff
      (fun X : MatrixSpace p r =>
        rowBranchGate b.1 sigma (fun _ => 1) (rowReadout a.1 X)) A = 0 := by
    apply matrixFourierCoeff_comp_rowReadout_eq_zero_of_not_ruling
    intro w houter
    have hrank := rank_outerProduct_le_one a.1 w
    rw [houter] at hA
    omega
  have hsplit : (fun X : MatrixSpace p r =>
      (boolMatrixSign (mixedColumnSelectedSet a b sigma psi) X : ℝ)) =
      fun X => rowBranchGate b.1 sigma (fun _ => 1) (rowReadout a.1 X) +
        columnBranchGate (tensorPairVector a.1 b.1) sigma
          (fun z => ((psi z : Sign) : ℝ)) (matrixVectorEquiv p r X) := by
    funext X
    have hpair := dotProduct_tensorPairVector_matrixVectorEquiv a.1 b.1 X
    by_cases hhalf : dotProduct b.1 (rowReadout a.1 X) = sigma
    · simp [mixedColumnSelectedSet, boolMatrixSign, boolSignEquiv,
        rowBranchGate, columnBranchGate, hhalf, hpair]
    · simp [mixedColumnSelectedSet, boolMatrixSign, rowBranchGate,
        columnBranchGate, hhalf, hpair]
  rw [hsplit, matrixFourierCoeff_add, hrowZero, hcolumnZero, add_zero]

/-- The affine half of `U ⊗ V` cut out by the pure functional `a ⊗ b`. -/
def tensorPairHalf {p r : ℕ} (a : NonzeroVector p) (b : NonzeroVector r)
    (tau : F2) : Set (MatrixSpace p r) :=
  {X | dotProduct b.1 (rowReadout a.1 X) = tau}

/-- A matrix row atom lies in a pure-tensor affine half exactly when its
direction is the first tensor factor and its label has the prescribed shared
scalar. -/
theorem rowAtom_subset_tensorPairHalf_iff {p r : ℕ}
    (a u : NonzeroVector p) (b : NonzeroVector r) (tau : F2)
    (w : Fin r → F2) :
    MatrixIncidenceAtom.carrier (.row u w) ⊆ tensorPairHalf a b tau ↔
      u = a ∧ dotProduct b.1 w = tau := by
  constructor
  · intro hsubset
    have hua : u = a := by
      by_contra hne
      let z : DotFiber b.1 (tau + 1) := Classical.choice (nonempty_dotFiber b (tau + 1))
      obtain ⟨X, hX⟩ := jointRowReadout_surjective u.2 a.2 (by
        intro hvalue
        exact hne (Subtype.ext hvalue)) (w, z.1)
      have hrow : X ∈ MatrixIncidenceAtom.carrier (.row u w) := congrArg Prod.fst hX
      have hhalf := hsubset hrow
      change dotProduct b.1 (rowReadout a.1 X) = tau at hhalf
      have hXa : rowReadout a.1 X = z.1 := congrArg Prod.snd hX
      rw [hXa, z.2] at hhalf
      exact ((f2_eq_add_one_iff_ne tau tau).1 hhalf.symm) rfl
    subst u
    refine ⟨rfl, ?_⟩
    obtain ⟨X, hX⟩ := rowReadoutLinear_surjective (q := r) a.2 w
    have hhalf := hsubset hX
    change dotProduct b.1 (rowReadout a.1 X) = tau at hhalf
    change rowReadout a.1 X = w at hX
    rw [hX] at hhalf
    exact hhalf
  · rintro ⟨hu, hw⟩ X hX
    subst u
    change dotProduct b.1 (rowReadout a.1 X) = tau
    rw [hX, hw]

/-- A matrix column atom lies in a pure-tensor affine half exactly when its
direction is the second tensor factor and its label has the prescribed shared
scalar. -/
theorem columnAtom_subset_tensorPairHalf_iff {p r : ℕ}
    (a : NonzeroVector p) (b v : NonzeroVector r) (tau : F2)
    (c : Fin p → F2) :
    MatrixIncidenceAtom.carrier (.column v c) ⊆ tensorPairHalf a b tau ↔
      v = b ∧ dotProduct a.1 c = tau := by
  constructor
  · intro hsubset
    have hvb : v = b := by
      by_contra hne
      let x : DotFiber a.1 (tau + 1) := Classical.choice (nonempty_dotFiber a (tau + 1))
      obtain ⟨X, hX⟩ := jointColumnReadout_surjective v b hne (c, x.1)
      have hcolumn : X ∈ MatrixIncidenceAtom.carrier (.column v c) :=
        congrArg Prod.fst hX
      have hhalf := hsubset hcolumn
      change dotProduct b.1 (rowReadout a.1 X) = tau at hhalf
      rw [dotProduct_rowReadout_eq_dotProduct_columnReadout] at hhalf
      have hXb : columnReadout X b.1 = x.1 := congrArg Prod.snd hX
      rw [hXb, x.2] at hhalf
      exact ((f2_eq_add_one_iff_ne tau tau).1 hhalf.symm) rfl
    subst v
    refine ⟨rfl, ?_⟩
    obtain ⟨X, hX⟩ := columnReadout_surjective b c
    have hhalf := hsubset hX
    change dotProduct b.1 (rowReadout a.1 X) = tau at hhalf
    rw [dotProduct_rowReadout_eq_dotProduct_columnReadout] at hhalf
    change columnReadout X b.1 = c at hX
    rw [hX] at hhalf
    exact hhalf
  · rintro ⟨hv, hc⟩ X hX
    subst v
    change dotProduct b.1 (rowReadout a.1 X) = tau
    rw [dotProduct_rowReadout_eq_dotProduct_columnReadout, hX, hc]

/-- Affine-half rigidity: a pairwise-disjoint family of matrix incidence atoms contained in one half
cut out by `a ⊗ b` consists entirely of row atoms aligned with `a`, or
entirely of column atoms aligned with `b`. -/
theorem pairwiseDisjoint_atoms_subset_tensorPairHalf {p r : ℕ}
    (a : NonzeroVector p) (b : NonzeroVector r) (tau : F2)
    (atoms : Set (MatrixIncidenceAtom p r))
    (hsubset : ∀ atom ∈ atoms, atom.carrier ⊆ tensorPairHalf a b tau)
    (hdisjoint : atoms.Pairwise fun atom atom' => Disjoint atom.carrier atom'.carrier) :
    (∀ atom ∈ atoms, ∃ w : Fin r → F2,
        atom = .row a w ∧ dotProduct b.1 w = tau) ∨
      (∀ atom ∈ atoms, ∃ c : Fin p → F2,
        atom = .column b c ∧ dotProduct a.1 c = tau) := by
  by_cases hrow : ∃ u w, MatrixIncidenceAtom.row u w ∈ atoms
  · obtain ⟨u, w, huw⟩ := hrow
    rcases (rowAtom_subset_tensorPairHalf_iff a u b tau w).1
      (hsubset (.row u w) huw) with ⟨hua, hw⟩
    subst u
    left
    intro atom hatom
    cases atom with
    | row u' w' =>
        rcases (rowAtom_subset_tensorPairHalf_iff a u' b tau w').1
          (hsubset (.row u' w') hatom) with ⟨hu', hw'⟩
        subst u'
        exact ⟨w', rfl, hw'⟩
    | column v c =>
        rcases (columnAtom_subset_tensorPairHalf_iff a b v tau c).1
          (hsubset (.column v c) hatom) with ⟨hv, hc⟩
        subst v
        have hneq : MatrixIncidenceAtom.row a w ≠ .column b c := by simp
        have hbits := (MatrixIncidenceAtom.row_column_disjoint_iff a b w c).1
          (hdisjoint huw hatom hneq)
        exact (hbits (hw.trans hc.symm)).elim
  · right
    intro atom hatom
    cases atom with
    | row u w => exact (hrow ⟨u, w, hatom⟩).elim
    | column v c =>
        rcases (columnAtom_subset_tensorPairHalf_iff a b v tau c).1
          (hsubset (.column v c) hatom) with ⟨hv, hc⟩
        subst v
        exact ⟨c, rfl, hc⟩

/-- A selected incidence atom is contained in the Boolean set represented by
its compatible incidence union. -/
theorem CompatibleIncidenceUnion.eval_eq_selected_of_selectsAtom
    {p r : ℕ} (data : CompatibleIncidenceUnion p r)
    {atom : MatrixIncidenceAtom p r} (hatom : data.SelectsAtom atom)
    {X : MatrixSpace p r} (hX : X ∈ atom.carrier) :
    data.eval X = incidenceSelectedSign := by
  rw [data.eval_eq_incidenceUnionSign_readouts]
  cases atom with
  | row u w =>
      rcases hatom with ⟨hu, hw⟩
      subst u
      rw [hX, hw]
      simp [incidenceUnionSign]
  | column v c =>
      rcases hatom with ⟨hv, hc⟩
      subst v
      rw [hX, hc]
      simp [incidenceUnionSign]

/-- The decomposable mixed case: under the hypotheses of `mixedColumnSelectedSet_degreeOne`, with
`p, r ≥ 1`, the set `mixedColumnSelectedSet a b σ ψ` is a compatible incidence union whose selected
atoms are either all row atoms `.row a w` with `b ⬝ w = σ + 1`, or all column atoms `.column b x`
with `a ⬝ x = σ + 1`. -/
theorem exists_aligned_incidenceUnion_for_mixedColumnSelectedSet
    (p : ℕ) (hp : 1 ≤ p) (r : ℕ) (hr : 1 ≤ r) {q : ℕ}
    {g : TensorSpace p r q → Sign} (hg : IsBooleanTensorDegreeOne g)
    (a : NonzeroVector p) (b : NonzeroVector r) (c : NonzeroVector q)
    (sigma : F2) (phi : (Fin q → F2) → Sign)
    (psi : (Fin (p * r) → F2) → Sign)
    (hcross : ∀ M : MatrixSpace (p * r) q,
      g ((tensorFlattenUV p r q).symm M) =
        Cross.mixedCross (tensorPairVector a.1 b.1) c.1
          (tensorPairVector_ne_zero a b) c.2 sigma phi psi M) :
    ∃ data : CompatibleIncidenceUnion p r,
      (∀ X, mixedColumnSelectedSet a b sigma psi X =
        boolSignEquiv.symm (data.eval X)) ∧
      ((∀ atom, data.SelectsAtom atom → ∃ w : Fin r → F2,
          atom = .row a w ∧ dotProduct b.1 w = sigma + 1) ∨
        (∀ atom, data.SelectsAtom atom → ∃ x : Fin p → F2,
          atom = .column b x ∧ dotProduct a.1 x = sigma + 1)) := by
  have hdegree := mixedColumnSelectedSet_degreeOne hg a b c sigma phi psi hcross
  obtain ⟨data, hdata⟩ :=
    (binaryBilinearFormsDegreeOne_iff_compatibleIncidenceUnion
      p hp r hr (mixedColumnSelectedSet a b sigma psi)).1 hdegree
  let atoms : Set (MatrixIncidenceAtom p r) := {atom | data.SelectsAtom atom}
  have hsubset : ∀ atom ∈ atoms,
      atom.carrier ⊆ tensorPairHalf a b (sigma + 1) := by
    intro atom hatom X hX
    have heval := data.eval_eq_selected_of_selectsAtom hatom hX
    have hselected : mixedColumnSelectedSet a b sigma psi X = true := by
      rw [hdata X, heval]
      norm_num [boolSignEquiv, incidenceSelectedSign]
    have hne : dotProduct b.1 (rowReadout a.1 X) ≠ sigma := by
      intro heq
      simp [mixedColumnSelectedSet, heq] at hselected
    exact (f2_eq_add_one_iff_ne _ _).2 hne
  have hdisjoint : atoms.Pairwise fun atom atom' =>
      Disjoint atom.carrier atom'.carrier := by
    intro atom hatom atom' hatom' hne
    exact data.disjoint_carrier_of_selectsAtom hatom hatom' hne
  refine ⟨data, hdata, ?_⟩
  rcases pairwiseDisjoint_atoms_subset_tensorPairHalf a b (sigma + 1)
      atoms hsubset hdisjoint with hrow | hcolumn
  · left
    intro atom hatom
    exact hrow atom hatom
  · right
    intro atom hatom
    exact hcolumn atom hatom

/-- In the row-aligned outcome, membership in the opposite-half selected set
is exactly selection of the row atom determined by the `a`-readout. -/
theorem mixedColumnSelectedSet_true_iff_selectsRowAtom
    {p r : ℕ} (a : NonzeroVector p) (b : NonzeroVector r) (sigma : F2)
    (psi : (Fin (p * r) → F2) → Sign) (data : CompatibleIncidenceUnion p r)
    (hdata : ∀ X, mixedColumnSelectedSet a b sigma psi X =
      boolSignEquiv.symm (data.eval X))
    (hrow : ∀ atom, data.SelectsAtom atom → ∃ w : Fin r → F2,
      atom = .row a w ∧ dotProduct b.1 w = sigma + 1)
    (X : MatrixSpace p r) :
    mixedColumnSelectedSet a b sigma psi X = true ↔
      data.SelectsAtom (.row a (rowReadout a.1 X)) := by
  constructor
  · intro hselected
    have heval : data.eval X = incidenceSelectedSign := by
      have hsign := congrArg boolSignEquiv (hdata X)
      rw [Equiv.apply_symm_apply, hselected] at hsign
      norm_num [boolSignEquiv, incidenceSelectedSign] at hsign ⊢
      exact hsign.symm
    have hmember : data.incidenceMember X := by
      by_contra hnot
      simp [CompatibleIncidenceUnion.eval, hnot, incidenceSelectedSign,
        incidenceUnselectedSign] at heval
      have hvalue := congrArg (fun s : Sign => (s : ℝ)) heval
      norm_num [incidenceUnselectedSign, incidenceSelectedSign] at hvalue
    rcases hmember with hhyperplane | hpoint
    · have hlabel := (data.exists_selected_hyperplane_iff X).1 hhyperplane
      have hatom : data.SelectsAtom
          (.row data.leftNormal (rowReadout data.leftNormal.1 X)) := ⟨rfl, hlabel⟩
      obtain ⟨w, heq, _⟩ := hrow _ hatom
      have hdirection : data.leftNormal = a := MatrixIncidenceAtom.row.inj heq |>.1
      exact ⟨hdirection.symm, by
        rw [← hdirection]
        exact hlabel⟩
    · have hlabel := (data.exists_selected_point_iff X).1 hpoint
      have hatom : data.SelectsAtom
          (.column data.rightDirection (columnReadout X data.rightDirection.1)) :=
        ⟨rfl, hlabel⟩
      obtain ⟨w, heq, _⟩ := hrow _ hatom
      exact (by cases heq)
  · intro hatom
    have heval := data.eval_eq_selected_of_selectsAtom hatom (X := X) rfl
    have hspec := hdata X
    rw [heval] at hspec
    norm_num [boolSignEquiv, incidenceSelectedSign] at hspec ⊢
    exact hspec

/-- In the column-aligned outcome, membership in the opposite-half selected
set is exactly selection of the column atom determined by the `b`-readout. -/
theorem mixedColumnSelectedSet_true_iff_selectsColumnAtom
    {p r : ℕ} (a : NonzeroVector p) (b : NonzeroVector r) (sigma : F2)
    (psi : (Fin (p * r) → F2) → Sign) (data : CompatibleIncidenceUnion p r)
    (hdata : ∀ X, mixedColumnSelectedSet a b sigma psi X =
      boolSignEquiv.symm (data.eval X))
    (hcolumn : ∀ atom, data.SelectsAtom atom → ∃ x : Fin p → F2,
      atom = .column b x ∧ dotProduct a.1 x = sigma + 1)
    (X : MatrixSpace p r) :
    mixedColumnSelectedSet a b sigma psi X = true ↔
      data.SelectsAtom (.column b (columnReadout X b.1)) := by
  constructor
  · intro hselected
    have heval : data.eval X = incidenceSelectedSign := by
      have hsign := congrArg boolSignEquiv (hdata X)
      rw [Equiv.apply_symm_apply, hselected] at hsign
      norm_num [boolSignEquiv, incidenceSelectedSign] at hsign ⊢
      exact hsign.symm
    have hmember : data.incidenceMember X := by
      by_contra hnot
      simp [CompatibleIncidenceUnion.eval, hnot, incidenceSelectedSign,
        incidenceUnselectedSign] at heval
      have hvalue := congrArg (fun s : Sign => (s : ℝ)) heval
      norm_num [incidenceUnselectedSign, incidenceSelectedSign] at hvalue
    rcases hmember with hhyperplane | hpoint
    · have hlabel := (data.exists_selected_hyperplane_iff X).1 hhyperplane
      have hatom : data.SelectsAtom
          (.row data.leftNormal (rowReadout data.leftNormal.1 X)) := ⟨rfl, hlabel⟩
      obtain ⟨x, heq, _⟩ := hcolumn _ hatom
      exact (by cases heq)
    · have hlabel := (data.exists_selected_point_iff X).1 hpoint
      have hatom : data.SelectsAtom
          (.column data.rightDirection (columnReadout X data.rightDirection.1)) :=
        ⟨rfl, hlabel⟩
      obtain ⟨x, heq, _⟩ := hcolumn _ hatom
      have hdirection : data.rightDirection = b := MatrixIncidenceAtom.column.inj heq |>.1
      exact ⟨hdirection.symm, by
        rw [← hdirection]
        exact hlabel⟩
  · intro hatom
    have heval := data.eval_eq_selected_of_selectsAtom hatom (X := X) rfl
    have hspec := hdata X
    rw [heval] at hspec
    norm_num [boolSignEquiv, incidenceSelectedSign] at hspec ⊢
    exact hspec

end
end Grassmann.BilinearForms
