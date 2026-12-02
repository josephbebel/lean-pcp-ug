import Grassmann.BilinearForms.Stage24.UniqueActiveFirstAssembly

/-!
# Row width two: cross rounding in ordered row coordinates

The cross-rounding lemma (`stage24_crossRoundingEstimate`) only uses that its two coordinates are
independent and uniform. This file applies it on `F₂^{2×q}` with coordinates the row readouts
`uᵀT` and `wᵀT` of two distinct nonzero row directions `u = active` and `w = companion`, through
any equivalence of `F₂^{2×q}` with pairs of rows that reads off these two readouts, and shows that
the rounded function is a mixed generalized cross (`Cross.mixedCross`). It also defines the
orderings `(second row, first row)` and `(first + second row, first row)` of the rows.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The cross-rounding model `stage24CrossModel` on `F₂^{2×q}`, evaluated at the pair of row
readouts `(activeᵀT, companionᵀT)`, with reinforcement event `v ⬝ x = sigma` and character
`y ↦ (-1)^{v ⬝ y}`. -/
def stage24BasisTwoRowModel {q : ℕ} (active companion : NonzeroVector 2)
    (v : Fin q → F2) (sigma : F2) (F : (Fin q → F2) → ℝ)
    (beta gamma : ℝ) (T : MatrixSpace 2 q) : ℝ :=
  stage24CrossModel (fun x ↦ dotProduct v x = sigma) F
    (fun y ↦ f2SignSign (dotProduct v y)) beta gamma
      (rowReadout active.1 T, rowReadout companion.1 T)

/-- The rounded cross `stage24RoundedCross` on `F₂^{2×q}`, evaluated at the pair of row readouts
`(activeᵀT, companionᵀT)`, with reinforcement event `v ⬝ x = sigma` and character
`y ↦ (-1)^{v ⬝ y}`. -/
def stage24BasisTwoRowRoundedCross {q : ℕ} (active companion : NonzeroVector 2)
    (v : Fin q → F2) (sigma : F2) (F : (Fin q → F2) → ℝ)
    (beta : ℝ) (T : MatrixSpace 2 q) : Sign :=
  stage24RoundedCross (fun x ↦ dotProduct v x = sigma) F
    (fun y ↦ f2SignSign (dotProduct v y)) beta
      (rowReadout active.1 T, rowReadout companion.1 T)

/-- For `v ≠ 0`, the rounded model `stage24BasisTwoRowRoundedCross` is a generalized cross: the
mixed cross with row direction `active` and column direction `v` that reads `sign(F (activeᵀT))`
when `v ⬝ activeᵀT ≠ sigma` and a function of the column readout `Tv` otherwise. -/
theorem exists_cross_eq_stage24BasisTwoRowRoundedCross {q : ℕ}
    (active companion : NonzeroVector 2) (v : Fin q → F2) (hv : v ≠ 0)
    (sigma : F2) (F : (Fin q → F2) → ℝ) (beta : ℝ) :
    ∃ G : Cross 2 q, ∀ T,
      G T = stage24BasisTwoRowRoundedCross active companion v sigma F beta T := by
  let phi : (Fin q → F2) → Sign := fun x ↦ roundSign (F x)
  let psi : (Fin 2 → F2) → Sign := fun c ↦
    signMul (roundSign beta) (f2SignSign (dotProduct companion.1 c))
  let G : Cross 2 q := Cross.mixedCross active.1 v active.2 hv
    (sigma + 1) phi psi
  refine ⟨G, ?_⟩
  intro T
  by_cases hreinforcement : dotProduct v (rowReadout active.1 T) = sigma
  · have hbranch : dotProduct v (rowReadout active.1 T) ≠ sigma + 1 := by
      rw [f2_ne_add_one_iff_eq]
      exact hreinforcement
    rw [show G T = psi (columnReadout T v) by
      exact Cross.mixedCross_apply_of_branch_ne active.1 v active.2 hv
        (sigma + 1) phi psi T hbranch]
    simp only [stage24BasisTwoRowRoundedCross, stage24RoundedCross,
      hreinforcement, ite_true, psi]
    apply congrArg (signMul (roundSign beta))
    apply Subtype.ext
    simp only [f2SignSign_coe]
    rw [dotProduct_rowReadout_eq_dotProduct_columnReadout companion.1 v T]
  · have hbranch : dotProduct v (rowReadout active.1 T) = sigma + 1 := by
      rw [f2_eq_add_one_iff_ne]
      exact hreinforcement
    rw [show G T = phi (rowReadout active.1 T) by
      exact Cross.mixedCross_apply_of_branch_eq active.1 v active.2 hv
        (sigma + 1) phi psi T hbranch]
    simp [stage24BasisTwoRowRoundedCross, stage24RoundedCross,
      hreinforcement, phi]

/-- Cross rounding in ordered row coordinates: if an equivalence of `F₂^{2×q}` with pairs of rows
reads off the row readouts of `active` and `companion`, `v ≠ 0`, and `g` has mean squared distance
at most `E²` from `stage24BasisTwoRowModel` (with the bounds on `F`, `beta`, `gamma`, `rho` and `E`
of `stage24_crossRoundingEstimate`), then some generalized cross is within Hamming distance
`8 * E + rho` of `g`. -/
theorem exists_cross_hammingDistance_le_of_stage24BasisTwoRowModel
    {q : ℕ} (active companion : NonzeroVector 2)
    (rowPairEquiv : MatrixSpace 2 q ≃
      ((Fin q → F2) × (Fin q → F2)))
    (hfirst : ∀ T, (rowPairEquiv T).1 = rowReadout active.1 T)
    (hsecond : ∀ T, (rowPairEquiv T).2 = rowReadout companion.1 T)
    (v : Fin q → F2) (hv : v ≠ 0) (sigma : F2)
    (g : MatrixSpace 2 q → Sign) (F : (Fin q → F2) → ℝ)
    (beta gamma rho E : ℝ)
    (hE : 0 ≤ E) (hEOne : E ≤ 1) (hrhoNonneg : 0 ≤ rho)
    (hrho : rho ≤ 1 / 4) (hbounded : ∀ x, |F x| ≤ 7)
    (hbeta : |2 * |beta| - 1| ≤ rho)
    (hgamma : |2 * |gamma| - 1| ≤ rho)
    (herror : Probability.avg (fun T : MatrixSpace 2 q ↦
      ((g T : ℝ) -
        stage24BasisTwoRowModel active companion v sigma F beta gamma T) ^ 2) ≤
          E ^ 2) :
    ∃ G : Cross 2 q, hammingDistance g (fun T ↦ G T) ≤ 8 * E + rho := by
  let reinforcement : (Fin q → F2) → Prop := fun x ↦ dotProduct v x = sigma
  let chi : (Fin q → F2) → Sign := fun y ↦ f2SignSign (dotProduct v y)
  let gPair : ((Fin q → F2) × (Fin q → F2)) → Sign :=
    fun rows ↦ g (rowPairEquiv.symm rows)
  have hhalf : Probability.avg (fun x ↦ if reinforcement x then (1 : ℝ) else 0) = 1 / 2 :=
    avg_dotProduct_eq_indicator q v hv sigma
  have hbalanced : Probability.avg (fun y ↦ (chi y : ℝ)) = 0 :=
    avg_stage24RowCharacter_eq_zero v hv
  have herrorEquiv := Probability.avg_equiv rowPairEquiv.symm
    (fun T : MatrixSpace 2 q ↦
      ((g T : ℝ) -
        stage24BasisTwoRowModel active companion v sigma F beta gamma T) ^ 2)
  have herrorPair : Probability.avg (fun rows : (Fin q → F2) × (Fin q → F2) ↦
      ((gPair rows : ℝ) -
        stage24CrossModel reinforcement F chi beta gamma rows) ^ 2) ≤ E ^ 2 := by
    calc
      Probability.avg (fun rows : (Fin q → F2) × (Fin q → F2) ↦
          ((gPair rows : ℝ) -
            stage24CrossModel reinforcement F chi beta gamma rows) ^ 2) =
          Probability.avg (fun rows ↦
            ((g (rowPairEquiv.symm rows) : ℝ) -
              stage24BasisTwoRowModel active companion v sigma F beta gamma
                (rowPairEquiv.symm rows)) ^ 2) := by
        apply congrArg Probability.avg
        funext rows
        have hfirst' := hfirst (rowPairEquiv.symm rows)
        have hsecond' := hsecond (rowPairEquiv.symm rows)
        simp only [Equiv.apply_symm_apply] at hfirst' hsecond'
        simp [gPair, stage24BasisTwoRowModel, reinforcement, chi,
          hfirst'.symm, hsecond'.symm]
      _ = Probability.avg (fun T : MatrixSpace 2 q ↦
          ((g T : ℝ) -
            stage24BasisTwoRowModel active companion v sigma F beta gamma T) ^ 2) :=
        herrorEquiv
      _ ≤ E ^ 2 := herror
  have hpair := stage24_crossRoundingEstimate reinforcement chi gPair F
    beta gamma rho E hE hEOne hrhoNonneg hrho hhalf hbalanced hbounded
      hbeta hgamma herrorPair
  have hdistanceEquiv := Probability.avg_equiv rowPairEquiv.symm
    (fun T : MatrixSpace 2 q ↦
      if g T = stage24BasisTwoRowRoundedCross active companion v sigma F beta T
      then (0 : ℝ) else 1)
  have hmatrix : hammingDistance g
      (stage24BasisTwoRowRoundedCross active companion v sigma F beta) ≤
        8 * E + rho := by
    unfold hammingDistance at hpair ⊢
    calc
      Probability.avg (fun T : MatrixSpace 2 q ↦
          if g T = stage24BasisTwoRowRoundedCross active companion v sigma F beta T
          then (0 : ℝ) else 1) =
          Probability.avg (fun rows ↦
            if g (rowPairEquiv.symm rows) =
              stage24BasisTwoRowRoundedCross active companion v sigma F beta
                (rowPairEquiv.symm rows)
            then (0 : ℝ) else 1) := hdistanceEquiv.symm
      _ = Probability.avg (fun rows ↦
          if gPair rows = stage24RoundedCross reinforcement F chi beta rows
          then (0 : ℝ) else 1) := by
        apply congrArg Probability.avg
        funext rows
        have hfirst' := hfirst (rowPairEquiv.symm rows)
        have hsecond' := hsecond (rowPairEquiv.symm rows)
        simp only [Equiv.apply_symm_apply] at hfirst' hsecond'
        simp [gPair, reinforcement, chi, stage24BasisTwoRowRoundedCross,
          hfirst'.symm, hsecond'.symm]
      _ ≤ 8 * E + rho := hpair
  obtain ⟨G, hG⟩ := exists_cross_eq_stage24BasisTwoRowRoundedCross
    active companion v hv sigma F beta
  refine ⟨G, ?_⟩
  rw [show (fun T ↦ G T) =
      stage24BasisTwoRowRoundedCross active companion v sigma F beta by
    funext T
    exact hG T]
  exact hmatrix

/-- The equivalence `T ↦ (T 1, T 0)` of `F₂^{2×q}` with pairs of rows: second row, then first
row. -/
def twoRowSecondFirstEquiv (q : ℕ) :
    MatrixSpace 2 q ≃ ((Fin q → F2) × (Fin q → F2)) :=
  (twoRowMatrixEquiv q).trans (Equiv.prodComm _ _)

@[simp] theorem twoRowSecondFirstEquiv_apply_first {q : ℕ} (T : MatrixSpace 2 q) :
    (twoRowSecondFirstEquiv q T).1 = rowReadout twoRowSecond.1 T := by
  change T 1 = rowReadout twoRowSecond.1 T
  exact (rowReadout_twoRowSecond_eq T).symm

@[simp] theorem twoRowSecondFirstEquiv_apply_second {q : ℕ} (T : MatrixSpace 2 q) :
    (twoRowSecondFirstEquiv q T).2 = rowReadout twoRowFirst.1 T := by
  change T 0 = rowReadout twoRowFirst.1 T
  exact (rowReadout_twoRowFirst_eq T).symm

/-- The equivalence `T ↦ (T 0 + T 1, T 0)` of `F₂^{2×q}` with pairs of rows: the sum of the two rows
(the diagonal ruling), then the first row. -/
def twoRowDiagonalFirstEquiv (q : ℕ) :
    MatrixSpace 2 q ≃ ((Fin q → F2) × (Fin q → F2)) :=
  (twoRowMatrixEquiv q).trans (twoRowSecondDiagonalEquiv q)

@[simp] theorem twoRowDiagonalFirstEquiv_apply_first {q : ℕ}
    (T : MatrixSpace 2 q) :
    (twoRowDiagonalFirstEquiv q T).1 = rowReadout twoRowDiagonal.1 T := by
  rw [show (twoRowDiagonalFirstEquiv q T).1 = T 0 + T 1 by rfl]
  exact rowReadout_twoRowDiagonal_eq T |>.symm

@[simp] theorem twoRowDiagonalFirstEquiv_apply_second {q : ℕ}
    (T : MatrixSpace 2 q) :
    (twoRowDiagonalFirstEquiv q T).2 = rowReadout twoRowFirst.1 T := by
  change T 0 = rowReadout twoRowFirst.1 T
  exact (rowReadout_twoRowFirst_eq T).symm

end
end Grassmann.BilinearForms
