import Grassmann.BilinearForms.Stage24.CrossRounding
import Grassmann.BilinearForms.PhaseKernel.TwoRow

/-!
# The rounded two-row cross is a generalized cross

The cross-rounding lemma (`stage24_crossRoundingEstimate`) is stated on a product `X × Y`. This
file transfers it to `F₂^{2×q}` through `twoRowMatrixEquiv` (a matrix is the pair of its rows) and
identifies the rounded function with a mixed generalized cross `Cross.mixedCross`: when the first
row `x` satisfies `v ⬝ x ≠ σ` (the cancellation branch) it is `roundSign (F x)`, a function of the
first row, and when `v ⬝ x = σ` (the reinforcement branch) it is `roundSign β` times the Walsh
character of `v` on the second row, a function of the column readout `T v`. The main result,
`exists_cross_hammingDistance_le_of_stage24TwoRowModel`, turns a mean-square approximation by the
two-row model into a generalized cross at Hamming distance at most `8E + ρ`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The Walsh sign `(-1)^b` of a bit `b`, as an element of `Sign`. -/
def f2SignSign (b : F2) : Sign :=
  ⟨Grassmann.f2Sign b, by
    rcases f2_eq_zero_or_one b with rfl | rfl
    · right
      exact Grassmann.f2Sign_zero
    · left
      exact Grassmann.f2Sign_one⟩

@[simp] theorem f2SignSign_coe (b : F2) :
    ((f2SignSign b : Sign) : ℝ) = Grassmann.f2Sign b := by
  rfl

/-- The first coordinate vector reads the first coordinate of a binary pair. -/
@[simp] theorem dotProduct_twoRowFirst (c : Fin 2 → F2) :
    dotProduct twoRowFirst.1 c = c 0 := by
  simp [dotProduct, twoRowFirst]

/-- The second coordinate vector reads the second coordinate of a binary pair. -/
@[simp] theorem dotProduct_twoRowSecond (c : Fin 2 → F2) :
    dotProduct twoRowSecond.1 c = c 1 := by
  simp [dotProduct, twoRowSecond]

/-- The Walsh sign `(-1)^{v ⬝ y}` of the second matrix row `y`. -/
def stage24SecondRowCharacter {q : ℕ} (v : Fin q → F2) (T : MatrixSpace 2 q) : Sign :=
  f2SignSign (dotProduct v (rowReadout twoRowSecond.1 T))

/-- The rounded function of the cross-rounding lemma on `F₂^{2×q}`: with first row `x`, it is
`roundSign β` times `stage24SecondRowCharacter v T` when `v ⬝ x = σ`, and `roundSign (F x)`
otherwise. -/
def stage24TwoRowRoundedCross {q : ℕ} (v : Fin q → F2) (sigma : F2)
    (F : (Fin q → F2) → ℝ) (beta : ℝ) (T : MatrixSpace 2 q) : Sign :=
  if dotProduct v (rowReadout twoRowFirst.1 T) = sigma then
    signMul (roundSign beta) (stage24SecondRowCharacter v T)
  else roundSign (F (rowReadout twoRowFirst.1 T))

/-- The second entry of a column readout is the selected dot product on the second row. -/
theorem columnReadout_second_eq_dotProduct_secondRow {q : ℕ}
    (v : Fin q → F2) (T : MatrixSpace 2 q) :
    columnReadout T v 1 = dotProduct v (rowReadout twoRowSecond.1 T) := by
  rw [← dotProduct_twoRowSecond (columnReadout T v)]
  exact (dotProduct_rowReadout_eq_dotProduct_columnReadout twoRowSecond.1 v T).symm

/-- The readout along the first coordinate vector is the first matrix row. -/
@[simp] theorem rowReadout_twoRowFirst_eq {q : ℕ} (T : MatrixSpace 2 q) :
    rowReadout twoRowFirst.1 T = T 0 := by
  funext j
  simp [rowReadout, Matrix.vecMul, twoRowFirst]

/-- The readout along the second coordinate vector is the second matrix row. -/
@[simp] theorem rowReadout_twoRowSecond_eq {q : ℕ} (T : MatrixSpace 2 q) :
    rowReadout twoRowSecond.1 T = T 1 := by
  funext j
  simp [rowReadout, Matrix.vecMul, twoRowSecond]

/-- A two-row binary matrix is equivalently an ordered pair of row vectors. -/
def twoRowMatrixEquiv (q : ℕ) :
    MatrixSpace 2 q ≃ (Fin q → F2) × (Fin q → F2) where
  toFun T := (T 0, T 1)
  invFun rows i j := if i = 0 then rows.1 j else rows.2 j
  left_inv T := by
    funext i j
    fin_cases i <;> simp
  right_inv rows := by
    apply Prod.ext <;> funext j <;> simp

@[simp] theorem twoRowMatrixEquiv_apply_first {q : ℕ} (T : MatrixSpace 2 q) :
    (twoRowMatrixEquiv q T).1 = rowReadout twoRowFirst.1 T := by
  rw [rowReadout_twoRowFirst_eq]
  rfl

@[simp] theorem twoRowMatrixEquiv_apply_second {q : ℕ} (T : MatrixSpace 2 q) :
    (twoRowMatrixEquiv q T).2 = rowReadout twoRowSecond.1 T := by
  rw [rowReadout_twoRowSecond_eq]
  rfl

/-- The real model `stage24CrossModel` of the cross-rounding lemma on `F₂^{2×q}`, with
reinforcement set `{x : v ⬝ x = σ}` for the first row and character `y ↦ (-1)^{v ⬝ y}` on the
second row. -/
def stage24TwoRowModel {q : ℕ} (v : Fin q → F2) (sigma : F2)
    (F : (Fin q → F2) → ℝ) (beta gamma : ℝ) (T : MatrixSpace 2 q) : ℝ :=
  stage24CrossModel (fun x ↦ dotProduct v x = sigma) F
    (fun y ↦ f2SignSign (dotProduct v y)) beta gamma (twoRowMatrixEquiv q T)

/-- `stage24TwoRowRoundedCross` is `stage24RoundedCross` read through `twoRowMatrixEquiv`. -/
theorem stage24TwoRowRoundedCross_eq_productCoordinates {q : ℕ}
    (v : Fin q → F2) (sigma : F2) (F : (Fin q → F2) → ℝ)
    (beta : ℝ) (T : MatrixSpace 2 q) :
    stage24TwoRowRoundedCross v sigma F beta T =
      stage24RoundedCross (fun x ↦ dotProduct v x = sigma) F
        (fun y ↦ f2SignSign (dotProduct v y)) beta (twoRowMatrixEquiv q T) := by
  simp [stage24TwoRowRoundedCross, stage24RoundedCross, stage24SecondRowCharacter,
    twoRowMatrixEquiv_apply_first, twoRowMatrixEquiv_apply_second]

/-- The equality indicator of a binary bit is its affine Walsh expansion. -/
theorem f2EqualityIndicator_eq_half_add_character (a b : F2) :
    (if a = b then (1 : ℝ) else 0) =
      (1 + Grassmann.f2Sign (a + b)) / 2 := by
  have hone : (1 : F2) + 1 = 0 := by decide
  rcases f2_eq_zero_or_one a with rfl | rfl <;>
    rcases f2_eq_zero_or_one b with rfl | rfl <;> simp [hone]

/-- Every fiber of a nonzero binary functional has uniform mass one half. -/
theorem avg_dotProduct_eq_indicator (q : ℕ) (v : Fin q → F2) (hv : v ≠ 0)
    (sigma : F2) :
    Probability.avg (fun x : Fin q → F2 ↦
      if dotProduct v x = sigma then (1 : ℝ) else 0) = 1 / 2 := by
  have hcharacter := avg_f2Sign_dotProduct_eq_zero v hv
  calc
    Probability.avg (fun x : Fin q → F2 ↦
        if dotProduct v x = sigma then (1 : ℝ) else 0) =
        Probability.avg (fun x ↦ (1 +
          Grassmann.f2Sign (dotProduct v x + sigma)) / 2) := by
      apply congrArg Probability.avg
      funext x
      exact f2EqualityIndicator_eq_half_add_character (dotProduct v x) sigma
    _ = Probability.avg (fun x ↦ (1 +
        Grassmann.f2Sign (dotProduct v x) *
          Grassmann.f2Sign sigma) / 2) := by
      apply congrArg Probability.avg
      funext x
      rw [Grassmann.f2Sign_add]
    _ = (1 + Probability.avg (fun x ↦ Grassmann.f2Sign (dotProduct v x)) *
        Grassmann.f2Sign sigma) / 2 := by
      rw [show (fun x : Fin q → F2 ↦
          (1 + Grassmann.f2Sign (dotProduct v x) *
            Grassmann.f2Sign sigma) / 2) =
          (fun x ↦ (1 / 2 : ℝ) +
            (Grassmann.f2Sign sigma / 2) *
              Grassmann.f2Sign (dotProduct v x)) by
        funext x
        ring]
      rw [Probability.avg_const_add, Probability.avg_mul_left]
      ring
    _ = 1 / 2 := by rw [hcharacter]; ring

/-- For `v ≠ 0` the character `y ↦ (-1)^{v ⬝ y}` has mean zero. -/
theorem avg_stage24RowCharacter_eq_zero {q : ℕ} (v : Fin q → F2) (hv : v ≠ 0) :
    Probability.avg (fun y : Fin q → F2 ↦ (f2SignSign (dotProduct v y) : ℝ)) = 0 := by
  exact avg_f2Sign_dotProduct_eq_zero v hv

/-- For `v ≠ 0` the rounded function `stage24TwoRowRoundedCross` is a generalized cross: the mixed
cross with row direction `e₁`, column direction `v` and branch bit `σ + 1`. -/
theorem exists_cross_eq_stage24TwoRowRoundedCross {q : ℕ}
    (v : Fin q → F2) (hv : v ≠ 0) (sigma : F2)
    (F : (Fin q → F2) → ℝ) (beta : ℝ) :
    ∃ G : Cross 2 q, ∀ T, G T = stage24TwoRowRoundedCross v sigma F beta T := by
  let phi : (Fin q → F2) → Sign := fun x ↦ roundSign (F x)
  let psi : (Fin 2 → F2) → Sign := fun c ↦
    signMul (roundSign beta) (f2SignSign (c 1))
  let G : Cross 2 q := Cross.mixedCross twoRowFirst.1 v twoRowFirst.2 hv
    (sigma + 1) phi psi
  refine ⟨G, ?_⟩
  intro T
  by_cases hreinforcement : dotProduct v (rowReadout twoRowFirst.1 T) = sigma
  · have hbranch : dotProduct v (rowReadout twoRowFirst.1 T) ≠ sigma + 1 := by
      rw [f2_ne_add_one_iff_eq]
      exact hreinforcement
    rw [show G T = psi (columnReadout T v) by
      exact Cross.mixedCross_apply_of_branch_ne twoRowFirst.1 v twoRowFirst.2 hv
        (sigma + 1) phi psi T hbranch]
    simp only [stage24TwoRowRoundedCross, hreinforcement, ite_true, psi,
      stage24SecondRowCharacter]
    rw [columnReadout_second_eq_dotProduct_secondRow]
  · have hbranch : dotProduct v (rowReadout twoRowFirst.1 T) = sigma + 1 := by
      rw [f2_eq_add_one_iff_ne]
      exact hreinforcement
    rw [show G T = phi (rowReadout twoRowFirst.1 T) by
      exact Cross.mixedCross_apply_of_branch_eq twoRowFirst.1 v twoRowFirst.2 hv
        (sigma + 1) phi psi T hbranch]
    rw [stage24TwoRowRoundedCross, ite_eq_right hreinforcement]

/-- Cross rounding for two-row functions, the case of one active ruling component. Let `v ≠ 0`,
`0 ≤ E ≤ 1`, `0 ≤ ρ ≤ 1/4`, `|F| ≤ 7`, `|2|β| - 1| ≤ ρ` and `|2|γ| - 1| ≤ ρ`. If `g` is within
mean square `E²` of `stage24TwoRowModel v σ F β γ`, then some generalized cross is within
Hamming distance `8E + ρ` of `g`. -/
theorem exists_cross_hammingDistance_le_of_stage24TwoRowModel
    {q : ℕ} (v : Fin q → F2) (hv : v ≠ 0) (sigma : F2)
    (g : MatrixSpace 2 q → Sign) (F : (Fin q → F2) → ℝ)
    (beta gamma rho E : ℝ)
    (hE : 0 ≤ E) (hEOne : E ≤ 1) (hrhoNonneg : 0 ≤ rho)
    (hrho : rho ≤ 1 / 4) (hbounded : ∀ x, |F x| ≤ 7)
    (hbeta : |2 * |beta| - 1| ≤ rho)
    (hgamma : |2 * |gamma| - 1| ≤ rho)
    (herror : Probability.avg (fun T : MatrixSpace 2 q ↦
      ((g T : ℝ) - stage24TwoRowModel v sigma F beta gamma T) ^ 2) ≤ E ^ 2) :
    ∃ G : Cross 2 q, hammingDistance g (fun T ↦ G T) ≤ 8 * E + rho := by
  let rowEquiv := twoRowMatrixEquiv q
  let reinforcement : (Fin q → F2) → Prop := fun x ↦ dotProduct v x = sigma
  let chi : (Fin q → F2) → Sign := fun y ↦ f2SignSign (dotProduct v y)
  let gPair : ((Fin q → F2) × (Fin q → F2)) → Sign :=
    fun rows ↦ g (rowEquiv.symm rows)
  have hhalf : Probability.avg (fun x ↦ if reinforcement x then (1 : ℝ) else 0) = 1 / 2 :=
    avg_dotProduct_eq_indicator q v hv sigma
  have hbalanced : Probability.avg (fun y ↦ (chi y : ℝ)) = 0 :=
    avg_stage24RowCharacter_eq_zero v hv
  have herrorEquiv := Probability.avg_equiv rowEquiv.symm (fun T : MatrixSpace 2 q ↦
    ((g T : ℝ) - stage24TwoRowModel v sigma F beta gamma T) ^ 2)
  have herrorPair : Probability.avg (fun rows : (Fin q → F2) × (Fin q → F2) ↦
      ((gPair rows : ℝ) -
        stage24CrossModel reinforcement F chi beta gamma rows) ^ 2) ≤ E ^ 2 := by
    calc
      Probability.avg (fun rows : (Fin q → F2) × (Fin q → F2) ↦
          ((gPair rows : ℝ) -
            stage24CrossModel reinforcement F chi beta gamma rows) ^ 2) =
          Probability.avg (fun rows ↦
            ((g (rowEquiv.symm rows) : ℝ) -
              stage24TwoRowModel v sigma F beta gamma (rowEquiv.symm rows)) ^ 2) := by
        apply congrArg Probability.avg
        funext rows
        simp [gPair, stage24TwoRowModel, reinforcement, chi, rowEquiv]
      _ = Probability.avg (fun T : MatrixSpace 2 q ↦
          ((g T : ℝ) - stage24TwoRowModel v sigma F beta gamma T) ^ 2) :=
        herrorEquiv
      _ ≤ E ^ 2 := herror
  have hpair := stage24_crossRoundingEstimate reinforcement chi gPair F
    beta gamma rho E hE hEOne hrhoNonneg hrho hhalf hbalanced hbounded
      hbeta hgamma herrorPair
  have hdistanceEquiv := Probability.avg_equiv rowEquiv.symm (fun T : MatrixSpace 2 q ↦
    if g T = stage24TwoRowRoundedCross v sigma F beta T then (0 : ℝ) else 1)
  have hmatrix : hammingDistance g (stage24TwoRowRoundedCross v sigma F beta) ≤
      8 * E + rho := by
    unfold hammingDistance at hpair ⊢
    calc
      Probability.avg (fun T : MatrixSpace 2 q ↦
          if g T = stage24TwoRowRoundedCross v sigma F beta T then (0 : ℝ) else 1) =
          Probability.avg (fun rows ↦
            if g (rowEquiv.symm rows) =
              stage24TwoRowRoundedCross v sigma F beta (rowEquiv.symm rows)
            then (0 : ℝ) else 1) := hdistanceEquiv.symm
      _ = Probability.avg (fun rows ↦
          if gPair rows = stage24RoundedCross reinforcement F chi beta rows
          then (0 : ℝ) else 1) := by
        apply congrArg Probability.avg
        funext rows
        simp [gPair, reinforcement, chi, rowEquiv,
          stage24TwoRowRoundedCross_eq_productCoordinates]
      _ ≤ 8 * E + rho := hpair
  obtain ⟨G, hG⟩ := exists_cross_eq_stage24TwoRowRoundedCross v hv sigma F beta
  refine ⟨G, ?_⟩
  rw [show (fun T ↦ G T) = stage24TwoRowRoundedCross v sigma F beta by
    funext T
    exact hG T]
  exact hmatrix

end
end Grassmann.BilinearForms
