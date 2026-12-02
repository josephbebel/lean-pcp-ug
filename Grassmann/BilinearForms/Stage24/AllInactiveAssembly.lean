import Grassmann.BilinearForms.Stage24.InactiveModel
import Grassmann.BilinearForms.Stage24.SketchRounding
import Grassmann.BilinearForms.Stage24.TwoRowDecomposition
import Probability.Average.L2Triangle

/-!
# Row width two: the all-inactive case

This file is one case of the explicit-constant stability theorem in row width two
(`exists_cross_hammingDistance_le_stage24`). For a sign function `g` on `F₂^{2×q}`, the three
ruling components (`stage24RulingComponent`) are the row-ruling marginals of `g` for the three
nonzero row directions: first row, second row, and their sum (the diagonal). Here the phase
character `v` is nonzero and all three components are inactive: their derivative energy is at
most `4 * kappa` in every direction `t` with `v ⬝ t = 0`. Each component is then close to an affine
Walsh function `a + β (-1)^{v ⬝ z}` of its row readout, and `(-1)^{v ⬝ uᵀT} = (-1)^{u ⬝ Tv}`, so the
sum of the three models depends only on the column readout `Tv`. Rounding it gives a column-sketch
cross (`Cross.columnSketch`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- An affine Walsh function of the row readout `uᵀT` in direction `v` equals the affine Walsh
function with the same coefficients of the column readout `Tv` in direction `u`, since
`v ⬝ uᵀT = u ⬝ Tv`. -/
theorem affineWalshModel_rowReadout_eq_columnReadout
    {p q : ℕ} (a beta : ℝ) (u : Fin p → F2) (v : Fin q → F2)
    (T : MatrixSpace p q) :
    affineWalshModel a beta v (rowReadout u T) =
      affineWalshModel a beta u (columnReadout T v) := by
  unfold affineWalshModel
  rw [dotProduct_rowReadout_eq_dotProduct_columnReadout]

/-- The function of the column readout `c = Tv ∈ F₂²` obtained from the additive model
`E g + A + B + C` by replacing each of the three ruling components by an affine Walsh function. -/
def stage24AllInactiveColumnModel {q : ℕ} (g : MatrixSpace 2 q → Sign)
    (aFirst betaFirst aSecond betaSecond aDiagonal betaDiagonal : ℝ)
    (c : Fin 2 → F2) : ℝ :=
  Probability.avg (fun T ↦ (g T : ℝ)) +
    affineWalshModel aFirst betaFirst twoRowFirst.1 c +
    affineWalshModel aSecond betaSecond twoRowSecond.1 c +
    affineWalshModel aDiagonal betaDiagonal twoRowDiagonal.1 c

/-- The all-inactive case for a nonzero phase character `v`: if the high-rank tail of `g` is at
most `tau ^ 2` and every ruling component has derivative energy at most `4 * kappa` in every
direction of the kernel of `t ↦ v ⬝ t`, then some generalized cross (a column sketch) is within
Hamming distance `(tau + 3 * √(2 * kappa)) ^ 2` of `g`. -/
theorem exists_columnSketch_hammingDistance_le_of_allInactive
    {q : ℕ} (g : MatrixSpace 2 q → Sign) (v : NonzeroVector q)
    (kappa tau : ℝ) (hkappa : 0 ≤ kappa) (htau : 0 ≤ tau)
    (htail : highRankTail (fun T ↦ (g T : ℝ)) ≤ tau ^ 2)
    (hinactive : ∀ r : NonzeroVector 2, ∀ t : DotKernel v.1,
      additiveDerivativeEnergy (stage24RulingComponent g r) t.1 ≤ 4 * kappa) :
    ∃ G : Cross 2 q,
      hammingDistance g (fun T ↦ G T) ≤
        (tau + 3 * Real.sqrt (2 * kappa)) ^ 2 := by
  let f : MatrixSpace 2 q → ℝ := fun T ↦ (g T : ℝ)
  obtain ⟨aFirst, betaFirst, hFirst⟩ :=
    exists_affineWalshModel_of_inactive v (stage24RulingComponent g twoRowFirst)
      kappa (hinactive twoRowFirst)
  obtain ⟨aSecond, betaSecond, hSecond⟩ :=
    exists_affineWalshModel_of_inactive v (stage24RulingComponent g twoRowSecond)
      kappa (hinactive twoRowSecond)
  obtain ⟨aDiagonal, betaDiagonal, hDiagonal⟩ :=
    exists_affineWalshModel_of_inactive v (stage24RulingComponent g twoRowDiagonal)
      kappa (hinactive twoRowDiagonal)
  let Q := stage24AllInactiveColumnModel g aFirst betaFirst aSecond betaSecond
    aDiagonal betaDiagonal
  let tailError : MatrixSpace 2 q → ℝ := fun T ↦
    f T -
      (Probability.avg f +
        stage24RulingComponent g twoRowFirst (rowReadout twoRowFirst.1 T) +
        stage24RulingComponent g twoRowSecond (rowReadout twoRowSecond.1 T) +
        stage24RulingComponent g twoRowDiagonal (rowReadout twoRowDiagonal.1 T))
  let firstError : MatrixSpace 2 q → ℝ := fun T ↦
    stage24RulingComponent g twoRowFirst (rowReadout twoRowFirst.1 T) -
      affineWalshModel aFirst betaFirst v.1 (rowReadout twoRowFirst.1 T)
  let secondError : MatrixSpace 2 q → ℝ := fun T ↦
    stage24RulingComponent g twoRowSecond (rowReadout twoRowSecond.1 T) -
      affineWalshModel aSecond betaSecond v.1 (rowReadout twoRowSecond.1 T)
  let diagonalError : MatrixSpace 2 q → ℝ := fun T ↦
    stage24RulingComponent g twoRowDiagonal (rowReadout twoRowDiagonal.1 T) -
      affineWalshModel aDiagonal betaDiagonal v.1 (rowReadout twoRowDiagonal.1 T)
  let componentScale := Real.sqrt (2 * kappa)
  have hscale : 0 ≤ componentScale := Real.sqrt_nonneg _
  have hscaleSq : componentScale ^ 2 = 2 * kappa := by
    exact Real.sq_sqrt (mul_nonneg (by norm_num) hkappa)
  have hTailError : Probability.avg (fun T ↦ tailError T ^ 2) ≤ tau ^ 2 := by
    rw [show Probability.avg (fun T ↦ tailError T ^ 2) = highRankTail f by
      exact avg_sq_sub_twoRow_threeRulingModel_eq_highRankTail f]
    exact htail
  have hFirstError : Probability.avg (fun T ↦ firstError T ^ 2) ≤ componentScale ^ 2 := by
    rw [show Probability.avg (fun T ↦ firstError T ^ 2) =
        Probability.avg (fun x ↦
          (stage24RulingComponent g twoRowFirst x -
            affineWalshModel aFirst betaFirst v.1 x) ^ 2) by
      simpa only [firstError] using
        (avg_comp_rowReadout twoRowFirst (fun x ↦
          (stage24RulingComponent g twoRowFirst x -
            affineWalshModel aFirst betaFirst v.1 x) ^ 2))]
    rw [hscaleSq]
    exact hFirst
  have hSecondError : Probability.avg (fun T ↦ secondError T ^ 2) ≤ componentScale ^ 2 := by
    rw [show Probability.avg (fun T ↦ secondError T ^ 2) =
        Probability.avg (fun x ↦
          (stage24RulingComponent g twoRowSecond x -
            affineWalshModel aSecond betaSecond v.1 x) ^ 2) by
      simpa only [secondError] using
        (avg_comp_rowReadout twoRowSecond (fun x ↦
          (stage24RulingComponent g twoRowSecond x -
            affineWalshModel aSecond betaSecond v.1 x) ^ 2))]
    rw [hscaleSq]
    exact hSecond
  have hDiagonalError : Probability.avg (fun T ↦ diagonalError T ^ 2) ≤
      componentScale ^ 2 := by
    rw [show Probability.avg (fun T ↦ diagonalError T ^ 2) =
        Probability.avg (fun x ↦
          (stage24RulingComponent g twoRowDiagonal x -
            affineWalshModel aDiagonal betaDiagonal v.1 x) ^ 2) by
      simpa only [diagonalError] using
        (avg_comp_rowReadout twoRowDiagonal (fun x ↦
          (stage24RulingComponent g twoRowDiagonal x -
            affineWalshModel aDiagonal betaDiagonal v.1 x) ^ 2))]
    rw [hscaleSq]
    exact hDiagonal
  have hComponents := Probability.avg_sq_add_add_le_sq_add_add_bounds
    firstError secondError diagonalError componentScale componentScale componentScale
    hscale hscale hscale hFirstError hSecondError hDiagonalError
  have hTotal := Probability.avg_sq_add_le_sq_add_bounds tailError
    (fun T ↦ firstError T + secondError T + diagonalError T)
    tau (componentScale + componentScale + componentScale) htau
    (by positivity) hTailError hComponents
  have herror : Probability.avg (fun T ↦ ((g T : ℝ) - Q (columnReadout T v.1)) ^ 2) ≤
      (tau + 3 * componentScale) ^ 2 := by
    calc
      Probability.avg (fun T ↦ ((g T : ℝ) - Q (columnReadout T v.1)) ^ 2) =
          Probability.avg (fun T ↦
            (tailError T +
              (firstError T + secondError T + diagonalError T)) ^ 2) := by
        apply congrArg Probability.avg
        funext T
        simp only [Q, stage24AllInactiveColumnModel]
        rw [← affineWalshModel_rowReadout_eq_columnReadout
          aFirst betaFirst twoRowFirst.1 v.1 T]
        rw [← affineWalshModel_rowReadout_eq_columnReadout
          aSecond betaSecond twoRowSecond.1 v.1 T]
        rw [← affineWalshModel_rowReadout_eq_columnReadout
          aDiagonal betaDiagonal twoRowDiagonal.1 v.1 T]
        simp only [tailError, firstError, secondError, diagonalError, f,
          stage24RulingComponent]
        ring
      _ ≤ (tau + (componentScale + componentScale + componentScale)) ^ 2 := hTotal
      _ = (tau + 3 * componentScale) ^ 2 := by ring
  exact stage24_exists_columnSketch_hammingDistance_le_of_avg_sq
    g v.1 Q ((tau + 3 * componentScale) ^ 2) herror

end
end Grassmann.BilinearForms
