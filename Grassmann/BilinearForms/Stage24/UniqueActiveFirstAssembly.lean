import Grassmann.BilinearForms.Stage24.ZeroPhaseAssembly

/-!
# The unique-active case with the first ruling active

This file proves the bound of the two-row argument (the proof of the row-width-two stability
theorem `exists_cross_hammingDistance_le_stage24`) when the phase character `v` is nonzero, the
first-row ruling component is active, and the second-row and diagonal components are inactive on
`ker v`. The two inactive components are replaced by affine Walsh models with pinned gaps, whose
constant terms vanish because ruling marginals have mean zero. Their two Walsh terms then form
exactly the cancellation/reinforcement model of the cross-rounding lemma, with branch bit
`stage24ReinforcementBit`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The bit `σ` with `(-1)^σ = sign β · sign γ`: `0` if `β` and `γ` round to the same sign and
`1` otherwise. On the fiber `v ⬝ x = σ` of the active readout the two Walsh terms `β (-1)^{v ⬝ y}`
and `γ (-1)^{v ⬝ (x+y)}` reinforce. -/
def stage24ReinforcementBit (beta gamma : ℝ) : F2 :=
  if roundSign beta = roundSign gamma then 0 else 1

/-- The Walsh sign of the reinforcement bit is the product of the rounded signs of `β` and
`γ`. -/
theorem f2Sign_stage24ReinforcementBit (beta gamma : ℝ) :
    Grassmann.f2Sign (stage24ReinforcementBit beta gamma) =
      ((roundSign beta : Sign) : ℝ) * ((roundSign gamma : Sign) : ℝ) := by
  by_cases h : roundSign beta = roundSign gamma
  · rw [stage24ReinforcementBit, ite_eq_left h, Grassmann.f2Sign_zero, h]
    rw [← sq]
    rw [← sq_abs, Sign.abs_coe]
    norm_num
  · rw [stage24ReinforcementBit, ite_eq_right h, Grassmann.f2Sign_one]
    have hsum := Sign.coe_add_eq_zero_of_ne (roundSign beta) (roundSign gamma) h
    have hbetaSq : (((roundSign beta : Sign) : ℝ)) ^ 2 = 1 := by
      rw [← sq_abs, Sign.abs_coe]
      norm_num
    have hgammaCoe : ((roundSign gamma : Sign) : ℝ) =
        -((roundSign beta : Sign) : ℝ) := by
      linarith
    rw [hgammaCoe]
    nlinarith

/-- If `σ` has Walsh sign `sign β · sign γ`, the two-row model `stage24TwoRowModel v σ F β γ` at
`T` is `F x + β (-1)^{v ⬝ y} + γ (-1)^{v ⬝ (x+y)}`, where `x, y` are the rows of `T`. -/
theorem stage24TwoRowModel_eq_active_add_twoWalsh {q : ℕ}
    (v : Fin q → F2) (sigma : F2) (F : (Fin q → F2) → ℝ)
    (beta gamma : ℝ)
    (hsigma : Grassmann.f2Sign sigma =
      ((roundSign beta : Sign) : ℝ) * ((roundSign gamma : Sign) : ℝ))
    (T : MatrixSpace 2 q) :
    stage24TwoRowModel v sigma F beta gamma T =
      F (rowReadout twoRowFirst.1 T) +
        beta * Grassmann.f2Sign
          (dotProduct v (rowReadout twoRowSecond.1 T)) +
        gamma * Grassmann.f2Sign
          (dotProduct v (rowReadout twoRowDiagonal.1 T)) := by
  have hdiagonal : rowReadout twoRowDiagonal.1 T =
      rowReadout twoRowFirst.1 T + rowReadout twoRowSecond.1 T := by
    rw [rowReadout_twoRowDiagonal_eq, rowReadout_twoRowFirst_eq,
      rowReadout_twoRowSecond_eq]
  have hdotDiagonal : dotProduct v (rowReadout twoRowDiagonal.1 T) =
      dotProduct v (rowReadout twoRowFirst.1 T) +
        dotProduct v (rowReadout twoRowSecond.1 T) := by
    rw [hdiagonal]
    change dotFunctional v
      (rowReadout twoRowFirst.1 T + rowReadout twoRowSecond.1 T) = _
    rw [map_add]
    rfl
  by_cases hreinforce : dotProduct v (rowReadout twoRowFirst.1 T) = sigma
  · rw [stage24TwoRowModel, stage24CrossModel]
    simp only [twoRowMatrixEquiv_apply_first, twoRowMatrixEquiv_apply_second]
    rw [ite_eq_left hreinforce]
    simp only [f2SignSign_coe, stage24ReinforcementCoefficient]
    rw [hdotDiagonal, Grassmann.f2Sign_add, hreinforce, hsigma]
    ring
  · have hbit : dotProduct v (rowReadout twoRowFirst.1 T) = sigma + 1 := by
      rw [f2_eq_add_one_iff_ne]
      exact hreinforce
    rw [stage24TwoRowModel, stage24CrossModel]
    simp only [twoRowMatrixEquiv_apply_first, twoRowMatrixEquiv_apply_second]
    rw [ite_eq_right hreinforce]
    simp only [f2SignSign_coe, stage24CancellationCoefficient]
    rw [hdotDiagonal, Grassmann.f2Sign_add, hbit,
      Grassmann.f2Sign_add, hsigma,
      Grassmann.f2Sign_one]
    ring

/-- The unique-active case with the first-row ruling active. Under the hypotheses of
`exists_cross_hammingDistance_le_of_basisActive`, with the second-row and diagonal components
inactive on `ker v`, some generalized cross is within Hamming distance
`8(τ + 2√(2κ)) + √110 η + 2√(2κ)` of `g`. -/
theorem exists_cross_hammingDistance_le_of_firstActive
    {q : ℕ} (g : MatrixSpace 2 q → Sign) (v : NonzeroVector q)
    (kappa eta tau : ℝ) (hkappa : 0 ≤ kappa) (heta : 0 ≤ eta)
    (htau : 0 ≤ tau)
    (htail : highRankTail (fun T ↦ (g T : ℝ)) ≤ tau ^ 2)
    (hinactiveSecond : ∀ t : DotKernel v.1,
      additiveDerivativeEnergy (stage24RulingComponent g twoRowSecond) t.1 ≤
        4 * kappa)
    (hinactiveDiagonal : ∀ t : DotKernel v.1,
      additiveDerivativeEnergy (stage24RulingComponent g twoRowDiagonal) t.1 ≤
        4 * kappa)
    (hodd : ∀ t : Fin q → F2, dotProduct v.1 t = 1 → ∀ r : NonzeroVector 2,
      Probability.avg (fun x ↦ phaseTypeSignDistance
        (additiveDerivative t (stage24RulingComponent g r) x) ^ 2) ≤
          110 * eta ^ 2)
    (hEOne : tau + 2 * Real.sqrt (2 * kappa) ≤ 1)
    (hrho : Real.sqrt 110 * eta + 2 * Real.sqrt (2 * kappa) ≤ 1 / 4) :
    ∃ G : Cross 2 q,
      hammingDistance g (fun T ↦ G T) ≤
        8 * (tau + 2 * Real.sqrt (2 * kappa)) +
          (Real.sqrt 110 * eta + 2 * Real.sqrt (2 * kappa)) := by
  let f : MatrixSpace 2 q → ℝ := fun T ↦ (g T : ℝ)
  let componentScale := Real.sqrt (2 * kappa)
  let E := tau + 2 * componentScale
  let rho := Real.sqrt 110 * eta + 2 * componentScale
  obtain ⟨aSecond, beta, hSecond, hSecondPinned⟩ :=
    exists_pinnedAffineWalshModel_of_inactive v
      (stage24RulingComponent g twoRowSecond) kappa eta heta
      hinactiveSecond (fun t ht ↦ hodd t ht twoRowSecond)
  obtain ⟨haSecond, hbeta⟩ := hSecondPinned
  obtain ⟨aDiagonal, gamma, hDiagonal, hDiagonalPinned⟩ :=
    exists_pinnedAffineWalshModel_of_inactive v
      (stage24RulingComponent g twoRowDiagonal) kappa eta heta
      hinactiveDiagonal (fun t ht ↦ hodd t ht twoRowDiagonal)
  obtain ⟨haDiagonal, hgamma⟩ := hDiagonalPinned
  have haSecondZero : aSecond = 0 := by
    rw [haSecond]
    exact avg_rowRulingMarginal_eq_zero f twoRowSecond
  have haDiagonalZero : aDiagonal = 0 := by
    rw [haDiagonal]
    exact avg_rowRulingMarginal_eq_zero f twoRowDiagonal
  let F : (Fin q → F2) → ℝ := fun x ↦
    Probability.avg f + stage24RulingComponent g twoRowFirst x + aSecond + aDiagonal
  let sigma := stage24ReinforcementBit beta gamma
  have hsigma : Grassmann.f2Sign sigma =
      ((roundSign beta : Sign) : ℝ) * ((roundSign gamma : Sign) : ℝ) :=
    f2Sign_stage24ReinforcementBit beta gamma
  have hbounded : ∀ x, |F x| ≤ 7 := by
    intro x
    have hglobal := avg_signFunction_bounds g
    have hglobalAbs : |Probability.avg f| ≤ 1 := abs_le.mpr hglobal
    have hactive := abs_rowRulingMarginal_le_two g twoRowFirst x
    rw [show F x = Probability.avg f + stage24RulingComponent g twoRowFirst x by
      simp [F, haSecondZero, haDiagonalZero]]
    calc
      |Probability.avg f + stage24RulingComponent g twoRowFirst x| ≤
          |Probability.avg f| + |stage24RulingComponent g twoRowFirst x| := abs_add_le _ _
      _ ≤ 1 + 2 := add_le_add hglobalAbs hactive
      _ ≤ 7 := by norm_num
  let tailError : MatrixSpace 2 q → ℝ := fun T ↦
    f T -
      (Probability.avg f +
        stage24RulingComponent g twoRowFirst (rowReadout twoRowFirst.1 T) +
        stage24RulingComponent g twoRowSecond (rowReadout twoRowSecond.1 T) +
        stage24RulingComponent g twoRowDiagonal (rowReadout twoRowDiagonal.1 T))
  let secondError : MatrixSpace 2 q → ℝ := fun T ↦
    stage24RulingComponent g twoRowSecond (rowReadout twoRowSecond.1 T) -
      affineWalshModel aSecond beta v.1 (rowReadout twoRowSecond.1 T)
  let diagonalError : MatrixSpace 2 q → ℝ := fun T ↦
    stage24RulingComponent g twoRowDiagonal (rowReadout twoRowDiagonal.1 T) -
      affineWalshModel aDiagonal gamma v.1 (rowReadout twoRowDiagonal.1 T)
  have hscale : 0 ≤ componentScale := Real.sqrt_nonneg _
  have hscaleSq : componentScale ^ 2 = 2 * kappa := by
    exact Real.sq_sqrt (mul_nonneg (by norm_num) hkappa)
  have hTailError : Probability.avg (fun T ↦ tailError T ^ 2) ≤ tau ^ 2 := by
    rw [show Probability.avg (fun T ↦ tailError T ^ 2) = highRankTail f by
      exact avg_sq_sub_twoRow_threeRulingModel_eq_highRankTail f]
    exact htail
  have hSecondError : Probability.avg (fun T ↦ secondError T ^ 2) ≤ componentScale ^ 2 := by
    rw [show Probability.avg (fun T ↦ secondError T ^ 2) =
        Probability.avg (fun x ↦ (stage24RulingComponent g twoRowSecond x -
          affineWalshModel aSecond beta v.1 x) ^ 2) by
      simpa only [secondError] using
        (avg_comp_rowReadout twoRowSecond (fun x ↦
          (stage24RulingComponent g twoRowSecond x -
            affineWalshModel aSecond beta v.1 x) ^ 2))]
    rw [hscaleSq]
    exact hSecond
  have hDiagonalError : Probability.avg (fun T ↦ diagonalError T ^ 2) ≤
      componentScale ^ 2 := by
    rw [show Probability.avg (fun T ↦ diagonalError T ^ 2) =
        Probability.avg (fun x ↦ (stage24RulingComponent g twoRowDiagonal x -
          affineWalshModel aDiagonal gamma v.1 x) ^ 2) by
      simpa only [diagonalError] using
        (avg_comp_rowReadout twoRowDiagonal (fun x ↦
          (stage24RulingComponent g twoRowDiagonal x -
            affineWalshModel aDiagonal gamma v.1 x) ^ 2))]
    rw [hscaleSq]
    exact hDiagonal
  have hTotal := Probability.avg_sq_add_add_le_sq_add_add_bounds
    tailError secondError diagonalError tau componentScale componentScale
    htau hscale hscale hTailError hSecondError hDiagonalError
  have herror : Probability.avg (fun T ↦
      ((g T : ℝ) - stage24TwoRowModel v.1 sigma F beta gamma T) ^ 2) ≤ E ^ 2 := by
    calc
      Probability.avg (fun T ↦
          ((g T : ℝ) - stage24TwoRowModel v.1 sigma F beta gamma T) ^ 2) =
          Probability.avg (fun T ↦ (tailError T + secondError T + diagonalError T) ^ 2) := by
        apply congrArg Probability.avg
        funext T
        rw [stage24TwoRowModel_eq_active_add_twoWalsh v.1 sigma F beta gamma hsigma]
        simp only [F, tailError, secondError, diagonalError, f, affineWalshModel,
          stage24RulingComponent]
        rw [rowReadout_twoRowDiagonal_eq]
        have hdot : dotProduct v.1 (T 0 + T 1) =
            dotProduct v.1 (T 0) + dotProduct v.1 (T 1) := by
          change dotFunctional v.1 (T 0 + T 1) = _
          rw [map_add]
          rfl
        rw [hdot, Grassmann.f2Sign_add]
        ring
      _ ≤ (tau + componentScale + componentScale) ^ 2 := hTotal
      _ = E ^ 2 := by simp [E]; ring
  have hE : 0 ≤ E := by simp [E]; positivity
  have hrhoNonneg : 0 ≤ rho := by simp [rho]; positivity
  exact exists_cross_hammingDistance_le_of_stage24TwoRowModel
    v.1 v.2 sigma g F beta gamma rho E hE hEOne hrhoNonneg hrho hbounded
      hbeta hgamma herror

end
end Grassmann.BilinearForms
