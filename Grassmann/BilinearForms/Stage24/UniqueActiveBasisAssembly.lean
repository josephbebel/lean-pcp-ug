import Grassmann.BilinearForms.Stage24.BasisRealization

/-!
# The unique-active case in ordered basis coordinates

This file treats the case of the two-row argument (the proof of the row-width-two stability
theorem `exists_cross_hammingDistance_le_stage24`) in which one ruling component of a sign
function `g : F₂^{2×q} → {±1}` is active and the other two are inactive on `ker v`. The argument
does not depend on which ruling is active: in an ordered basis of `F₂²` formed by the active
ruling and a second ruling (`companion`), the third ruling is their sum.
`exists_cross_hammingDistance_le_of_basisActive` proves the bound for any such basis, and the
cases where the second-row or the diagonal ruling is active are instances of it.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- If the third ruling reads the sum of the active and companion readouts and `σ` has Walsh sign
`sign β · sign γ`, the model `stage24BasisTwoRowModel` at `T` is `F x + β (-1)^{v ⬝ y} +
γ (-1)^{v ⬝ (x+y)}`, where `x` and `y` are the active and companion readouts of `T`. -/
theorem stage24BasisTwoRowModel_eq_active_add_twoWalsh {q : ℕ}
    (active companion third : NonzeroVector 2)
    (hthird : ∀ T : MatrixSpace 2 q,
      rowReadout third.1 T = rowReadout active.1 T + rowReadout companion.1 T)
    (v : Fin q → F2) (sigma : F2) (F : (Fin q → F2) → ℝ)
    (beta gamma : ℝ)
    (hsigma : Grassmann.f2Sign sigma =
      ((roundSign beta : Sign) : ℝ) * ((roundSign gamma : Sign) : ℝ))
    (T : MatrixSpace 2 q) :
    stage24BasisTwoRowModel active companion v sigma F beta gamma T =
      F (rowReadout active.1 T) +
        beta * Grassmann.f2Sign
          (dotProduct v (rowReadout companion.1 T)) +
        gamma * Grassmann.f2Sign
          (dotProduct v (rowReadout third.1 T)) := by
  have hdotThird : dotProduct v (rowReadout third.1 T) =
      dotProduct v (rowReadout active.1 T) +
        dotProduct v (rowReadout companion.1 T) := by
    rw [hthird T]
    change dotFunctional v
      (rowReadout active.1 T + rowReadout companion.1 T) = _
    rw [map_add]
    rfl
  by_cases hreinforce : dotProduct v (rowReadout active.1 T) = sigma
  · rw [stage24BasisTwoRowModel, stage24CrossModel, ite_eq_left hreinforce]
    simp only [f2SignSign_coe, stage24ReinforcementCoefficient]
    rw [hdotThird, Grassmann.f2Sign_add, hreinforce, hsigma]
    ring
  · have hbit : dotProduct v (rowReadout active.1 T) = sigma + 1 := by
      rw [f2_eq_add_one_iff_ne]
      exact hreinforce
    rw [stage24BasisTwoRowModel, stage24CrossModel, ite_eq_right hreinforce]
    simp only [f2SignSign_coe, stage24CancellationCoefficient]
    rw [hdotThird, Grassmann.f2Sign_add, hbit,
      Grassmann.f2Sign_add, hsigma,
      Grassmann.f2Sign_one]
    ring

/-- The unique-active case in an ordered basis `(active, companion)` of `F₂²`, with
`third = active + companion`. Suppose the high-rank tail of `g` is at most `τ²`, the companion
and third ruling components have derivative energy at most `4κ` in every direction of `ker v`,
every ruling component satisfies the odd-direction sign estimate `110η²`, and
`τ + 2√(2κ) ≤ 1`, `√110 η + 2√(2κ) ≤ 1/4`. Then some generalized cross is within Hamming
distance `8(τ + 2√(2κ)) + √110 η + 2√(2κ)` of `g`.

Each inactive component is replaced by an affine Walsh model with pinned gap
(`exists_pinnedAffineWalshModel_of_inactive`); together with the tail this approximates `g` by
the ordered-basis model within mean square `(τ + 2√(2κ))²`, and
`exists_cross_hammingDistance_le_of_stage24BasisTwoRowModel` rounds it. -/
theorem exists_cross_hammingDistance_le_of_basisActive
    {q : ℕ} (g : MatrixSpace 2 q → Sign)
    (active companion third : NonzeroVector 2)
    (rowPairEquiv : MatrixSpace 2 q ≃
      ((Fin q → F2) × (Fin q → F2)))
    (hfirst : ∀ T, (rowPairEquiv T).1 = rowReadout active.1 T)
    (hsecond : ∀ T, (rowPairEquiv T).2 = rowReadout companion.1 T)
    (hthird : ∀ T : MatrixSpace 2 q, rowReadout third.1 T =
      rowReadout active.1 T + rowReadout companion.1 T)
    (henumerate : ∀ H : NonzeroVector 2 → ℝ,
      H active + H companion + H third =
        H twoRowFirst + H twoRowSecond + H twoRowDiagonal)
    (v : NonzeroVector q) (kappa eta tau : ℝ)
    (hkappa : 0 ≤ kappa) (heta : 0 ≤ eta) (htau : 0 ≤ tau)
    (htail : highRankTail (fun T ↦ (g T : ℝ)) ≤ tau ^ 2)
    (hinactiveCompanion : ∀ t : DotKernel v.1,
      additiveDerivativeEnergy (stage24RulingComponent g companion) t.1 ≤
        4 * kappa)
    (hinactiveThird : ∀ t : DotKernel v.1,
      additiveDerivativeEnergy (stage24RulingComponent g third) t.1 ≤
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
  obtain ⟨aCompanion, beta, hCompanion, hCompanionPinned⟩ :=
    exists_pinnedAffineWalshModel_of_inactive v
      (stage24RulingComponent g companion) kappa eta heta
      hinactiveCompanion (fun t ht ↦ hodd t ht companion)
  obtain ⟨haCompanion, hbeta⟩ := hCompanionPinned
  obtain ⟨aThird, gamma, hThird, hThirdPinned⟩ :=
    exists_pinnedAffineWalshModel_of_inactive v
      (stage24RulingComponent g third) kappa eta heta
      hinactiveThird (fun t ht ↦ hodd t ht third)
  obtain ⟨haThird, hgamma⟩ := hThirdPinned
  have haCompanionZero : aCompanion = 0 := by
    rw [haCompanion]
    exact avg_rowRulingMarginal_eq_zero f companion
  have haThirdZero : aThird = 0 := by
    rw [haThird]
    exact avg_rowRulingMarginal_eq_zero f third
  let F : (Fin q → F2) → ℝ := fun x ↦
    Probability.avg f + stage24RulingComponent g active x + aCompanion + aThird
  let sigma := stage24ReinforcementBit beta gamma
  have hsigma : Grassmann.f2Sign sigma =
      ((roundSign beta : Sign) : ℝ) * ((roundSign gamma : Sign) : ℝ) :=
    f2Sign_stage24ReinforcementBit beta gamma
  have hbounded : ∀ x, |F x| ≤ 7 := by
    intro x
    have hglobal := avg_signFunction_bounds g
    have hglobalAbs : |Probability.avg f| ≤ 1 := abs_le.mpr hglobal
    have hactive := abs_rowRulingMarginal_le_two g active x
    rw [show F x = Probability.avg f + stage24RulingComponent g active x by
      simp [F, haCompanionZero, haThirdZero]]
    calc
      |Probability.avg f + stage24RulingComponent g active x| ≤
          |Probability.avg f| + |stage24RulingComponent g active x| := abs_add_le _ _
      _ ≤ 1 + 2 := add_le_add hglobalAbs hactive
      _ ≤ 7 := by norm_num
  let tailError : MatrixSpace 2 q → ℝ := fun T ↦
    f T -
      (Probability.avg f +
        stage24RulingComponent g twoRowFirst (rowReadout twoRowFirst.1 T) +
        stage24RulingComponent g twoRowSecond (rowReadout twoRowSecond.1 T) +
        stage24RulingComponent g twoRowDiagonal (rowReadout twoRowDiagonal.1 T))
  let companionError : MatrixSpace 2 q → ℝ := fun T ↦
    stage24RulingComponent g companion (rowReadout companion.1 T) -
      affineWalshModel aCompanion beta v.1 (rowReadout companion.1 T)
  let thirdError : MatrixSpace 2 q → ℝ := fun T ↦
    stage24RulingComponent g third (rowReadout third.1 T) -
      affineWalshModel aThird gamma v.1 (rowReadout third.1 T)
  have hscale : 0 ≤ componentScale := Real.sqrt_nonneg _
  have hscaleSq : componentScale ^ 2 = 2 * kappa := by
    exact Real.sq_sqrt (mul_nonneg (by norm_num) hkappa)
  have hTailError : Probability.avg (fun T ↦ tailError T ^ 2) ≤ tau ^ 2 := by
    rw [show Probability.avg (fun T ↦ tailError T ^ 2) = highRankTail f by
      exact avg_sq_sub_twoRow_threeRulingModel_eq_highRankTail f]
    exact htail
  have hCompanionError : Probability.avg (fun T ↦ companionError T ^ 2) ≤
      componentScale ^ 2 := by
    rw [show Probability.avg (fun T ↦ companionError T ^ 2) =
        Probability.avg (fun x ↦ (stage24RulingComponent g companion x -
          affineWalshModel aCompanion beta v.1 x) ^ 2) by
      simpa only [companionError] using
        (avg_comp_rowReadout companion (fun x ↦
          (stage24RulingComponent g companion x -
            affineWalshModel aCompanion beta v.1 x) ^ 2))]
    rw [hscaleSq]
    exact hCompanion
  have hThirdError : Probability.avg (fun T ↦ thirdError T ^ 2) ≤ componentScale ^ 2 := by
    rw [show Probability.avg (fun T ↦ thirdError T ^ 2) =
        Probability.avg (fun x ↦ (stage24RulingComponent g third x -
          affineWalshModel aThird gamma v.1 x) ^ 2) by
      simpa only [thirdError] using
        (avg_comp_rowReadout third (fun x ↦
          (stage24RulingComponent g third x -
            affineWalshModel aThird gamma v.1 x) ^ 2))]
    rw [hscaleSq]
    exact hThird
  have hTotal := Probability.avg_sq_add_add_le_sq_add_add_bounds
    tailError companionError thirdError tau componentScale componentScale
    htau hscale hscale hTailError hCompanionError hThirdError
  have herror : Probability.avg (fun T ↦
      ((g T : ℝ) -
        stage24BasisTwoRowModel active companion v.1 sigma F beta gamma T) ^ 2) ≤
        E ^ 2 := by
    calc
      Probability.avg (fun T ↦
          ((g T : ℝ) -
            stage24BasisTwoRowModel active companion v.1 sigma F beta gamma T) ^ 2) =
          Probability.avg (fun T ↦ (tailError T + companionError T + thirdError T) ^ 2) := by
        apply congrArg Probability.avg
        funext T
        rw [stage24BasisTwoRowModel_eq_active_add_twoWalsh
          active companion third hthird v.1 sigma F beta gamma hsigma T]
        simp only [F, tailError, companionError, thirdError, f, affineWalshModel,
          stage24RulingComponent]
        have hsum := henumerate
          (fun r ↦ rowRulingMarginal (fun S ↦ (g S : ℝ)) r (rowReadout r.1 T))
        have hlow :
            Probability.avg (fun S ↦ (g S : ℝ)) +
                rowRulingMarginal (fun S ↦ (g S : ℝ)) twoRowFirst
                  (rowReadout twoRowFirst.1 T) +
                rowRulingMarginal (fun S ↦ (g S : ℝ)) twoRowSecond
                  (rowReadout twoRowSecond.1 T) +
                rowRulingMarginal (fun S ↦ (g S : ℝ)) twoRowDiagonal
                  (rowReadout twoRowDiagonal.1 T) =
              Probability.avg (fun S ↦ (g S : ℝ)) +
                rowRulingMarginal (fun S ↦ (g S : ℝ)) active
                  (rowReadout active.1 T) +
                rowRulingMarginal (fun S ↦ (g S : ℝ)) companion
                  (rowReadout companion.1 T) +
                rowRulingMarginal (fun S ↦ (g S : ℝ)) third
                  (rowReadout third.1 T) := by
          linarith
        rw [hlow]
        rw [hthird T]
        have hdot : dotProduct v.1
            (rowReadout active.1 T + rowReadout companion.1 T) =
            dotProduct v.1 (rowReadout active.1 T) +
              dotProduct v.1 (rowReadout companion.1 T) := by
          change dotFunctional v.1
            (rowReadout active.1 T + rowReadout companion.1 T) = _
          rw [map_add]
          rfl
        rw [hdot, Grassmann.f2Sign_add]
        ring
      _ ≤ (tau + componentScale + componentScale) ^ 2 := hTotal
      _ = E ^ 2 := by simp [E]; ring
  have hE : 0 ≤ E := by simp [E]; positivity
  have hrhoNonneg : 0 ≤ rho := by simp [rho]; positivity
  exact exists_cross_hammingDistance_le_of_stage24BasisTwoRowModel
    active companion rowPairEquiv hfirst hsecond v.1 v.2 sigma g F beta gamma
      rho E hE hEOne hrhoNonneg hrho hbounded hbeta hgamma herror

/-- The unique-active case with the second-row ruling active: if the first-row and diagonal
components are inactive on `ker v`, the conclusion of
`exists_cross_hammingDistance_le_of_basisActive` holds. -/
theorem exists_cross_hammingDistance_le_of_secondActive
    {q : ℕ} (g : MatrixSpace 2 q → Sign) (v : NonzeroVector q)
    (kappa eta tau : ℝ) (hkappa : 0 ≤ kappa) (heta : 0 ≤ eta)
    (htau : 0 ≤ tau)
    (htail : highRankTail (fun T ↦ (g T : ℝ)) ≤ tau ^ 2)
    (hinactiveFirst : ∀ t : DotKernel v.1,
      additiveDerivativeEnergy (stage24RulingComponent g twoRowFirst) t.1 ≤ 4 * kappa)
    (hinactiveDiagonal : ∀ t : DotKernel v.1,
      additiveDerivativeEnergy (stage24RulingComponent g twoRowDiagonal) t.1 ≤ 4 * kappa)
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
  apply exists_cross_hammingDistance_le_of_basisActive g twoRowSecond
    twoRowFirst twoRowDiagonal (twoRowSecondFirstEquiv q)
  · exact twoRowSecondFirstEquiv_apply_first
  · exact twoRowSecondFirstEquiv_apply_second
  · intro T
    rw [rowReadout_twoRowDiagonal_eq, rowReadout_twoRowFirst_eq,
      rowReadout_twoRowSecond_eq]
    exact add_comm _ _
  · intro H
    ring
  · exact hkappa
  · exact heta
  · exact htau
  · exact htail
  · exact hinactiveFirst
  · exact hinactiveDiagonal
  · exact hodd
  · exact hEOne
  · exact hrho

/-- The unique-active case with the diagonal ruling active: if the first-row and second-row
components are inactive on `ker v`, the conclusion of
`exists_cross_hammingDistance_le_of_basisActive` holds. -/
theorem exists_cross_hammingDistance_le_of_diagonalActive
    {q : ℕ} (g : MatrixSpace 2 q → Sign) (v : NonzeroVector q)
    (kappa eta tau : ℝ) (hkappa : 0 ≤ kappa) (heta : 0 ≤ eta)
    (htau : 0 ≤ tau)
    (htail : highRankTail (fun T ↦ (g T : ℝ)) ≤ tau ^ 2)
    (hinactiveFirst : ∀ t : DotKernel v.1,
      additiveDerivativeEnergy (stage24RulingComponent g twoRowFirst) t.1 ≤ 4 * kappa)
    (hinactiveSecond : ∀ t : DotKernel v.1,
      additiveDerivativeEnergy (stage24RulingComponent g twoRowSecond) t.1 ≤ 4 * kappa)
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
  apply exists_cross_hammingDistance_le_of_basisActive g twoRowDiagonal
    twoRowFirst twoRowSecond (twoRowDiagonalFirstEquiv q)
  · exact twoRowDiagonalFirstEquiv_apply_first
  · exact twoRowDiagonalFirstEquiv_apply_second
  · intro T
    rw [rowReadout_twoRowDiagonal_eq, rowReadout_twoRowFirst_eq,
      rowReadout_twoRowSecond_eq]
    funext j
    change T 1 j = T 0 j + T 1 j + T 0 j
    rw [show T 0 j + T 1 j + T 0 j = T 0 j + T 0 j + T 1 j by abel]
    rw [f2_add_self, zero_add]
  · intro H
    ring
  · exact hkappa
  · exact heta
  · exact htau
  · exact htail
  · exact hinactiveFirst
  · exact hinactiveSecond
  · exact hodd
  · exact hEOne
  · exact hrho

end
end Grassmann.BilinearForms
