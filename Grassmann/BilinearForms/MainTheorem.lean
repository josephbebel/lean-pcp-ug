import Grassmann.BilinearForms.Phase.AffineRestriction
import Grassmann.BilinearForms.PhaseKernel.FixedWidthAssembly
import Grassmann.BilinearForms.RankTail
import Grassmann.BilinearForms.PhaseKernel.TwoRow

/-!
# Robust generalized-cross theorem

This file proves the main theorem of "Dimension-Free Stability of Boolean Degree One on Binary
Bilinear Forms Graphs": for fixed row width `p ≥ 1` and every `δ > 0` there is `η > 0`,
independent of the column width `q`, such that every sign function `g : F₂^{p×q} → {±1}` with
rank-at-least-two Fourier mass below `η` is within Hamming distance `δ` of an explicit generalized
cross (`robustGeneralizedCross`). The proof uses phase-kernel stability and strong induction on
row width. The exact classification follows from the robust theorem by finite Hamming separation
(`exactGeneralizedCross_of_highRankTail_eq_zero`).

## Proof outline

Docstrings throughout `Grassmann.BilinearForms` refer to the steps of the proof by the
following phase letters.

* Phase A: finite `F₂` linear algebra and probability.
* Phase B: finite Fourier analysis on matrix spaces and the high-rank Fourier tail.
* Phase C: generalized crosses (row sketches, column sketches, mixed crosses) and their basic
  properties.
* Phase D: exact ruling marginals, regrouping the rank-at-most-one Fourier projection by row
  rulings.
* Phase E: additive and multiplicative derivatives, the derivative cocycle, antisymmetry, and
  the exact flat phase identities.
* Phase F: the phase-polynomial library and dimension-free phase stability, giving compatible
  rounding of an approximately flat phase system.
* Phase G: restriction to affine families `T₀ + X Vᵀ` and identification of restricted phases
  at good basepoints.
* Phase H: highest derivatives (top tensors) and pure-power gluing.
* Phase I: the complete phase-kernel theorem: the simultaneous kernel of all ruling phases has
  codimension at most one.
* Phase J: incidence rigidity and integer lifting, showing that at most one ruling is active.
* Phase K: subgroup variance and fiber-product rounding to a generalized cross.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Every sign function on one-row matrices is exactly a pure row sketch. -/
theorem exists_rowSketch_eq_of_one_row {q : ℕ} (g : MatrixSpace 1 q → Sign) :
    ∃ G : Cross 1 q, ∀ T, G T = g T := by
  let u : Fin 1 → F2 := fun _ => 1
  let matrixOfRow : (Fin q → F2) → MatrixSpace 1 q := fun z _ j => z j
  let φ : (Fin q → F2) → Sign := fun z => g (matrixOfRow z)
  refine ⟨Cross.rowSketch u φ, ?_⟩
  intro T
  change g (matrixOfRow (rowReadout u T)) = g T
  congr 1
  funext i j
  fin_cases i
  simp [matrixOfRow, u, rowReadout_apply]

/-- The width-one base case of the robust generalized-cross theorem. -/
theorem robustGeneralizedCross_one (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (q : ℕ) (g : MatrixSpace 1 q → Sign),
        highRankTail (fun T => ((g T : Sign) : ℝ)) < η →
          ∃ G : Cross 1 q, hammingDistance g (fun T => G T) < δ := by
  refine ⟨1, by norm_num, ?_⟩
  intro q g _
  obtain ⟨G, hG⟩ := exists_rowSketch_eq_of_one_row g
  refine ⟨G, ?_⟩
  rw [show (fun T => G T) = g by
    funext T
    exact hG T]
  rw [hammingDistance_self]
  exact hδ

/-- With no columns the matrix space is a singleton, so every sign function is exactly a
constant row sketch. -/
theorem exists_cross_eq_of_zero_columns {p : ℕ} (g : MatrixSpace p 0 → Sign) :
    ∃ G : Cross p 0, ∀ T, G T = g T := by
  let phi : (Fin 0 → F2) → Sign := fun _ ↦ g 0
  let G : Cross p 0 := Cross.rowSketch 0 phi
  refine ⟨G, ?_⟩
  intro T
  change g 0 = g T
  exact congrArg g (Subsingleton.elim 0 T)

/-- The zero-column robust generalized-cross conclusion holds with no Fourier-tail
hypothesis and zero Hamming error. -/
theorem exists_cross_hammingDistance_zero_of_zero_columns
    {p : ℕ} (g : MatrixSpace p 0 → Sign) :
    ∃ G : Cross p 0, hammingDistance g (fun T ↦ G T) = 0 := by
  obtain ⟨G, hG⟩ := exists_cross_eq_of_zero_columns g
  refine ⟨G, ?_⟩
  rw [show (fun T ↦ G T) = g by
    funext T
    exact hG T]
  exact hammingDistance_self g

/-- With no rows the matrix space is a singleton, so every sign function is exactly a
constant column sketch. -/
theorem exists_cross_eq_of_zero_rows {q : ℕ} (g : MatrixSpace 0 q → Sign) :
    ∃ G : Cross 0 q, ∀ T, G T = g T := by
  let psi : (Fin 0 → F2) → Sign := fun _ ↦ g 0
  let G : Cross 0 q := Cross.columnSketch 0 psi
  refine ⟨G, ?_⟩
  intro T
  change g 0 = g T
  exact congrArg g (Subsingleton.elim 0 T)

/-- The zero-row robust generalized-cross conclusion has zero Hamming error. -/
theorem exists_cross_hammingDistance_zero_of_zero_rows
    {q : ℕ} (g : MatrixSpace 0 q → Sign) :
    ∃ G : Cross 0 q, hammingDistance g (fun T ↦ G T) = 0 := by
  obtain ⟨G, hG⟩ := exists_cross_eq_of_zero_rows g
  refine ⟨G, ?_⟩
  rw [show (fun T ↦ G T) = g by
    funext T
    exact hG T]
  exact hammingDistance_self g

/-- Strong-induction step for row widths `p ≥ 3`: if every width `1 ≤ width < p` admits a
threshold forcing Hamming distance below `phaseILocalCrossAccuracy (p - 2)` from a generalized
cross, then width `p` admits a threshold forcing distance below any `target > 0`.  The proof
combines compatible phase rounding (`exists_compatiblePhaseSystem_of_highRankTail_lt`) with
`exists_fixedWidthAnalyticErrors_of_lowerRobust`. -/
theorem robustGeneralizedCross_step_of_lower
    (p : ℕ) (hp : 3 ≤ p) (target : ℝ) (htarget : 0 < target)
    (hLower : ∀ width, 1 ≤ width → width < p →
      ∃ threshold : ℝ, 0 < threshold ∧
        ∀ (q : ℕ) (g : MatrixSpace width q → Sign),
          highRankTail (fun T ↦ ((g T : Sign) : ℝ)) < threshold →
            ∃ G : Cross width q,
              hammingDistance g (fun T ↦ G T) < phaseILocalCrossAccuracy (p - 2)) :
    ∃ threshold : ℝ, 0 < threshold ∧
      ∀ (q : ℕ) (g : MatrixSpace p q → Sign),
        highRankTail (fun T ↦ ((g T : Sign) : ℝ)) < threshold →
          ∃ G : Cross p q, hammingDistance g (fun T ↦ G T) < target := by
  have hLowerAll : ∀ width, width ≤ p - 1 →
      ∃ threshold : ℝ, 0 < threshold ∧
        ∀ (q : ℕ) (g : MatrixSpace width q → Sign),
          highRankTail (fun T ↦ ((g T : Sign) : ℝ)) < threshold →
            ∃ G : Cross width q,
              hammingDistance g (fun T ↦ G T) < phaseILocalCrossAccuracy (p - 2) := by
    intro width hwidth
    by_cases hzeroWidth : width = 0
    · subst width
      refine ⟨1, by norm_num, ?_⟩
      intro q g htail
      obtain ⟨G, hG⟩ := exists_cross_hammingDistance_zero_of_zero_rows g
      refine ⟨G, ?_⟩
      rw [hG]
      exact phaseILocalCrossAccuracy_pos (p - 2)
    · apply hLower width (by omega) (by omega)
  obtain ⟨rho, analyticError, hrho, hanalyticError, hanalytic⟩ :=
    exists_fixedWidthAnalyticErrors_of_lowerRobust p hp htarget hLowerAll
  obtain ⟨roundingThreshold, hroundingThreshold, hround⟩ :=
    exists_compatiblePhaseSystem_of_highRankTail_lt p (by omega) rho hrho
  let threshold := min analyticError roundingThreshold
  have hthreshold : 0 < threshold := by
    dsimp [threshold]
    positivity
  refine ⟨threshold, hthreshold, ?_⟩
  intro q g htail
  by_cases hqZero : q = 0
  · subst q
    obtain ⟨G, hG⟩ := exists_cross_hammingDistance_zero_of_zero_columns g
    refine ⟨G, ?_⟩
    rw [hG]
    exact htarget
  · have htailAnalytic : highRankTail (fun T ↦ (g T : ℝ)) < analyticError :=
      htail.trans_le (min_le_left _ _)
    have htailRounding : highRankTail (fun T ↦ (g T : ℝ)) < roundingThreshold :=
      htail.trans_le (min_le_right _ _)
    obtain ⟨Phi, hdegree, hclose, hzero, hcocycle, hflat, _hantisymmetry⟩ :=
      hround q g htailRounding
    exact hanalytic q (Nat.pos_of_ne_zero hqZero) g Phi htailAnalytic
      hdegree hzero hcocycle hflat hclose

/-- Robust generalized-cross theorem at row width two.  Compatible rounding has degree zero here,
and the exact flat equations force its complete phase kernel to have codimension at most one;
`exists_cross_of_completePhaseKernel_and_uniformError` then supplies the cross. -/
theorem robustGeneralizedCross_two (target : ℝ) (htarget : 0 < target) :
    ∃ threshold : ℝ, 0 < threshold ∧
      ∀ (q : ℕ) (g : MatrixSpace 2 q → Sign),
        highRankTail (fun T ↦ ((g T : Sign) : ℝ)) < threshold →
          ∃ G : Cross 2 q, hammingDistance g (fun T ↦ G T) < target := by
  obtain ⟨d, commonError, hd, hdHalf, hcommonError, hbudget, hfinal⟩ :=
    exists_phaseJKParameters 2 htarget
  let rho := commonError / 2
  have hrho : 0 < rho := by
    dsimp [rho]
    positivity
  have hrhoCommon : rho ≤ commonError := by
    dsimp [rho]
    linarith
  obtain ⟨roundingThreshold, hroundingThreshold, hround⟩ :=
    exists_compatiblePhaseSystem_of_highRankTail_lt 2 (by norm_num) rho hrho
  let threshold := min commonError roundingThreshold
  have hthreshold : 0 < threshold := by
    dsimp [threshold]
    positivity
  refine ⟨threshold, hthreshold, ?_⟩
  intro q g htail
  by_cases hqZero : q = 0
  · subst q
    obtain ⟨G, hG⟩ := exists_cross_hammingDistance_zero_of_zero_columns g
    refine ⟨G, ?_⟩
    rw [hG]
    exact htarget
  · have htailCommon : highRankTail (fun T ↦ (g T : ℝ)) < commonError :=
      htail.trans_le (min_le_left _ _)
    have htailRounding : highRankTail (fun T ↦ (g T : ℝ)) < roundingThreshold :=
      htail.trans_le (min_le_right _ _)
    obtain ⟨Phi, hdegree, hclose, hzero, hcocycle, hflat, _hantisymmetry⟩ :=
      hround q g htailRounding
    have hcodimension : Module.finrank F2
        ((Fin q → F2) ⧸ completePhaseKernel Phi hzero hcocycle) ≤ 1 :=
      finrank_quotient_completePhaseKernel_le_one_two_of_degree_zero_flat
        Phi hdegree hzero hcocycle hflat
    obtain ⟨G, hG⟩ := exists_cross_of_completePhaseKernel_and_uniformError
      (Nat.pos_of_ne_zero hqZero) g Phi twoRowFirst rho commonError d
        hrho.le hrhoCommon htailCommon.le hzero hcocycle hclose hcodimension
          hd.le hdHalf hbudget
    exact ⟨G, hG.trans_lt hfinal⟩

/--
Robust generalized-cross theorem (RGC).  For fixed positive row width `p`, sufficiently small
rank-at-least-two Fourier mass forces a sign function to be close to an explicit generalized
cross, with a threshold independent of the column width `q`.

The proof combines compatible phase-system rounding, affine-restriction identification,
incidence rigidity, the direct two-row constant-phase kernel argument, and strong induction
in `p`, following Phases E--K of the outline in the module docstring.
-/
theorem robustGeneralizedCross (p : ℕ) (hp : 1 ≤ p) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (q : ℕ) (g : MatrixSpace p q → Sign),
        highRankTail (fun T => ((g T : Sign) : ℝ)) < η →
          ∃ G : Cross p q, hammingDistance g (fun T => G T) < δ := by
  induction p using Nat.strong_induction_on generalizing δ with
  | ind p ih =>
      by_cases hpOne : p = 1
      · subst p
        exact robustGeneralizedCross_one δ hδ
      · by_cases hpTwo : p = 2
        · subst p
          exact robustGeneralizedCross_two δ hδ
        · have hpThree : 3 ≤ p := by omega
          apply robustGeneralizedCross_step_of_lower p hpThree δ hδ
          intro width hwidth hwidthp
          exact ih width hwidthp hwidth (phaseILocalCrossAccuracy (p - 2))
            (phaseILocalCrossAccuracy_pos (p - 2))

/-- Exact classification: for `p ≥ 1`, a sign function with zero high-rank Fourier tail is a
generalized cross.  This is the zero-tail case of `robustGeneralizedCross`, applied with
`δ = 1 / |F₂^{p×q}|`. -/
theorem exactGeneralizedCross_of_highRankTail_eq_zero (p : ℕ) (hp : 1 ≤ p) (q : ℕ)
    (g : MatrixSpace p q → Sign)
    (htail : highRankTail (fun T => ((g T : Sign) : ℝ)) = 0) :
    IsGeneralizedCross g := by
  let δ : ℝ := (Fintype.card (MatrixSpace p q) : ℝ)⁻¹
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  rcases robustGeneralizedCross p hp δ hδ with ⟨η, hη, hrobust⟩
  have hsmallTail : highRankTail (fun T => ((g T : Sign) : ℝ)) < η := by
    rw [htail]
    exact hη
  rcases hrobust q g hsmallTail with ⟨G, hdist⟩
  refine ⟨G, ?_⟩
  have heq : g = fun T => G T := by
    apply eq_of_hammingDistance_lt_inv_card
    exact hdist
  intro T
  exact congrFun heq T

end
end Grassmann.BilinearForms
