import Grassmann.BilinearForms.Stage24.AllInactiveAssembly

/-!
# The zero-phase case of the two-row argument

When the phase character is `v = 0`, its kernel is all of `F₂^q`, so every inactive ruling
component of `g : F₂^{2×q} → {±1}` has small derivative energy in every direction and is
therefore close to its global average. Keeping the one possibly active component and replacing the
other two by their averages gives a model depending on one row readout
(`stage24ZeroPhaseRowModel`), which rounds to a row-sketch cross
(`exists_rowSketch_hammingDistance_le_of_zeroPhase`). The two-row argument is the proof of the
row-width-two stability theorem `exists_cross_hammingDistance_le_stage24`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

open scoped BigOperators

/-- Averaging over the whole additive group gives the global average. -/
theorem subgroupAverage_top_eq_avg {G : Type*} [AddCommGroup G] [Fintype G]
    (F : G → ℝ) (x : G) :
    subgroupAverage (⊤ : AddSubgroup G) F x = Probability.avg F := by
  unfold subgroupAverage
  calc
    Probability.avg (fun t : (⊤ : AddSubgroup G) ↦ F (x + t.1)) =
        Probability.avg (fun t : G ↦ F (x + t)) := by
      exact Probability.avg_equiv AddSubgroup.topEquiv.toEquiv (fun t : G ↦ F (x + t))
    _ = Probability.avg (fun t : G ↦ F (t + x)) := by
      apply congrArg Probability.avg
      funext t
      rw [add_comm]
    _ = Probability.avg F := avg_add_right x F

/-- The half-variance inequality over the whole group: if `F` has derivative energy at most `4κ`
in every direction, then `avg ((F - avg F)²) ≤ 2κ`. -/
theorem avg_sq_sub_avg_le_of_inactive {q : ℕ} (F : (Fin q → F2) → ℝ)
    (kappa : ℝ)
    (hinactive : ∀ t : Fin q → F2, additiveDerivativeEnergy F t ≤ 4 * kappa) :
    Probability.avg (fun x ↦ (F x - Probability.avg F) ^ 2) ≤ 2 * kappa := by
  have hderivative : Probability.avg (fun t : (⊤ : AddSubgroup (Fin q → F2)) ↦
      Probability.avg (fun x ↦ (F (x + t.1) - F x) ^ 2)) ≤ 4 * kappa := by
    calc
      Probability.avg (fun t : (⊤ : AddSubgroup (Fin q → F2)) ↦
          Probability.avg (fun x ↦ (F (x + t.1) - F x) ^ 2)) ≤
          Probability.avg (fun _t : (⊤ : AddSubgroup (Fin q → F2)) ↦ 4 * kappa) := by
        apply Probability.avg_le_avg
        intro t
        exact hinactive t.1
      _ = 4 * kappa := Probability.avg_const _
  have hvariance := avg_sq_sub_subgroupAverage_le
    (⊤ : AddSubgroup (Fin q → F2)) F (4 * kappa) hderivative
  rw [show subgroupAverage (⊤ : AddSubgroup (Fin q → F2)) F =
      fun _ ↦ Probability.avg F by
    funext x
    exact subgroupAverage_top_eq_avg F x] at hvariance
  nlinarith

/-- The zero-phase row model keeps one ruling component and replaces the other
two by their global averages. -/
def stage24ZeroPhaseRowModel {q : ℕ} (g : MatrixSpace 2 q → Sign)
    (active : NonzeroVector 2) (z : Fin q → F2) : ℝ :=
  if active = twoRowFirst then
    Probability.avg (fun T ↦ (g T : ℝ)) + stage24RulingComponent g twoRowFirst z +
      Probability.avg (stage24RulingComponent g twoRowSecond) +
      Probability.avg (stage24RulingComponent g twoRowDiagonal)
  else if active = twoRowSecond then
    Probability.avg (fun T ↦ (g T : ℝ)) + stage24RulingComponent g twoRowSecond z +
      Probability.avg (stage24RulingComponent g twoRowFirst) +
      Probability.avg (stage24RulingComponent g twoRowDiagonal)
  else
    Probability.avg (fun T ↦ (g T : ℝ)) + stage24RulingComponent g twoRowDiagonal z +
      Probability.avg (stage24RulingComponent g twoRowFirst) +
      Probability.avg (stage24RulingComponent g twoRowSecond)

/-- The zero-phase case. If the high-rank tail of `g` is at most `τ²` and every ruling
component other than `active` has derivative energy at most `4κ` in every direction, then some
generalized cross is within Hamming distance `(τ + 2√(2κ))²` of `g`. The proof rounds
`stage24ZeroPhaseRowModel` to a row sketch along `active`. -/
theorem exists_rowSketch_hammingDistance_le_of_zeroPhase
    {q : ℕ} (g : MatrixSpace 2 q → Sign) (active : NonzeroVector 2)
    (kappa tau : ℝ) (hkappa : 0 ≤ kappa) (htau : 0 ≤ tau)
    (htail : highRankTail (fun T ↦ (g T : ℝ)) ≤ tau ^ 2)
    (hinactive : ∀ r : NonzeroVector 2, r ≠ active → ∀ t : Fin q → F2,
      additiveDerivativeEnergy (stage24RulingComponent g r) t ≤ 4 * kappa) :
    ∃ G : Cross 2 q,
      hammingDistance g (fun T ↦ G T) ≤
        (tau + 2 * Real.sqrt (2 * kappa)) ^ 2 := by
  let f : MatrixSpace 2 q → ℝ := fun T ↦ (g T : ℝ)
  let Q := stage24ZeroPhaseRowModel g active
  let tailError : MatrixSpace 2 q → ℝ := fun T ↦
    f T -
      (Probability.avg f +
        stage24RulingComponent g twoRowFirst (rowReadout twoRowFirst.1 T) +
        stage24RulingComponent g twoRowSecond (rowReadout twoRowSecond.1 T) +
        stage24RulingComponent g twoRowDiagonal (rowReadout twoRowDiagonal.1 T))
  let componentScale := Real.sqrt (2 * kappa)
  have hscale : 0 ≤ componentScale := Real.sqrt_nonneg _
  have hscaleSq : componentScale ^ 2 = 2 * kappa := by
    exact Real.sq_sqrt (mul_nonneg (by norm_num) hkappa)
  have hTailError : Probability.avg (fun T ↦ tailError T ^ 2) ≤ tau ^ 2 := by
    rw [show Probability.avg (fun T ↦ tailError T ^ 2) = highRankTail f by
      exact avg_sq_sub_twoRow_threeRulingModel_eq_highRankTail f]
    exact htail
  rcases twoRow_nonzeroVector_classification active with hactive | hactive | hactive
  · subst active
    have hSecond := avg_sq_sub_avg_le_of_inactive
      (stage24RulingComponent g twoRowSecond) kappa
      (hinactive twoRowSecond (by decide))
    have hDiagonal := avg_sq_sub_avg_le_of_inactive
      (stage24RulingComponent g twoRowDiagonal) kappa
      (hinactive twoRowDiagonal (by decide))
    let secondError : MatrixSpace 2 q → ℝ := fun T ↦
      stage24RulingComponent g twoRowSecond (rowReadout twoRowSecond.1 T) -
        Probability.avg (stage24RulingComponent g twoRowSecond)
    let diagonalError : MatrixSpace 2 q → ℝ := fun T ↦
      stage24RulingComponent g twoRowDiagonal (rowReadout twoRowDiagonal.1 T) -
        Probability.avg (stage24RulingComponent g twoRowDiagonal)
    have hSecondError : Probability.avg (fun T ↦ secondError T ^ 2) ≤ componentScale ^ 2 := by
      rw [show Probability.avg (fun T ↦ secondError T ^ 2) =
          Probability.avg (fun x ↦ (stage24RulingComponent g twoRowSecond x -
            Probability.avg (stage24RulingComponent g twoRowSecond)) ^ 2) by
        simpa only [secondError] using
          (avg_comp_rowReadout twoRowSecond (fun x ↦
            (stage24RulingComponent g twoRowSecond x -
              Probability.avg (stage24RulingComponent g twoRowSecond)) ^ 2))]
      rw [hscaleSq]
      exact hSecond
    have hDiagonalError : Probability.avg (fun T ↦ diagonalError T ^ 2) ≤
        componentScale ^ 2 := by
      rw [show Probability.avg (fun T ↦ diagonalError T ^ 2) =
          Probability.avg (fun x ↦ (stage24RulingComponent g twoRowDiagonal x -
            Probability.avg (stage24RulingComponent g twoRowDiagonal)) ^ 2) by
        simpa only [diagonalError] using
          (avg_comp_rowReadout twoRowDiagonal (fun x ↦
            (stage24RulingComponent g twoRowDiagonal x -
              Probability.avg (stage24RulingComponent g twoRowDiagonal)) ^ 2))]
      rw [hscaleSq]
      exact hDiagonal
    have hTotal := Probability.avg_sq_add_add_le_sq_add_add_bounds
      tailError secondError diagonalError tau componentScale componentScale
      htau hscale hscale hTailError hSecondError hDiagonalError
    have herror : Probability.avg (fun T ↦
        ((g T : ℝ) - Q (rowReadout twoRowFirst.1 T)) ^ 2) ≤
        (tau + 2 * componentScale) ^ 2 := by
      calc
        Probability.avg (fun T ↦ ((g T : ℝ) - Q (rowReadout twoRowFirst.1 T)) ^ 2) =
            Probability.avg (fun T ↦ (tailError T + secondError T + diagonalError T) ^ 2) := by
          apply congrArg Probability.avg
          funext T
          simp only [Q, stage24ZeroPhaseRowModel, ite_eq_left, tailError, secondError,
            diagonalError, f, stage24RulingComponent]
          ring
        _ ≤ (tau + componentScale + componentScale) ^ 2 := hTotal
        _ = (tau + 2 * componentScale) ^ 2 := by ring
    exact stage24_exists_rowSketch_hammingDistance_le_of_avg_sq
      g twoRowFirst.1 Q ((tau + 2 * componentScale) ^ 2) herror
  · subst active
    have hFirst := avg_sq_sub_avg_le_of_inactive
      (stage24RulingComponent g twoRowFirst) kappa
      (hinactive twoRowFirst (by decide))
    have hDiagonal := avg_sq_sub_avg_le_of_inactive
      (stage24RulingComponent g twoRowDiagonal) kappa
      (hinactive twoRowDiagonal (by decide))
    let firstError : MatrixSpace 2 q → ℝ := fun T ↦
      stage24RulingComponent g twoRowFirst (rowReadout twoRowFirst.1 T) -
        Probability.avg (stage24RulingComponent g twoRowFirst)
    let diagonalError : MatrixSpace 2 q → ℝ := fun T ↦
      stage24RulingComponent g twoRowDiagonal (rowReadout twoRowDiagonal.1 T) -
        Probability.avg (stage24RulingComponent g twoRowDiagonal)
    have hFirstError : Probability.avg (fun T ↦ firstError T ^ 2) ≤ componentScale ^ 2 := by
      rw [show Probability.avg (fun T ↦ firstError T ^ 2) =
          Probability.avg (fun x ↦ (stage24RulingComponent g twoRowFirst x -
            Probability.avg (stage24RulingComponent g twoRowFirst)) ^ 2) by
        simpa only [firstError] using
          (avg_comp_rowReadout twoRowFirst (fun x ↦
            (stage24RulingComponent g twoRowFirst x -
              Probability.avg (stage24RulingComponent g twoRowFirst)) ^ 2))]
      rw [hscaleSq]
      exact hFirst
    have hDiagonalError : Probability.avg (fun T ↦ diagonalError T ^ 2) ≤
        componentScale ^ 2 := by
      rw [show Probability.avg (fun T ↦ diagonalError T ^ 2) =
          Probability.avg (fun x ↦ (stage24RulingComponent g twoRowDiagonal x -
            Probability.avg (stage24RulingComponent g twoRowDiagonal)) ^ 2) by
        simpa only [diagonalError] using
          (avg_comp_rowReadout twoRowDiagonal (fun x ↦
            (stage24RulingComponent g twoRowDiagonal x -
              Probability.avg (stage24RulingComponent g twoRowDiagonal)) ^ 2))]
      rw [hscaleSq]
      exact hDiagonal
    have hTotal := Probability.avg_sq_add_add_le_sq_add_add_bounds
      tailError firstError diagonalError tau componentScale componentScale
      htau hscale hscale hTailError hFirstError hDiagonalError
    have herror : Probability.avg (fun T ↦
        ((g T : ℝ) - Q (rowReadout twoRowSecond.1 T)) ^ 2) ≤
        (tau + 2 * componentScale) ^ 2 := by
      have hSecondFirst : twoRowSecond ≠ twoRowFirst := by decide
      calc
        Probability.avg (fun T ↦ ((g T : ℝ) - Q (rowReadout twoRowSecond.1 T)) ^ 2) =
            Probability.avg (fun T ↦ (tailError T + firstError T + diagonalError T) ^ 2) := by
          apply congrArg Probability.avg
          funext T
          simp only [Q, stage24ZeroPhaseRowModel, ite_eq_right hSecondFirst, ite_eq_left,
            tailError, firstError, diagonalError, f, stage24RulingComponent]
          ring
        _ ≤ (tau + componentScale + componentScale) ^ 2 := hTotal
        _ = (tau + 2 * componentScale) ^ 2 := by ring
    exact stage24_exists_rowSketch_hammingDistance_le_of_avg_sq
      g twoRowSecond.1 Q ((tau + 2 * componentScale) ^ 2) herror
  · subst active
    have hFirst := avg_sq_sub_avg_le_of_inactive
      (stage24RulingComponent g twoRowFirst) kappa
      (hinactive twoRowFirst (by decide))
    have hSecond := avg_sq_sub_avg_le_of_inactive
      (stage24RulingComponent g twoRowSecond) kappa
      (hinactive twoRowSecond (by decide))
    let firstError : MatrixSpace 2 q → ℝ := fun T ↦
      stage24RulingComponent g twoRowFirst (rowReadout twoRowFirst.1 T) -
        Probability.avg (stage24RulingComponent g twoRowFirst)
    let secondError : MatrixSpace 2 q → ℝ := fun T ↦
      stage24RulingComponent g twoRowSecond (rowReadout twoRowSecond.1 T) -
        Probability.avg (stage24RulingComponent g twoRowSecond)
    have hFirstError : Probability.avg (fun T ↦ firstError T ^ 2) ≤ componentScale ^ 2 := by
      rw [show Probability.avg (fun T ↦ firstError T ^ 2) =
          Probability.avg (fun x ↦ (stage24RulingComponent g twoRowFirst x -
            Probability.avg (stage24RulingComponent g twoRowFirst)) ^ 2) by
        simpa only [firstError] using
          (avg_comp_rowReadout twoRowFirst (fun x ↦
            (stage24RulingComponent g twoRowFirst x -
              Probability.avg (stage24RulingComponent g twoRowFirst)) ^ 2))]
      rw [hscaleSq]
      exact hFirst
    have hSecondError : Probability.avg (fun T ↦ secondError T ^ 2) ≤ componentScale ^ 2 := by
      rw [show Probability.avg (fun T ↦ secondError T ^ 2) =
          Probability.avg (fun x ↦ (stage24RulingComponent g twoRowSecond x -
            Probability.avg (stage24RulingComponent g twoRowSecond)) ^ 2) by
        simpa only [secondError] using
          (avg_comp_rowReadout twoRowSecond (fun x ↦
            (stage24RulingComponent g twoRowSecond x -
              Probability.avg (stage24RulingComponent g twoRowSecond)) ^ 2))]
      rw [hscaleSq]
      exact hSecond
    have hTotal := Probability.avg_sq_add_add_le_sq_add_add_bounds
      tailError firstError secondError tau componentScale componentScale
      htau hscale hscale hTailError hFirstError hSecondError
    have herror : Probability.avg (fun T ↦
        ((g T : ℝ) - Q (rowReadout twoRowDiagonal.1 T)) ^ 2) ≤
        (tau + 2 * componentScale) ^ 2 := by
      have hDiagonalFirst : twoRowDiagonal ≠ twoRowFirst := by decide
      have hDiagonalSecond : twoRowDiagonal ≠ twoRowSecond := by decide
      calc
        Probability.avg (fun T ↦ ((g T : ℝ) - Q (rowReadout twoRowDiagonal.1 T)) ^ 2) =
            Probability.avg (fun T ↦ (tailError T + firstError T + secondError T) ^ 2) := by
          apply congrArg Probability.avg
          funext T
          simp only [Q, stage24ZeroPhaseRowModel, ite_eq_right hDiagonalFirst,
            ite_eq_right hDiagonalSecond, tailError, firstError, secondError, f,
            stage24RulingComponent]
          ring
        _ ≤ (tau + componentScale + componentScale) ^ 2 := hTotal
        _ = (tau + 2 * componentScale) ^ 2 := by ring
    exact stage24_exists_rowSketch_hammingDistance_le_of_avg_sq
      g twoRowDiagonal.1 Q ((tau + 2 * componentScale) ^ 2) herror

end
end Grassmann.BilinearForms
