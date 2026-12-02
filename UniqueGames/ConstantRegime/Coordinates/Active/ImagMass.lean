import UniqueGames.LongCodeMOO.Coordinates.Active.CorrectedMass

/-!
# UniqueGames.ConstantRegime.Coordinates.Active.ImagMass

Exact local quadratic-gap identities for the corrected active mass.

On a neg-invariant paper-coordinate slice, the Parseval identity shows that the historical
paper-coordinate quadratic approximation misses exactly the imaginary part of the active complex
label mass.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

def longCodePaperCoordinateActiveLabelImSqMass
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℝ :=
  ∑ a : LongCodePaperGaussianLabel q,
    (Complex.im
      (longCodePaperCoordinateGaussianLabelCoeffC
        (q := q) (R := R) γ d k h a x z)) ^ (2 : ℕ)

lemma longCodePaperCoordinateActiveLabelImSqMass_nonneg
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    0 ≤ longCodePaperCoordinateActiveLabelImSqMass
      (q := q) (R := R) γ d k h x z := by
  unfold longCodePaperCoordinateActiveLabelImSqMass
  exact Finset.sum_nonneg fun a _ => sq_nonneg _

theorem sum_sq_longCodePaperCoordinateGaussianLabelCoeff_add_imSqMass_eq_sum_normSq
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    (∑ a : LongCodePaperGaussianLabel q,
      (longCodePaperCoordinateGaussianLabelCoeff
        (q := q) (R := R) γ d k h a x z) ^ (2 : ℕ)) +
      longCodePaperCoordinateActiveLabelImSqMass
        (q := q) (R := R) γ d k h x z
      =
    ∑ a : LongCodePaperGaussianLabel q,
      Complex.normSq
        (longCodePaperCoordinateGaussianLabelCoeffC
          (q := q) (R := R) γ d k h a x z) := by
  unfold longCodePaperCoordinateActiveLabelImSqMass
  calc
    (∑ a : LongCodePaperGaussianLabel q,
        (longCodePaperCoordinateGaussianLabelCoeff
          (q := q) (R := R) γ d k h a x z) ^ (2 : ℕ)) +
        ∑ a : LongCodePaperGaussianLabel q,
          (Complex.im
            (longCodePaperCoordinateGaussianLabelCoeffC
              (q := q) (R := R) γ d k h a x z)) ^ (2 : ℕ)
      =
    ∑ a : LongCodePaperGaussianLabel q,
      ((longCodePaperCoordinateGaussianLabelCoeff
          (q := q) (R := R) γ d k h a x z) ^ (2 : ℕ) +
        (Complex.im
          (longCodePaperCoordinateGaussianLabelCoeffC
            (q := q) (R := R) γ d k h a x z)) ^ (2 : ℕ)) := by
          rw [Finset.sum_add_distrib]
    _ =
    ∑ a : LongCodePaperGaussianLabel q,
      Complex.normSq
        (longCodePaperCoordinateGaussianLabelCoeffC
          (q := q) (R := R) γ d k h a x z) := by
          refine Finset.sum_congr rfl ?_
          intro a ha
          simp [longCodePaperCoordinateGaussianLabelCoeff, Complex.normSq, pow_two]

theorem sum_sq_longCodePaperCoordinateGaussianLabelCoeff_add_imSqMass_eq_sum_sq_realCoeff_of_negInvariant
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ)
    (hz : LongCodePaperGaussianNegInvariant (q := q) (R := R) z) :
    (∑ a : LongCodePaperGaussianLabel q,
      (longCodePaperCoordinateGaussianLabelCoeff
        (q := q) (R := R) γ d k h a x z) ^ (2 : ℕ)) +
      longCodePaperCoordinateActiveLabelImSqMass
        (q := q) (R := R) γ d k h x z
      =
    ∑ u : LongCodePaperRealCoord q,
      (longCodePaperCoordinateDiscreteRealCoeff
        (q := q) (R := R) γ d k h x z u) ^ (2 : ℕ) := by
  calc
    (∑ a : LongCodePaperGaussianLabel q,
        (longCodePaperCoordinateGaussianLabelCoeff
          (q := q) (R := R) γ d k h a x z) ^ (2 : ℕ)) +
        longCodePaperCoordinateActiveLabelImSqMass
          (q := q) (R := R) γ d k h x z
      =
    ∑ a : LongCodePaperGaussianLabel q,
      Complex.normSq
        (longCodePaperCoordinateGaussianLabelCoeffC
          (q := q) (R := R) γ d k h a x z) := by
          exact
            sum_sq_longCodePaperCoordinateGaussianLabelCoeff_add_imSqMass_eq_sum_normSq
              (q := q) (R := R) γ d k h x z
    _ =
    ∑ u : LongCodePaperRealCoord q,
      (longCodePaperCoordinateDiscreteRealCoeff
        (q := q) (R := R) γ d k h x z u) ^ (2 : ℕ) := by
          symm
          exact longCodePaperCoordinateActiveComplexSqMassLaw
            (q := q) (R := R) γ d k h x z hz

theorem longCodePaperCoordinateDiscreteQuadraticApprox_eq_oldGaussianIntegrand_add_imSqMass_of_negInvariant
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ)
    (hz : LongCodePaperGaussianNegInvariant (q := q) (R := R) z) :
    longCodePaperCoordinateDiscreteQuadraticApprox (q := q) (R := R) γ d k h Ψ x z
      =
    Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) +
      (iteratedDeriv 2 Ψ
          (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
        ∑ a : LongCodePaperGaussianLabel q,
          (longCodePaperCoordinateGaussianLabelCoeff
            (q := q) (R := R) γ d k h a x z) ^ (2 : ℕ) +
      (iteratedDeriv 2 Ψ
          (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
        longCodePaperCoordinateActiveLabelImSqMass
          (q := q) (R := R) γ d k h x z := by
  unfold longCodePaperCoordinateDiscreteQuadraticApprox
  rw [avg_sq_longCodePaperCoordinateDiscreteBlock_update_eq_sum_sq_realCoeff
    (q := q) (R := R) γ d k h x z]
  rw [← sum_sq_longCodePaperCoordinateGaussianLabelCoeff_add_imSqMass_eq_sum_sq_realCoeff_of_negInvariant
    (q := q) (R := R) γ d k h x z hz]
  ring

theorem abs_longCodePaperCoordinateDiscreteQuadraticApprox_sub_oldGaussianIntegrand_le_imSqMass_of_negInvariant
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ)
    (hz : LongCodePaperGaussianNegInvariant (q := q) (R := R) z) :
    |longCodePaperCoordinateDiscreteQuadraticApprox (q := q) (R := R) γ d k h Ψ x z -
      (Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) +
        (iteratedDeriv 2 Ψ
            (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
          ∑ a : LongCodePaperGaussianLabel q,
            (longCodePaperCoordinateGaussianLabelCoeff
              (q := q) (R := R) γ d k h a x z) ^ (2 : ℕ))|
      ≤
    |iteratedDeriv 2 Ψ
        (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2| *
      longCodePaperCoordinateActiveLabelImSqMass
        (q := q) (R := R) γ d k h x z := by
  have hEq :=
    longCodePaperCoordinateDiscreteQuadraticApprox_eq_oldGaussianIntegrand_add_imSqMass_of_negInvariant
      (q := q) (R := R) γ d k h Ψ x z hz
  rw [hEq]
  have hmass_nonneg :
      0 ≤ longCodePaperCoordinateActiveLabelImSqMass
        (q := q) (R := R) γ d k h x z := by
    exact longCodePaperCoordinateActiveLabelImSqMass_nonneg
      (q := q) (R := R) γ d k h x z
  let t :=
    (iteratedDeriv 2 Ψ
        (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2)
  calc
    |(Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) +
        t *
          ∑ a : LongCodePaperGaussianLabel q,
            (longCodePaperCoordinateGaussianLabelCoeff
              (q := q) (R := R) γ d k h a x z) ^ (2 : ℕ) +
        t *
          longCodePaperCoordinateActiveLabelImSqMass
            (q := q) (R := R) γ d k h x z) -
      (Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) +
        t *
          ∑ a : LongCodePaperGaussianLabel q,
            (longCodePaperCoordinateGaussianLabelCoeff
              (q := q) (R := R) γ d k h a x z) ^ (2 : ℕ))|
      =
    |t * longCodePaperCoordinateActiveLabelImSqMass
      (q := q) (R := R) γ d k h x z| := by ring_nf
    _ = |t| *
      longCodePaperCoordinateActiveLabelImSqMass
        (q := q) (R := R) γ d k h x z := by
          rw [abs_mul, abs_of_nonneg hmass_nonneg]
    _ ≤ |iteratedDeriv 2 Ψ
        (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2| *
      longCodePaperCoordinateActiveLabelImSqMass
        (q := q) (R := R) γ d k h x z := by
          simp [t]

end

end UniqueGames.ConstantRegime
