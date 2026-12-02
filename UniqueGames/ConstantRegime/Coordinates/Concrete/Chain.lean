import UniqueGames.LongCodeMOO.Coordinates.Concrete.Defs
import UniqueGames.LongCodeMOO.Coordinates.Fiber.Averaging
import UniqueGames.LongCodeMOO.Zeta.Truncation
import Probability.Average.Lemmas

/-!
# Endpoint identities for the mixed coordinate chain
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

def longCodePaperCoordinateChainPolyC
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (k : ℕ)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℂ :=
  Finset.sum
    (Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β ≤ d))
    (fun β =>
    (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
        longCodeFourierCoeffReal (q := q) (R := R) h β) *
      (Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k))
        (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z)) *
      (Finset.prod (Finset.univ.filter (fun j : Fin R => k ≤ j.1))
        (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x)))

def longCodePaperCoordinateChainPoly
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (k : ℕ)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℝ :=
  Complex.re (longCodePaperCoordinateChainPolyC (q := q) (R := R) γ d h k x z)

def longCodePaperCoordinateChainTestAverage
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) (k : ℕ) : ℝ :=
  Probability.avg fun x : LongCodePoint q R =>
    Gaussian.gaussianMean (longCodePaperGaussianDim q R)
      (fun z => Ψ (longCodePaperCoordinateChainPoly (q := q) (R := R) γ d h k x z))

lemma concreteChain_prod_univ_longCodePaperDiscreteFactor_eq_longCodeChar
    {q R : ℕ} [NeZero q]
    (β x : LongCodePoint q R) :
    ∏ j : Fin R, longCodePaperDiscreteFactor (q := q) (R := R) β j x =
      longCodeChar (q := q) β x := by
  rw [longCodeChar_eq_stdAddChar_sum]
  simp [longCodePaperDiscreteFactor, stdAddChar_sum_eq_prod]

lemma concreteChain_filter_ge_erase_eq_filter_gt
    {R : ℕ} (k : Fin R) :
    (Finset.univ.filter (fun j : Fin R => k.1 ≤ j.1)) \ {k} =
      Finset.univ.filter (fun j : Fin R => k.1 < j.1) := by
  ext j
  simp [Nat.lt_iff_le_and_ne, Fin.ext_iff, eq_comm]

lemma concreteChain_filter_lt_succ_diff_eq_filter_lt
    {R : ℕ} (k : Fin R) :
    (Finset.univ.filter (fun j : Fin R => j.1 < k.1 + 1)) \ {k} =
      Finset.univ.filter (fun j : Fin R => j.1 < k.1) := by
  ext j
  simp [Nat.lt_iff_le_and_ne, Fin.ext_iff, eq_comm]

theorem longCodePaperCoordinateChainPoly_eq_discretePolyC
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (k : Fin R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperCoordinateChainPolyC (q := q) (R := R) γ d h k.1 x z =
      longCodePaperCoordinateDiscretePolyC (q := q) (R := R) γ d k h x z := by
  classical
  unfold longCodePaperCoordinateChainPolyC longCodePaperCoordinateDiscretePolyC
  refine Finset.sum_congr rfl ?_
  intro β hβ
  have hk_mem : k ∈ Finset.univ.filter (fun j : Fin R => k.1 ≤ j.1) := by
    simp
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hk_mem]
  rw [concreteChain_filter_ge_erase_eq_filter_gt k]
  ring

theorem longCodePaperCoordinateChainPoly_eq_discretePoly
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (k : Fin R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperCoordinateChainPoly (q := q) (R := R) γ d h k.1 x z =
      longCodePaperCoordinateDiscretePoly (q := q) (R := R) γ d k h x z := by
  unfold longCodePaperCoordinateChainPoly longCodePaperCoordinateDiscretePoly
  rw [longCodePaperCoordinateChainPoly_eq_discretePolyC]

theorem longCodePaperCoordinateChainPoly_succ_eq_gaussianPolyC
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (k : Fin R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperCoordinateChainPolyC (q := q) (R := R) γ d h (k.1 + 1) x z =
      longCodePaperCoordinateGaussianPolyC (q := q) (R := R) γ d k h x z := by
  classical
  unfold longCodePaperCoordinateChainPolyC longCodePaperCoordinateGaussianPolyC
  refine Finset.sum_congr rfl ?_
  intro β hβ
  have hk_mem : k ∈ Finset.univ.filter (fun j : Fin R => j.1 < k.1 + 1) := by
    simp
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hk_mem]
  rw [concreteChain_filter_lt_succ_diff_eq_filter_lt k]
  simp [mul_assoc, mul_left_comm, mul_comm]

theorem longCodePaperCoordinateChainPoly_succ_eq_gaussianPoly
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (k : Fin R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperCoordinateChainPoly (q := q) (R := R) γ d h (k.1 + 1) x z =
      longCodePaperCoordinateGaussianPoly (q := q) (R := R) γ d k h x z := by
  unfold longCodePaperCoordinateChainPoly longCodePaperCoordinateGaussianPoly
  rw [longCodePaperCoordinateChainPoly_succ_eq_gaussianPolyC]

theorem longCodePaperCoordinateChainPoly_zero_eq_smoothed
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperCoordinateChainPoly (q := q) (R := R) γ d h 0 x z =
      longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x := by
  unfold longCodePaperCoordinateChainPoly longCodePaperCoordinateChainPolyC
  have hprod :
      Finset.sum
        (Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β ≤ d))
        (fun β =>
        (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
            longCodeFourierCoeffReal (q := q) (R := R) h β) *
          (Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < 0))
            (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z)) *
          (Finset.prod (Finset.univ.filter (fun j : Fin R => 0 ≤ j.1))
            (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x)))
        =
      Finset.sum
        (Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β ≤ d))
        (fun β =>
        (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
            longCodeFourierCoeffReal (q := q) (R := R) h β) *
          longCodeChar (q := q) β x) := by
    refine Finset.sum_congr rfl ?_
    intro β hβ
    simp [concreteChain_prod_univ_longCodePaperDiscreteFactor_eq_longCodeChar,
      mul_comm]
  rw [hprod]
  unfold longCodeSmoothedLowDegreePart
  congr 1
  rw [longCodeNoiseC_fourierExpansion]
  symm
  rw [show (∑ α : LongCodePoint q R,
      longCodeFourierCoeff (q := q) (R := R)
          (longCodeLowDegreePartC (q := q) (R := R) d (longCodeComplexify h)) α *
        ((((1 - γ : ℝ) : ℂ) ^ longCodeDegree (q := q) α) *
          longCodeChar (q := q) α x)) =
    Finset.sum
      (Finset.univ.filter (fun α : LongCodePoint q R => longCodeDegree (q := q) α ≤ d))
      (fun α =>
        longCodeFourierCoeffReal (q := q) (R := R) h α *
          ((((1 - γ : ℝ) : ℂ) ^ longCodeDegree (q := q) α) *
            longCodeChar (q := q) α x)) by
    simp [longCodeFourierCoeff_lowDegreePartC, longCodeFourierCoeffReal, Finset.sum_filter]]
  refine Finset.sum_congr rfl ?_
  intro α hα
  have hcast : (((1 - γ : ℝ) : ℂ)) = (1 : ℂ) - (γ : ℂ) := by
    simp
  rw [hcast]
  ring_nf

@[simp] theorem longCodePaperCoordinateChainTestAverage_zero
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) :
    longCodePaperCoordinateChainTestAverage (q := q) (R := R) γ d h Ψ 0 =
      Probability.avg (fun x : LongCodePoint q R =>
        Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x)) := by
  unfold longCodePaperCoordinateChainTestAverage
  refine avg_congr ?_
  intro x
  have hconst :
      (fun z => Ψ (longCodePaperCoordinateChainPoly (q := q) (R := R) γ d h 0 x z))
        =
      fun _ : Fin (longCodePaperGaussianDim q R) → ℝ =>
        Ψ (longCodeSmoothedLowDegreePart (q := q) (R := R) γ d h x) := by
    funext z
    simp [longCodePaperCoordinateChainPoly_zero_eq_smoothed]
  rw [hconst]
  unfold Gaussian.gaussianMean _root_.gaussianMean
  simp

end

end UniqueGames.ConstantRegime
