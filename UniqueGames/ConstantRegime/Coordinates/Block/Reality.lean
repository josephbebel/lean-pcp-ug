import UniqueGames.LongCodeMOO.Smoothed.CoordinateBlock
import UniqueGames.LongCodeMOO.RealChain.Ensemble.PairingAlgebra

/-!
# UniqueGames.ConstantRegime.Coordinates.Block.Reality

Reality of the discrete coordinate block and the resulting exact weighted `L²` identity.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

theorem conj_longCodeLowDegreeCoordBlockC
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) (x : LongCodePoint q R) :
    conj
        (longCodeLowDegreeCoordBlockC (q := q) (R := R) d i (longCodeComplexify h) x)
      =
    longCodeLowDegreeCoordBlockC (q := q) (R := R) d i (longCodeComplexify h) x := by
  classical
  unfold longCodeLowDegreeCoordBlockC
  change
    conj
      (Finset.sum
        (Finset.univ.filter
          (fun α : LongCodePoint q R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ d))
        (fun x_1 =>
          longCodeFourierCoeffReal (q := q) (R := R) h x_1 *
            longCodeChar (q := q) x_1 x))
      =
    _
  rw [map_sum]
  rw [show
      Finset.sum
        (Finset.univ.filter
          (fun α : LongCodePoint q R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ d))
        (fun x_1 =>
          conj
            (longCodeFourierCoeffReal (q := q) (R := R) h x_1 *
              longCodeChar (q := q) x_1 x))
      =
    Finset.sum
      (Finset.univ.filter
        (fun α : LongCodePoint q R => α i ≠ 0 ∧ longCodeDegree (q := q) α ≤ d))
      (fun x_1 =>
        longCodeFourierCoeffReal (q := q) (R := R) h (-x_1) *
          longCodeChar (q := q) (-x_1) x) by
        refine Finset.sum_congr rfl ?_
        intro α hα
        rw [map_mul, longCodeFourierCoeffReal_neg_eq_conj, longCodeChar_neg_eq_conj]]
  refine Finset.sum_bij (fun α _ => -α) ?_ ?_ ?_ ?_
  · intro α hα
    simpa using (longCodeCoordBlockFilter_mem_neg (q := q) (R := R) d i α).2 hα
  · intro α₁ α₂ hα₁ hα₂ hEq
    simpa using congrArg Neg.neg hEq
  · intro α hα
    refine ⟨-α, ?_, by simp⟩
    simpa using (longCodeCoordBlockFilter_mem_neg (q := q) (R := R) d i α).2 hα
  · intro α hα
    rfl

theorem longCodeLowDegreeCoordBlockC_im_eq_zero
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) (x : LongCodePoint q R) :
    (longCodeLowDegreeCoordBlockC (q := q) (R := R) d i (longCodeComplexify h) x).im = 0 := by
  have him :=
    congrArg Complex.im (conj_longCodeLowDegreeCoordBlockC (q := q) (R := R) d i h x)
  have him' : -(longCodeLowDegreeCoordBlockC (q := q) (R := R) d i (longCodeComplexify h) x).im =
      (longCodeLowDegreeCoordBlockC (q := q) (R := R) d i (longCodeComplexify h) x).im := by
    simpa using him
  nlinarith [him']

theorem conj_longCodeSmoothedLowDegreeCoordBlockC
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) (x : LongCodePoint q R) :
    conj
        (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x)
      =
    longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x := by
  classical
  unfold longCodeSmoothedLowDegreeCoordBlockC
  unfold longCodeNoiseC
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro y hy
  rw [map_mul, Complex.conj_ofReal, conj_longCodeLowDegreeCoordBlockC]

theorem longCodeSmoothedLowDegreeCoordBlockC_im_eq_zero
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R)
    (h : LongCodeRealFunc q R) (x : LongCodePoint q R) :
    (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x).im = 0 := by
  have him :=
    congrArg Complex.im
      (conj_longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x)
  have him' : -(longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x).im =
      (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x).im := by
    simpa using him
  nlinarith [him']

theorem avg_sq_longCodeSmoothedLowDegreeCoordBlock_eq_weightedInfluence
    {q R : ℕ} [NeZero q] (γ : ℝ) (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    Probability.avg (fun x : LongCodePoint q R =>
        (longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h x) ^ 2)
      =
    longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i := by
  calc
    Probability.avg (fun x : LongCodePoint q R =>
        (longCodeSmoothedLowDegreeCoordBlock (q := q) (R := R) γ d i h x) ^ 2)
      =
    Probability.avg (fun x : LongCodePoint q R =>
      Complex.normSq (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x)) := by
        refine Probability.avg_eq_of_const ?_
        intro x
        simp [Complex.normSq, pow_two, longCodeSmoothedLowDegreeCoordBlock,
          longCodeSmoothedLowDegreeCoordBlockC_im_eq_zero (q := q) (R := R) γ d i h x]
    _ = longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i := by
      have hnormC :
          (↑(Probability.avg (fun x : LongCodePoint q R =>
            Complex.normSq
              (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x))) : ℂ)
            =
          ↑(longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i) := by
        have hsumEq :
            ∑ x : LongCodePoint q R,
              (Complex.normSq
                (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x) : ℂ)
              =
            ∑ x : LongCodePoint q R,
              longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x *
                conj
                  (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x) := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          rw [Complex.normSq_eq_conj_mul_self]
          ring_nf
        calc
          (↑(Probability.avg (fun x : LongCodePoint q R =>
              Complex.normSq
                (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x))) : ℂ)
            =
          ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
              ∑ x : LongCodePoint q R,
                (Complex.normSq
                  (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x) : ℂ) := by
                  simp [Probability.avg, div_eq_mul_inv, mul_comm]
          _ =
          ((Fintype.card (LongCodePoint q R) : ℂ)⁻¹) *
              ∑ x : LongCodePoint q R,
                longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x *
                  conj
                    (longCodeSmoothedLowDegreeCoordBlockC (q := q) (R := R) γ d i h x) := by
                  rw [hsumEq]
          _ =
          ↑(longCodeLowDegreeWeightedInfluence (q := q) (R := R) ((1 - γ) ^ 2) d h i) :=
            longCodeSmoothedLowDegreeCoordBlockC_l2_eq_weightedInfluence
              (q := q) (R := R) γ d i h
      exact Complex.ofReal_injective hnormC

end

end UniqueGames.ConstantRegime
