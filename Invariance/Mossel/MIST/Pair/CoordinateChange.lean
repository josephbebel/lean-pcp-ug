import Invariance.Mossel.MIST.Pair.DiagonalTensorization
import Invariance.Mossel.Ensemble.ChangeOfBasis

/-!
# Coordinate changes for the pair diagonal MIST input

This file proves the finite linear algebra needed before constructing the one-coordinate SVD
data in the proof of Theorem 6.3 (Majority Is Stablest, MIST) of Mossel, *Gaussian bounds for
noise correlation of functions*. If orthogonal coefficient changes on the left and right bases
diagonalize the one-coordinate cross-moment matrix, then the changed complete bases satisfy
`PairCoordinateDiagonalBasis`, the hypothesis of the tensorized pair MIST argument. It also proves
that maximal correlation at most `ρ` bounds the centered cross-moment block by `ρ`.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m : ℕ}

/-- Cross-moment matrix of two one-coordinate complete bases under a pair law. -/
def pairBasisCrossMoment
    (p : FiniteProbabilityMass (X × Y))
    (EX : CompleteFiniteOrthonormalEnsemble (marginalLeft p) m)
    (EY : CompleteFiniteOrthonormalEnsemble (marginalRight p) m)
    (a b : Fin (m + 1)) : ℝ :=
  p.avg fun xy : X × Y => EX.ensemble.basis a xy.1 * EY.ensemble.basis b xy.2

@[simp]
theorem pairBasisCrossMoment_zero_zero
    (p : FiniteProbabilityMass (X × Y))
    (EX : CompleteFiniteOrthonormalEnsemble (marginalLeft p) m)
    (EY : CompleteFiniteOrthonormalEnsemble (marginalRight p) m) :
    pairBasisCrossMoment p EX EY 0 0 = 1 := by
  unfold pairBasisCrossMoment
  have hconst :
      (fun xy : X × Y => EX.ensemble.basis 0 xy.1 * EY.ensemble.basis 0 xy.2)
        =
      fun _xy : X × Y => (1 : ℝ) := by
    funext xy
    rw [congrFun EX.ensemble.basis_zero xy.1,
      congrFun EY.ensemble.basis_zero xy.2]
    ring
  rw [hconst]
  exact FiniteProbabilityMass.avg_const p 1

theorem pairBasisCrossMoment_zero_right
    (p : FiniteProbabilityMass (X × Y))
    (EX : CompleteFiniteOrthonormalEnsemble (marginalLeft p) m)
    (EY : CompleteFiniteOrthonormalEnsemble (marginalRight p) m)
    {b : Fin (m + 1)} (hb : b ≠ 0) :
    pairBasisCrossMoment p EX EY 0 b = 0 := by
  unfold pairBasisCrossMoment
  calc
    p.avg (fun xy : X × Y => EX.ensemble.basis 0 xy.1 * EY.ensemble.basis b xy.2)
        =
      p.avg (fun xy : X × Y => EY.ensemble.basis b xy.2) := by
        refine congrArg (FiniteProbabilityMass.avg p) ?_
        funext xy
        rw [congrFun EX.ensemble.basis_zero xy.1]
        ring
    _ = (marginalRight p).avg (EY.ensemble.basis b) := by
        exact (marginalRight_avg p (EY.ensemble.basis b)).symm
    _ = 0 := by
        simpa [hb] using EY.ensemble.avg_basis b

theorem pairBasisCrossMoment_left_zero
    (p : FiniteProbabilityMass (X × Y))
    (EX : CompleteFiniteOrthonormalEnsemble (marginalLeft p) m)
    (EY : CompleteFiniteOrthonormalEnsemble (marginalRight p) m)
    {a : Fin (m + 1)} (ha : a ≠ 0) :
    pairBasisCrossMoment p EX EY a 0 = 0 := by
  unfold pairBasisCrossMoment
  calc
    p.avg (fun xy : X × Y => EX.ensemble.basis a xy.1 * EY.ensemble.basis 0 xy.2)
        =
      p.avg (fun xy : X × Y => EX.ensemble.basis a xy.1) := by
        refine congrArg (FiniteProbabilityMass.avg p) ?_
        funext xy
        rw [congrFun EY.ensemble.basis_zero xy.2]
        ring
    _ = (marginalLeft p).avg (EX.ensemble.basis a) := by
        exact (marginalLeft_avg p (EX.ensemble.basis a)).symm
    _ = 0 := by
        simpa [ha] using EX.ensemble.avg_basis a

/-- Squared Euclidean norm of a one-coordinate coefficient vector. -/
def coeffSqNorm (c : Fin (m + 1) → ℝ) : ℝ :=
  ∑ a : Fin (m + 1), c a ^ (2 : ℕ)

/-- Extend a centered coefficient vector on nonconstant coordinates by zero at `0`. -/
def centeredCoeffExtend (c : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.cases 0 c

@[simp]
theorem centeredCoeffExtend_zero (c : Fin m → ℝ) :
    centeredCoeffExtend c 0 = 0 := by
  rfl

@[simp]
theorem centeredCoeffExtend_succ (c : Fin m → ℝ) (a : Fin m) :
    centeredCoeffExtend c (Fin.succ a) = c a := by
  rfl

theorem coeffSqNorm_centeredCoeffExtend (c : Fin m → ℝ) :
    coeffSqNorm (centeredCoeffExtend c) =
      ∑ a : Fin m, c a ^ (2 : ℕ) := by
  unfold coeffSqNorm centeredCoeffExtend
  rw [Fin.sum_univ_succ]
  simp

/-- Bilinear form associated to the one-coordinate cross-moment matrix. -/
def pairBasisCrossMomentBilinear
    (p : FiniteProbabilityMass (X × Y))
    (EX : CompleteFiniteOrthonormalEnsemble (marginalLeft p) m)
    (EY : CompleteFiniteOrthonormalEnsemble (marginalRight p) m)
    (c d : Fin (m + 1) → ℝ) : ℝ :=
  ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
    c a * d b * pairBasisCrossMoment p EX EY a b

/-- Bilinear form on the nonconstant centered block of the cross-moment matrix. -/
def centeredPairBasisCrossMomentBilinear
    (p : FiniteProbabilityMass (X × Y))
    (EX : CompleteFiniteOrthonormalEnsemble (marginalLeft p) m)
    (EY : CompleteFiniteOrthonormalEnsemble (marginalRight p) m)
    (c d : Fin m → ℝ) : ℝ :=
  ∑ a : Fin m, ∑ b : Fin m,
    c a * d b * pairBasisCrossMoment p EX EY (Fin.succ a) (Fin.succ b)

theorem pairBasisCrossMomentBilinear_centeredCoeffExtend
    (p : FiniteProbabilityMass (X × Y))
    (EX : CompleteFiniteOrthonormalEnsemble (marginalLeft p) m)
    (EY : CompleteFiniteOrthonormalEnsemble (marginalRight p) m)
    (c d : Fin m → ℝ) :
    pairBasisCrossMomentBilinear p EX EY
        (centeredCoeffExtend c) (centeredCoeffExtend d)
      =
    centeredPairBasisCrossMomentBilinear p EX EY c d := by
  unfold pairBasisCrossMomentBilinear centeredPairBasisCrossMomentBilinear
    centeredCoeffExtend
  rw [Fin.sum_univ_succ]
  simp
  refine Finset.sum_congr rfl ?_
  intro a _ha
  rw [Fin.sum_univ_succ]
  simp

/--
The coefficient bilinear form is the pair expectation of the two linear
coefficient evaluations.
-/
theorem pairAvg_linearEval_mul_linearEval_eq_pairBasisCrossMomentBilinear
    (p : FiniteProbabilityMass (X × Y))
    (EX : CompleteFiniteOrthonormalEnsemble (marginalLeft p) m)
    (EY : CompleteFiniteOrthonormalEnsemble (marginalRight p) m)
    (c d : Fin (m + 1) → ℝ) :
    pairAvg p (EX.ensemble.linearEval c) (EY.ensemble.linearEval d) =
      pairBasisCrossMomentBilinear p EX EY c d := by
  have hpoint :
      (fun xy : X × Y =>
        EX.ensemble.linearEval c xy.1 * EY.ensemble.linearEval d xy.2)
        =
      fun xy : X × Y =>
        ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
          c a * d b * (EX.ensemble.basis a xy.1 * EY.ensemble.basis b xy.2) := by
    funext xy
    unfold FiniteOrthonormalEnsemble.linearEval
    calc
      (∑ a : Fin (m + 1), c a * EX.ensemble.basis a xy.1) *
          (∑ b : Fin (m + 1), d b * EY.ensemble.basis b xy.2)
          =
        ∑ a : Fin (m + 1),
          (c a * EX.ensemble.basis a xy.1) *
            (∑ b : Fin (m + 1), d b * EY.ensemble.basis b xy.2) := by
          rw [Finset.sum_mul]
      _ =
        ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
          (c a * EX.ensemble.basis a xy.1) *
            (d b * EY.ensemble.basis b xy.2) := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          rw [Finset.mul_sum]
      _ =
        ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
          c a * d b *
            (EX.ensemble.basis a xy.1 * EY.ensemble.basis b xy.2) := by
          refine Finset.sum_congr rfl ?_
          intro a _ha
          refine Finset.sum_congr rfl ?_
          intro b _hb
          ring
  calc
    pairAvg p (EX.ensemble.linearEval c) (EY.ensemble.linearEval d)
        =
      p.avg (fun xy : X × Y =>
        ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
          c a * d b * (EX.ensemble.basis a xy.1 * EY.ensemble.basis b xy.2)) := by
        unfold pairAvg
        rw [hpoint]
    _ =
      ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        p.avg (fun xy : X × Y =>
          c a * d b * (EX.ensemble.basis a xy.1 * EY.ensemble.basis b xy.2)) := by
        rw [FiniteProbabilityMass.avg_finset_sum_indexed]
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [FiniteProbabilityMass.avg_finset_sum_indexed]
    _ =
      ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        c a * d b * pairBasisCrossMoment p EX EY a b := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        refine Finset.sum_congr rfl ?_
        intro b _hb
        rw [FiniteProbabilityMass.avg_const_mul_left]
        rfl
    _ = pairBasisCrossMomentBilinear p EX EY c d := by
        rfl

/--
Maximal correlation at most `ρ` bounds the one-coordinate cross-moment bilinear form on centered
coefficient directions.

This is the finite operator-norm fact behind the SVD remark after Mossel's Definition 1.9.
-/
theorem abs_pairBasisCrossMomentBilinear_le_of_maxCorrelationAtMost
    (p : FiniteProbabilityMass (X × Y))
    (EX : CompleteFiniteOrthonormalEnsemble (marginalLeft p) m)
    (EY : CompleteFiniteOrthonormalEnsemble (marginalRight p) m)
    {ρ : ℝ}
    (hρ : maxCorrelationAtMost p ρ)
    {c d : Fin (m + 1) → ℝ}
    (hc0 : c 0 = 0) (hd0 : d 0 = 0)
    (hc2 : coeffSqNorm c ≤ 1) (hd2 : coeffSqNorm d ≤ 1) :
    |pairBasisCrossMomentBilinear p EX EY c d| ≤ ρ := by
  have hleftMean : (marginalLeft p).avg (EX.ensemble.linearEval c) = 0 := by
    rw [EX.ensemble.avg_linearEval, hc0]
  have hrightMean : (marginalRight p).avg (EY.ensemble.linearEval d) = 0 := by
    rw [EY.ensemble.avg_linearEval, hd0]
  have hleftSecond :
      (marginalLeft p).secondMoment (EX.ensemble.linearEval c) ≤ 1 := by
    rw [EX.ensemble.secondMoment_linearEval]
    exact hc2
  have hrightSecond :
      (marginalRight p).secondMoment (EY.ensemble.linearEval d) ≤ 1 := by
    rw [EY.ensemble.secondMoment_linearEval]
    exact hd2
  have hbound :=
    hρ (EX.ensemble.linearEval c) (EY.ensemble.linearEval d)
      hleftMean hrightMean hleftSecond hrightSecond
  rwa [pairAvg_linearEval_mul_linearEval_eq_pairBasisCrossMomentBilinear]
    at hbound

/--
Maximal correlation bounds the centered nonconstant block of the
one-coordinate cross-moment matrix.
-/
theorem abs_centeredPairBasisCrossMomentBilinear_le_of_maxCorrelationAtMost
    (p : FiniteProbabilityMass (X × Y))
    (EX : CompleteFiniteOrthonormalEnsemble (marginalLeft p) m)
    (EY : CompleteFiniteOrthonormalEnsemble (marginalRight p) m)
    {ρ : ℝ}
    (hρ : maxCorrelationAtMost p ρ)
    {c d : Fin m → ℝ}
    (hc2 : (∑ a : Fin m, c a ^ (2 : ℕ)) ≤ 1)
    (hd2 : (∑ a : Fin m, d a ^ (2 : ℕ)) ≤ 1) :
    |centeredPairBasisCrossMomentBilinear p EX EY c d| ≤ ρ := by
  have hfull :=
    abs_pairBasisCrossMomentBilinear_le_of_maxCorrelationAtMost
      p EX EY hρ
      (c := centeredCoeffExtend c) (d := centeredCoeffExtend d)
      (by simp) (by simp)
      (by simpa [coeffSqNorm_centeredCoeffExtend] using hc2)
      (by simpa [coeffSqNorm_centeredCoeffExtend] using hd2)
  rwa [pairBasisCrossMomentBilinear_centeredCoeffExtend] at hfull

/--
The transformed one-coordinate cross moment expands by multiplying the old
cross-moment matrix on the left and right by the coefficient-change matrices.
-/
theorem pairAvg_changeBasis_basis_mul_basis
    (p : FiniteProbabilityMass (X × Y))
    (EX : CompleteFiniteOrthonormalEnsemble (marginalLeft p) m)
    (EY : CompleteFiniteOrthonormalEnsemble (marginalRight p) m)
    (U V : ConstantPreservingOrthogonalMatrix m)
    (a b : Fin (m + 1)) :
    p.avg (fun xy : X × Y =>
        ((EX.changeBasis U).ensemble.basis a xy.1) *
          ((EY.changeBasis V).ensemble.basis b xy.2))
      =
    ∑ r : Fin (m + 1), ∑ s : Fin (m + 1),
      U.coeff a r * V.coeff b s * pairBasisCrossMoment p EX EY r s := by
  have hpoint :
      (fun xy : X × Y =>
        ((EX.changeBasis U).ensemble.basis a xy.1) *
          ((EY.changeBasis V).ensemble.basis b xy.2))
        =
      fun xy : X × Y =>
        ∑ r : Fin (m + 1), ∑ s : Fin (m + 1),
          U.coeff a r * V.coeff b s *
            (EX.ensemble.basis r xy.1 * EY.ensemble.basis s xy.2) := by
    funext xy
    unfold CompleteFiniteOrthonormalEnsemble.changeBasis
      FiniteOrthonormalEnsemble.changeBasis
      FiniteOrthonormalEnsemble.linearEval
    calc
      (∑ r : Fin (m + 1), U.coeff a r * EX.ensemble.basis r xy.1) *
          (∑ s : Fin (m + 1), V.coeff b s * EY.ensemble.basis s xy.2)
          =
        ∑ r : Fin (m + 1),
          (U.coeff a r * EX.ensemble.basis r xy.1) *
            (∑ s : Fin (m + 1), V.coeff b s * EY.ensemble.basis s xy.2) := by
          rw [Finset.sum_mul]
      _ =
        ∑ r : Fin (m + 1), ∑ s : Fin (m + 1),
          (U.coeff a r * EX.ensemble.basis r xy.1) *
            (V.coeff b s * EY.ensemble.basis s xy.2) := by
          refine Finset.sum_congr rfl ?_
          intro r _hr
          rw [Finset.mul_sum]
      _ =
        ∑ r : Fin (m + 1), ∑ s : Fin (m + 1),
          U.coeff a r * V.coeff b s *
            (EX.ensemble.basis r xy.1 * EY.ensemble.basis s xy.2) := by
          refine Finset.sum_congr rfl ?_
          intro r _hr
          refine Finset.sum_congr rfl ?_
          intro s _hs
          ring
  calc
    p.avg (fun xy : X × Y =>
        ((EX.changeBasis U).ensemble.basis a xy.1) *
          ((EY.changeBasis V).ensemble.basis b xy.2))
        =
      p.avg (fun xy : X × Y =>
        ∑ r : Fin (m + 1), ∑ s : Fin (m + 1),
          U.coeff a r * V.coeff b s *
            (EX.ensemble.basis r xy.1 * EY.ensemble.basis s xy.2)) := by
        rw [hpoint]
    _ =
      ∑ r : Fin (m + 1), ∑ s : Fin (m + 1),
        p.avg (fun xy : X × Y =>
          U.coeff a r * V.coeff b s *
            (EX.ensemble.basis r xy.1 * EY.ensemble.basis s xy.2)) := by
        rw [FiniteProbabilityMass.avg_finset_sum_indexed]
        refine Finset.sum_congr rfl ?_
        intro r _hr
        rw [FiniteProbabilityMass.avg_finset_sum_indexed]
    _ =
      ∑ r : Fin (m + 1), ∑ s : Fin (m + 1),
        U.coeff a r * V.coeff b s * pairBasisCrossMoment p EX EY r s := by
        refine Finset.sum_congr rfl ?_
        intro r _hr
        refine Finset.sum_congr rfl ?_
        intro s _hs
        rw [FiniteProbabilityMass.avg_const_mul_left]
        rfl

/--
The `(a, b)` entry of the one-coordinate cross-moment matrix at coordinate `i` after applying the
left and right coefficient changes `U i` and `V i`.
-/
def pairCoordinateChangeCrossMoment
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (U V : ℕ → ConstantPreservingOrthogonalMatrix m)
    (i : ℕ) (a b : Fin (m + 1)) : ℝ :=
  ∑ r : Fin (m + 1), ∑ s : Fin (m + 1),
    (U i).coeff a r * (V i).coeff b s *
      pairBasisCrossMoment (PXY i) (EX i) (EY i) r s

theorem pairCoordinateChangeCrossMoment_eq_pairAvg
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (U V : ℕ → ConstantPreservingOrthogonalMatrix m)
    (i : ℕ) (a b : Fin (m + 1)) :
    pairCoordinateChangeCrossMoment PXY EX EY U V i a b =
      (PXY i).avg
        (fun xy : X × Y =>
          (((EX i).changeBasis (U i)).ensemble.basis a xy.1) *
            (((EY i).changeBasis (V i)).ensemble.basis b xy.2)) := by
  exact (pairAvg_changeBasis_basis_mul_basis
    (PXY i) (EX i) (EY i) (U i) (V i) a b).symm

/--
The coefficient changes `U`, `V` diagonalize every one-coordinate cross-moment matrix with
diagonal weights `w`: the changed `(a, b)` entry at coordinate `i` is `w i a` if `a = b` and `0`
otherwise.
-/
def PairCoordinateChangeDiagonalizes
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (U V : ℕ → ConstantPreservingOrthogonalMatrix m)
    (w : ℕ → Fin (m + 1) → ℝ) : Prop :=
  ∀ (i : ℕ) (a b : Fin (m + 1)),
    pairCoordinateChangeCrossMoment PXY EX EY U V i a b
      =
    if a = b then w i a else 0

/--
Diagonalization of the nonconstant block only: `w i 0 = 1`, and the changed cross moments with
`a, b ≠ 0` are diagonal with weights `w`. Since the coefficient changes fix the constant vector
and the constant/nonconstant cross moments vanish, this implies `PairCoordinateChangeDiagonalizes`
(`pairCoordinateChangeDiagonalizes_of_centered`), so an SVD only has to diagonalize this block.
-/
structure PairCenteredCoordinateChangeDiagonalizes
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (U V : ℕ → ConstantPreservingOrthogonalMatrix m)
    (w : ℕ → Fin (m + 1) → ℝ) : Prop where
  weight_zero : ∀ i : ℕ, w i 0 = 1
  nonconstant :
    ∀ (i : ℕ) (a b : Fin (m + 1)),
      a ≠ 0 →
      b ≠ 0 →
      pairCoordinateChangeCrossMoment PXY EX EY U V i a b =
        if a = b then w i a else 0

theorem pairCoordinateChangeDiagonalizes_of_centered
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (U V : ℕ → ConstantPreservingOrthogonalMatrix m)
    (w : ℕ → Fin (m + 1) → ℝ)
    (H : PairCenteredCoordinateChangeDiagonalizes PXY EX EY U V w) :
    PairCoordinateChangeDiagonalizes PXY EX EY U V w := by
  intro i a b
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      calc
        pairCoordinateChangeCrossMoment PXY EX EY U V i 0 0
            =
          (PXY i).avg (fun _xy : X × Y => (1 : ℝ)) := by
            rw [pairCoordinateChangeCrossMoment_eq_pairAvg]
            refine congrArg (FiniteProbabilityMass.avg (PXY i)) ?_
            funext xy
            rw [congrFun (((EX i).changeBasis (U i)).ensemble.basis_zero) xy.1,
              congrFun (((EY i).changeBasis (V i)).ensemble.basis_zero) xy.2]
            ring
        _ = 1 := FiniteProbabilityMass.avg_const (PXY i) 1
        _ = (if (0 : Fin (m + 1)) = 0 then w i 0 else 0) := by
            simp [H.weight_zero i]
    · calc
        pairCoordinateChangeCrossMoment PXY EX EY U V i 0 b
            =
          (PXY i).avg
            (fun xy : X × Y => ((EY i).changeBasis (V i)).ensemble.basis b xy.2) := by
            rw [pairCoordinateChangeCrossMoment_eq_pairAvg]
            refine congrArg (FiniteProbabilityMass.avg (PXY i)) ?_
            funext xy
            rw [congrFun (((EX i).changeBasis (U i)).ensemble.basis_zero) xy.1]
            ring
        _ =
          (marginalRight (PXY i)).avg (((EY i).changeBasis (V i)).ensemble.basis b) := by
            exact (marginalRight_avg (PXY i)
              (((EY i).changeBasis (V i)).ensemble.basis b)).symm
        _ = 0 := by
            simpa [hb] using (((EY i).changeBasis (V i)).ensemble.avg_basis b)
        _ = (if (0 : Fin (m + 1)) = b then w i 0 else 0) := by
            have h0b : ¬ (0 : Fin (m + 1)) = b := by
              intro h
              exact hb h.symm
            simp [h0b]
  · by_cases hb : b = 0
    · subst b
      calc
        pairCoordinateChangeCrossMoment PXY EX EY U V i a 0
            =
          (PXY i).avg
            (fun xy : X × Y => ((EX i).changeBasis (U i)).ensemble.basis a xy.1) := by
            rw [pairCoordinateChangeCrossMoment_eq_pairAvg]
            refine congrArg (FiniteProbabilityMass.avg (PXY i)) ?_
            funext xy
            rw [congrFun (((EY i).changeBasis (V i)).ensemble.basis_zero) xy.2]
            ring
        _ =
          (marginalLeft (PXY i)).avg (((EX i).changeBasis (U i)).ensemble.basis a) := by
            exact (marginalLeft_avg (PXY i)
              (((EX i).changeBasis (U i)).ensemble.basis a)).symm
        _ = 0 := by
            simpa [ha] using (((EX i).changeBasis (U i)).ensemble.avg_basis a)
        _ = (if a = (0 : Fin (m + 1)) then w i a else 0) := by
            simp [ha]
    · exact H.nonconstant i a b ha hb

/--
The changed complete bases satisfy `PairCoordinateDiagonalBasis` whenever the coefficient changes
diagonalize the one-coordinate cross-moment matrices.
-/
theorem pairCoordinateDiagonalBasis_of_changeDiagonalizes
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (U V : ℕ → ConstantPreservingOrthogonalMatrix m)
    (w : ℕ → Fin (m + 1) → ℝ)
    (H : PairCoordinateChangeDiagonalizes PXY EX EY U V w) :
    PairCoordinateDiagonalBasis PXY
      (fun i : ℕ => (EX i).changeBasis (U i))
      (fun i : ℕ => (EY i).changeBasis (V i))
      w := by
  intro i a b
  calc
    (PXY i).avg
        (fun xy : X × Y =>
          (((EX i).changeBasis (U i)).ensemble.basis a xy.1) *
            (((EY i).changeBasis (V i)).ensemble.basis b xy.2))
        =
      pairCoordinateChangeCrossMoment PXY EX EY U V i a b := by
        exact (pairCoordinateChangeCrossMoment_eq_pairAvg PXY EX EY U V i a b).symm
    _ = if a = b then w i a else 0 := H i a b

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
