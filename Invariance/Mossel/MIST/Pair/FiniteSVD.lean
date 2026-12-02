import Invariance.Mossel.MIST.Pair.CoordinateChange
import Invariance.Mossel.Borell.SVD.NonSelfAdjoint

/-!
# Finite SVD for Mossel's one-coordinate pair basis

This file carries out the finite-dimensional linear algebra step in the proof of Theorem 6.3
(Majority Is Stablest, MIST) of Mossel, *Gaussian bounds for noise correlation of functions*: the
centered cross-moment block of a complete one-coordinate pair basis has a real singular-value
decomposition. Extending the left and right singular bases by the constant coordinate gives
constant-preserving orthogonal coefficient changes, and these changes diagonalize the pair
cross-moment matrix.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace CompleteFiniteOrthonormalEnsemble

variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {m : ℕ}

/-- Matrix coefficient of a centered Euclidean basis, extended by the constant coordinate. -/
def constantPreservingCoeffOfBasis
    (B : OrthonormalBasis (Fin m) ℝ (EuclideanFin m)) :
    Fin (m + 1) → Fin (m + 1) → ℝ :=
  fun a b =>
    Fin.cases (motive := fun _ => ℝ)
      (if b = 0 then 1 else 0)
      (fun i => Fin.cases (motive := fun _ => ℝ) 0 (fun j => B i j) b)
      a

@[simp]
theorem constantPreservingCoeffOfBasis_zero
    (B : OrthonormalBasis (Fin m) ℝ (EuclideanFin m))
    (b : Fin (m + 1)) :
    constantPreservingCoeffOfBasis B 0 b = if b = 0 then 1 else 0 := by
  rfl

@[simp]
theorem constantPreservingCoeffOfBasis_succ_zero
    (B : OrthonormalBasis (Fin m) ℝ (EuclideanFin m))
    (a : Fin m) :
    constantPreservingCoeffOfBasis B (Fin.succ a) 0 = 0 := by
  rfl

@[simp]
theorem constantPreservingCoeffOfBasis_succ_succ
    (B : OrthonormalBasis (Fin m) ℝ (EuclideanFin m))
    (a b : Fin m) :
    constantPreservingCoeffOfBasis B (Fin.succ a) (Fin.succ b) = B a b := by
  rfl

/-- Row orthonormality of the coordinate matrix of an orthonormal Euclidean basis. -/
theorem orthonormalBasis_row_coord_sum
    (B : OrthonormalBasis (Fin m) ℝ (EuclideanFin m))
    (a b : Fin m) :
    (∑ r : Fin m, B a r * B b r) = if a = b then 1 else 0 := by
  have horth := (orthonormal_iff_ite.mp B.orthonormal a b)
  rw [PiLp.inner_apply] at horth
  simp [inner] at horth
  calc
    (∑ r : Fin m, B a r * B b r)
        = ∑ r : Fin m, B b r * B a r := by
          refine Finset.sum_congr rfl ?_
          intro r _hr
          ring
    _ = if a = b then 1 else 0 := horth

/-- Column orthonormality of the coordinate matrix of an orthonormal Euclidean basis. -/
theorem orthonormalBasis_column_coord_sum
    (B : OrthonormalBasis (Fin m) ℝ (EuclideanFin m))
    (a b : Fin m) :
    (∑ r : Fin m, B r a * B r b) = if a = b then 1 else 0 := by
  let ea : EuclideanFin m := PiLp.single 2 a (1 : ℝ)
  let eb : EuclideanFin m := PiLp.single 2 b (1 : ℝ)
  have hrepr_a : ∀ r : Fin m, B.repr ea r = B r a := by
    intro r
    rw [OrthonormalBasis.repr_apply_apply]
    change inner ℝ (B r) (PiLp.single 2 a (1 : ℝ) : EuclideanFin m) = B r a
    rw [PiLp.inner_apply]
    rw [Finset.sum_eq_single a]
    · simp [inner]
    · intro s _hs hsa
      simp [hsa, inner]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ a))
  have hrepr_b : ∀ r : Fin m, B.repr eb r = B r b := by
    intro r
    rw [OrthonormalBasis.repr_apply_apply]
    change inner ℝ (B r) (PiLp.single 2 b (1 : ℝ) : EuclideanFin m) = B r b
    rw [PiLp.inner_apply]
    rw [Finset.sum_eq_single b]
    · simp [inner]
    · intro s _hs hsb
      simp [hsb, inner]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ b))
  have hisom : inner ℝ (B.repr ea) (B.repr eb) = inner ℝ ea eb :=
    LinearIsometryEquiv.inner_map_map B.repr ea eb
  have hleft :
      inner ℝ (B.repr ea) (B.repr eb) =
        ∑ r : Fin m, B r a * B r b := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl ?_
    intro r _hr
    rw [hrepr_a r, hrepr_b r]
    simp [inner]
    ring
  have hright : inner ℝ ea eb = if a = b then 1 else 0 := by
    change
      inner ℝ (PiLp.single 2 a (1 : ℝ) : EuclideanFin m)
        (PiLp.single 2 b (1 : ℝ) : EuclideanFin m) =
        if a = b then 1 else 0
    rw [PiLp.inner_apply]
    by_cases h : a = b
    · subst h
      simp [inner]
    · rw [Finset.sum_eq_zero]
      · simp [h]
      · intro r _hr
        by_cases hra : r = a
        · subst hra
          simp [h, inner]
        · simp [hra, inner]
  linarith

/--
Extend an orthonormal Euclidean basis on centered coordinates to a
constant-preserving orthogonal coefficient matrix on `Fin (m+1)`.
-/
def constantPreservingOrthogonalMatrixOfBasis
    (B : OrthonormalBasis (Fin m) ℝ (EuclideanFin m)) :
    ConstantPreservingOrthogonalMatrix m where
  coeff := constantPreservingCoeffOfBasis B
  zero_row := by
    intro b
    rfl
  row_orthonormal := by
    intro a b
    cases a using Fin.cases with
    | zero =>
        cases b using Fin.cases with
        | zero =>
            rw [Fin.sum_univ_succ]
            simp [constantPreservingCoeffOfBasis]
        | succ b =>
            rw [Fin.sum_univ_succ]
            simp [constantPreservingCoeffOfBasis]
            exact fun h => Fin.succ_ne_zero b h.symm
    | succ a =>
        cases b using Fin.cases with
        | zero =>
            rw [Fin.sum_univ_succ]
            simp [constantPreservingCoeffOfBasis]
        | succ b =>
            rw [Fin.sum_univ_succ]
            simp [constantPreservingCoeffOfBasis,
              orthonormalBasis_row_coord_sum B a b]
  column_orthonormal := by
    intro a b
    cases a using Fin.cases with
    | zero =>
        cases b using Fin.cases with
        | zero =>
            rw [Fin.sum_univ_succ]
            simp [constantPreservingCoeffOfBasis]
        | succ b =>
            rw [Fin.sum_univ_succ]
            simp [constantPreservingCoeffOfBasis]
            exact fun h => Fin.succ_ne_zero b h.symm
    | succ a =>
        cases b using Fin.cases with
        | zero =>
            rw [Fin.sum_univ_succ]
            simp [constantPreservingCoeffOfBasis]
        | succ b =>
            rw [Fin.sum_univ_succ]
            simp [constantPreservingCoeffOfBasis,
              orthonormalBasis_column_coord_sum B a b]

/-- The centered block of the one-coordinate cross-moment matrix as a linear operator. -/
def centeredPairCrossMomentOperator
    (p : FiniteProbabilityMass (X × Y))
    (EX : CompleteFiniteOrthonormalEnsemble (marginalLeft p) m)
    (EY : CompleteFiniteOrthonormalEnsemble (marginalRight p) m) :
    EuclideanFin m →ₗ[ℝ] EuclideanFin m where
  toFun d := WithLp.toLp 2 fun a : Fin m =>
    ∑ b : Fin m,
      pairBasisCrossMoment p EX EY (Fin.succ a) (Fin.succ b) * d b
  map_add' := by
    intro d e
    ext a
    simp only [PiLp.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro b _hb
    ring
  map_smul' := by
    intro c d
    ext a
    simp only [PiLp.smul_apply]
    simp [smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro b _hb
    ring

@[simp]
theorem centeredPairCrossMomentOperator_apply
    (p : FiniteProbabilityMass (X × Y))
    (EX : CompleteFiniteOrthonormalEnsemble (marginalLeft p) m)
    (EY : CompleteFiniteOrthonormalEnsemble (marginalRight p) m)
    (d : EuclideanFin m) (a : Fin m) :
    centeredPairCrossMomentOperator p EX EY d a =
      ∑ b : Fin m,
        pairBasisCrossMoment p EX EY (Fin.succ a) (Fin.succ b) * d b := by
  rfl

/-- The centered bilinear form is the Euclidean pairing against the centered operator. -/
theorem centeredPairBasisCrossMomentBilinear_eq_inner_operator
    (p : FiniteProbabilityMass (X × Y))
    (EX : CompleteFiniteOrthonormalEnsemble (marginalLeft p) m)
    (EY : CompleteFiniteOrthonormalEnsemble (marginalRight p) m)
    (c d : EuclideanFin m) :
    centeredPairBasisCrossMomentBilinear p EX EY
        (fun a : Fin m => c a) (fun b : Fin m => d b)
      =
    inner ℝ c (centeredPairCrossMomentOperator p EX EY d) := by
  unfold centeredPairBasisCrossMomentBilinear
  rw [PiLp.inner_apply]
  simp only [centeredPairCrossMomentOperator_apply]
  calc
    (∑ a : Fin m, ∑ b : Fin m,
        c a * d b * pairBasisCrossMoment p EX EY (Fin.succ a) (Fin.succ b))
        =
      ∑ a : Fin m, ∑ b : Fin m,
        d b * pairBasisCrossMoment p EX EY (Fin.succ a) (Fin.succ b) * c a := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        refine Finset.sum_congr rfl ?_
        intro b _hb
        ring
    _ =
      ∑ a : Fin m, inner ℝ (c a)
        (∑ b : Fin m,
          pairBasisCrossMoment p EX EY (Fin.succ a) (Fin.succ b) * d b) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        simp [inner, Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro b _hb
        ring

/-- The left constant-preserving coefficient change supplied by the finite SVD. -/
def centeredPairSVDLeftMatrix
    (p : FiniteProbabilityMass (X × Y))
    (EX : CompleteFiniteOrthonormalEnsemble (marginalLeft p) m)
    (EY : CompleteFiniteOrthonormalEnsemble (marginalRight p) m) :
    ConstantPreservingOrthogonalMatrix m :=
  constantPreservingOrthogonalMatrixOfBasis
    (EuclideanSVD.leftBasis (centeredPairCrossMomentOperator p EX EY))

/-- The right constant-preserving coefficient change supplied by the finite SVD. -/
def centeredPairSVDRightMatrix
    (p : FiniteProbabilityMass (X × Y))
    (EX : CompleteFiniteOrthonormalEnsemble (marginalLeft p) m)
    (EY : CompleteFiniteOrthonormalEnsemble (marginalRight p) m) :
    ConstantPreservingOrthogonalMatrix m :=
  constantPreservingOrthogonalMatrixOfBasis
    (EuclideanSVD.rightBasis (centeredPairCrossMomentOperator p EX EY))

/-- The diagonal weights supplied by the finite SVD, with constant coordinate weight `1`. -/
def centeredPairSVDWeight
    (p : FiniteProbabilityMass (X × Y))
    (EX : CompleteFiniteOrthonormalEnsemble (marginalLeft p) m)
    (EY : CompleteFiniteOrthonormalEnsemble (marginalRight p) m) :
    Fin (m + 1) → ℝ :=
  Fin.cases 1 (fun a : Fin m =>
    EuclideanSVD.singularValue (centeredPairCrossMomentOperator p EX EY) a)

@[simp]
theorem centeredPairSVDWeight_zero
    (p : FiniteProbabilityMass (X × Y))
    (EX : CompleteFiniteOrthonormalEnsemble (marginalLeft p) m)
    (EY : CompleteFiniteOrthonormalEnsemble (marginalRight p) m) :
    centeredPairSVDWeight p EX EY 0 = 1 := by
  rfl

@[simp]
theorem centeredPairSVDWeight_succ
    (p : FiniteProbabilityMass (X × Y))
    (EX : CompleteFiniteOrthonormalEnsemble (marginalLeft p) m)
    (EY : CompleteFiniteOrthonormalEnsemble (marginalRight p) m)
    (a : Fin m) :
    centeredPairSVDWeight p EX EY (Fin.succ a) =
      EuclideanSVD.singularValue (centeredPairCrossMomentOperator p EX EY) a := by
  rfl

/--
Changing the centered coordinates by two Euclidean orthonormal bases evaluates
the centered pair bilinear form on those basis vectors.
-/
theorem pairCoordinateChangeCrossMoment_of_orthonormalBases_succ_succ
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (BU BV : ℕ → OrthonormalBasis (Fin m) ℝ (EuclideanFin m))
    (i : ℕ) (a b : Fin m) :
    pairCoordinateChangeCrossMoment PXY EX EY
        (fun i : ℕ => constantPreservingOrthogonalMatrixOfBasis (BU i))
        (fun i : ℕ => constantPreservingOrthogonalMatrixOfBasis (BV i))
        i (Fin.succ a) (Fin.succ b)
      =
    centeredPairBasisCrossMomentBilinear (PXY i) (EX i) (EY i)
      (fun r : Fin m => BU i a r) (fun s : Fin m => BV i b s) := by
  unfold pairCoordinateChangeCrossMoment centeredPairBasisCrossMomentBilinear
  rw [Fin.sum_univ_succ]
  simp [constantPreservingOrthogonalMatrixOfBasis, constantPreservingCoeffOfBasis]
  refine Finset.sum_congr rfl ?_
  intro r _hr
  rw [Fin.sum_univ_succ]
  simp

/-- The finite SVD diagonalizes the centered nonconstant cross-moment block. -/
theorem pairCoordinateChangeCrossMoment_finiteSVD_succ_succ
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m)
    (i : ℕ) (a b : Fin m) :
    pairCoordinateChangeCrossMoment PXY EX EY
        (fun i : ℕ => centeredPairSVDLeftMatrix (PXY i) (EX i) (EY i))
        (fun i : ℕ => centeredPairSVDRightMatrix (PXY i) (EX i) (EY i))
        i (Fin.succ a) (Fin.succ b)
      =
    if a = b then
      EuclideanSVD.singularValue
        (centeredPairCrossMomentOperator (PXY i) (EX i) (EY i)) a
    else
      0 := by
  let C := centeredPairCrossMomentOperator (PXY i) (EX i) (EY i)
  unfold centeredPairSVDLeftMatrix centeredPairSVDRightMatrix
  rw [pairCoordinateChangeCrossMoment_of_orthonormalBases_succ_succ
    (PXY := PXY) (EX := EX) (EY := EY)
    (BU := fun i : ℕ =>
      EuclideanSVD.leftBasis (centeredPairCrossMomentOperator (PXY i) (EX i) (EY i)))
    (BV := fun i : ℕ =>
      EuclideanSVD.rightBasis (centeredPairCrossMomentOperator (PXY i) (EX i) (EY i)))
    i a b]
  rw [centeredPairBasisCrossMomentBilinear_eq_inner_operator]
  change inner ℝ (EuclideanSVD.leftBasis C a) (C (EuclideanSVD.rightBasis C b)) =
    if a = b then EuclideanSVD.singularValue C a else 0
  rw [EuclideanSVD.map_rightBasis_eq_singularValue_smul_leftBasis C b]
  rw [inner_smul_right]
  have horth := (orthonormal_iff_ite.mp (EuclideanSVD.leftBasis C).orthonormal a b)
  rw [horth]
  by_cases hab : a = b
  · subst hab
    simp
  · simp [hab]

/--
The finite SVD coordinate changes satisfy `PairCenteredCoordinateChangeDiagonalizes`, with the SVD
weights `centeredPairSVDWeight`.
-/
theorem pairCenteredCoordinateChangeDiagonalizes_finiteSVD
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m) :
    PairCenteredCoordinateChangeDiagonalizes PXY EX EY
      (fun i : ℕ => centeredPairSVDLeftMatrix (PXY i) (EX i) (EY i))
      (fun i : ℕ => centeredPairSVDRightMatrix (PXY i) (EX i) (EY i))
      (fun i : ℕ => centeredPairSVDWeight (PXY i) (EX i) (EY i)) where
  weight_zero := by
    intro i
    rfl
  nonconstant := by
    intro i a b ha hb
    cases a using Fin.cases with
    | zero =>
        exact False.elim (ha rfl)
    | succ a =>
        cases b using Fin.cases with
        | zero =>
            exact False.elim (hb rfl)
        | succ b =>
            rw [pairCoordinateChangeCrossMoment_finiteSVD_succ_succ]
            by_cases hab : a = b
            · subst hab
              simp
            · have hsucc : ¬ Fin.succ a = Fin.succ b := by
                intro h
                exact hab (Fin.succ_injective m h)
              simp [hab, hsucc]

/--
The complete bases changed by the finite SVD form a diagonal one-coordinate pair basis
(`PairCoordinateDiagonalBasis`), the hypothesis of the tensorized pair MIST argument.
-/
theorem pairCoordinateDiagonalBasis_finiteSVD
    (PXY : ℕ → FiniteProbabilityMass (X × Y))
    (EX : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalLeft (PXY i)) m)
    (EY : ∀ i : ℕ, CompleteFiniteOrthonormalEnsemble (marginalRight (PXY i)) m) :
    PairCoordinateDiagonalBasis PXY
      (fun i : ℕ =>
        (EX i).changeBasis (centeredPairSVDLeftMatrix (PXY i) (EX i) (EY i)))
      (fun i : ℕ =>
        (EY i).changeBasis (centeredPairSVDRightMatrix (PXY i) (EX i) (EY i)))
      (fun i : ℕ => centeredPairSVDWeight (PXY i) (EX i) (EY i)) := by
  exact pairCoordinateDiagonalBasis_of_changeDiagonalizes PXY EX EY
    (fun i : ℕ => centeredPairSVDLeftMatrix (PXY i) (EX i) (EY i))
    (fun i : ℕ => centeredPairSVDRightMatrix (PXY i) (EX i) (EY i))
    (fun i : ℕ => centeredPairSVDWeight (PXY i) (EX i) (EY i))
    (pairCoordinateChangeDiagonalizes_of_centered PXY EX EY
      (fun i : ℕ => centeredPairSVDLeftMatrix (PXY i) (EX i) (EY i))
      (fun i : ℕ => centeredPairSVDRightMatrix (PXY i) (EX i) (EY i))
      (fun i : ℕ => centeredPairSVDWeight (PXY i) (EX i) (EY i))
      (pairCenteredCoordinateChangeDiagonalizes_finiteSVD PXY EX EY))

end CompleteFiniteOrthonormalEnsemble

end

end Invariance.Mossel
