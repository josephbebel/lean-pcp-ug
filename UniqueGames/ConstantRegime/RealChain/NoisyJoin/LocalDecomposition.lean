import UniqueGames.ConstantRegime.RealChain.SequenceDecomposition

/-!
# UniqueGames.ConstantRegime.RealChain.NoisyJoin.LocalDecomposition

One-step noisy local decomposition for the corrected real-basis replacement chain.

For the paper's join / tensorization argument, the right local object is not the raw stage
polynomial itself, but the stage polynomial after applying the degree-noise factor `η^deg`.
On the chain, this noise can be absorbed into the smoothing parameter by

`1 - γ' = η * (1 - γ)`.

At an active coordinate there is always one extra factor of `η`; this file splits that factor off
from the active coefficient family, producing the exact affine local form needed for the
one-coordinate `(2,3,η)` theorem.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory

noncomputable section

def longCodePaperRealChainNoisyGamma (η γ : ℝ) : ℝ :=
  1 - η * (1 - γ)

namespace LongCodePaperRealChainOuterState

def noisyBase
    {q R : ℕ} [NeZero q] {k : Fin R}
    (s : LongCodePaperRealChainOuterState q R k)
    (η γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) : ℝ :=
  s.base (longCodePaperRealChainNoisyGamma η γ) d h

def noisyCoeff
    {q R : ℕ} [NeZero q] {k : Fin R}
    (s : LongCodePaperRealChainOuterState q R k)
    (η γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    LongCodePaperRealCoord q → ℝ :=
  fun u => η⁻¹ * s.coeff (longCodePaperRealChainNoisyGamma η γ) d h u

def noisySqMass
    {q R : ℕ} [NeZero q] {k : Fin R}
    (s : LongCodePaperRealChainOuterState q R k)
    (η γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) : ℝ :=
  (s.noisyBase η γ d h) ^ (2 : ℕ) +
    ∑ u : LongCodePaperRealCoord q, (s.noisyCoeff η γ d h u) ^ (2 : ℕ)

theorem poly_eq_noisyDiscreteAffine
    {q R : ℕ} [NeZero q] {k : Fin R}
    (s : LongCodePaperRealChainOuterState q R k)
    {η : ℝ} (hη : η ≠ 0)
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (ya : LongCodePaperRealCoord q → ℝ)
    (a : LongCodeValue q) :
    longCodePaperRealChainPoly
      (q := q) (R := R) (longCodePaperRealChainNoisyGamma η γ) d h k.1
      (Function.update s.x k a) (s.extendActive ya)
      =
    longCodePaperRealCoordAffineCombo (q := q) (s.noisyBase η γ d h)
      (fun u => η * s.noisyCoeff η γ d h u) a := by
  rw [LongCodePaperRealChainOuterState.poly_eq_discreteAffine
    (s := s) (longCodePaperRealChainNoisyGamma η γ) d h ya a]
  unfold LongCodePaperRealChainOuterState.discreteAffine
    longCodePaperRealCoordAffineCombo
    noisyBase noisyCoeff
  congr 1
  unfold longCodePaperRealCoordLinearCombo
  refine Finset.sum_congr rfl ?_
  intro u hu
  field_simp [noisyCoeff, hη]

theorem poly_succ_eq_noisyGaussianAffine
    {q R : ℕ} [NeZero q] {k : Fin R}
    (s : LongCodePaperRealChainOuterState q R k)
    {η : ℝ} (hη : η ≠ 0)
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (ya : LongCodePaperRealCoord q → ℝ) :
    longCodePaperRealChainPoly
      (q := q) (R := R) (longCodePaperRealChainNoisyGamma η γ) d h (k.1 + 1)
      s.x (s.extendActive ya)
      =
    longCodePaperRealGaussianAffineCombo (q := q) (s.noisyBase η γ d h)
      (fun u => η * s.noisyCoeff η γ d h u)
      (longCodePaperRealActiveVec (q := q) ya) := by
  rw [LongCodePaperRealChainOuterState.poly_succ_eq_gaussianAffine
    (s := s) (longCodePaperRealChainNoisyGamma η γ) d h ya]
  unfold LongCodePaperRealChainOuterState.gaussianAffine
    longCodePaperRealGaussianAffineCombo
    noisyBase noisyCoeff
  congr 1
  unfold longCodePaperRealGaussianLinearCombo
  refine Finset.sum_congr rfl ?_
  intro u hu
  field_simp [noisyCoeff, hη]

theorem avg_abs_noisyStage_le_noisySqMass
    {q R : ℕ} [NeZero q] {k : Fin R}
    {η : ℝ}
    (hdisc : MooUniformQaryPaperRealCoordLocalAffineHypercontractive q η)
    (hη0 : 0 < η)
    (s : LongCodePaperRealChainOuterState q R k)
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (ya : LongCodePaperRealCoord q → ℝ) :
    Probability.avg (fun a : LongCodeValue q =>
      |longCodePaperRealChainPoly
        (q := q) (R := R) (longCodePaperRealChainNoisyGamma η γ) d h k.1
        (Function.update s.x k a) (s.extendActive ya)| ^ (3 : ℕ))
      ≤
    (s.noisySqMass η γ d h) ^ (3 / 2 : ℝ) := by
  have hlocal := hdisc (s.noisyBase η γ d h) (s.noisyCoeff η γ d h)
  calc
    Probability.avg (fun a : LongCodeValue q =>
      |longCodePaperRealChainPoly
        (q := q) (R := R) (longCodePaperRealChainNoisyGamma η γ) d h k.1
        (Function.update s.x k a) (s.extendActive ya)| ^ (3 : ℕ))
        =
    Probability.avg (fun a : LongCodeValue q =>
      |longCodePaperRealCoordAffineCombo (q := q) (s.noisyBase η γ d h)
        (fun u => η * s.noisyCoeff η γ d h u) a| ^ (3 : ℕ)) := by
          refine Probability.avg_eq_of_const ?_
          intro a
          rw [poly_eq_noisyDiscreteAffine (s := s) (hη := ne_of_gt hη0) γ d h ya a]
    _ ≤
    ((s.noisyBase η γ d h) ^ (2 : ℕ) +
      ∑ u : LongCodePaperRealCoord q, (s.noisyCoeff η γ d h u) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by
          simpa [noisySqMass] using hlocal

theorem gaussianMean_abs_noisyStage_succ_le_noisySqMass
    {q R : ℕ} [NeZero q] {k : Fin R}
    {η : ℝ}
    (hgauss : MooGaussianPaperRealCoordLocalAffineHypercontractive q η)
    (hη0 : 0 < η)
    (s : LongCodePaperRealChainOuterState q R k)
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R) :
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        |longCodePaperRealChainPoly
          (q := q) (R := R) (longCodePaperRealChainNoisyGamma η γ) d h (k.1 + 1)
          s.x (s.extendActive
            (fun u => yk ((localPaperRealActiveGaussianEquiv q) u)))| ^ (3 : ℕ))
      ≤
    (s.noisySqMass η γ d h) ^ (3 / 2 : ℝ) := by
  have hlocal := hgauss (s.noisyBase η γ d h) (s.noisyCoeff η γ d h)
  calc
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        |longCodePaperRealChainPoly
          (q := q) (R := R) (longCodePaperRealChainNoisyGamma η γ) d h (k.1 + 1)
          s.x (s.extendActive
            (fun u => yk ((localPaperRealActiveGaussianEquiv q) u)))| ^ (3 : ℕ))
        =
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        |longCodePaperRealGaussianAffineCombo (q := q) (s.noisyBase η γ d h)
          (fun u => η * s.noisyCoeff η γ d h u)
          (fun j => yk j)| ^ (3 : ℕ)) := by
          refine Gaussian.gaussianMean_eq_of_pointwise ?_
          intro yk
          have hpoly :=
            poly_succ_eq_noisyGaussianAffine
              (s := s) (hη := ne_of_gt hη0) γ d h
              (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
          have hvec :
              longCodePaperRealActiveVec (q := q)
                (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
                =
              fun j => yk j := by
            funext j
            let j0 : Fin (localPaperRealActiveGaussianDim q) := j
            exact congrArg yk ((localPaperRealActiveGaussianEquiv q).apply_symm_apply j0)
          rw [congrArg (fun t => |t| ^ (3 : ℕ)) hpoly, hvec]
          rfl
    _ ≤
    ((s.noisyBase η γ d h) ^ (2 : ℕ) +
      ∑ u : LongCodePaperRealCoord q, (s.noisyCoeff η γ d h u) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by
          change Gaussian.gaussianMean (localPaperRealActiveGaussianDim q)
            (fun yk =>
              |longCodePaperRealGaussianAffineCombo (q := q) (s.noisyBase η γ d h)
                (fun u => η * s.noisyCoeff η γ d h u) yk| ^ (3 : ℕ))
              ≤
            ((s.noisyBase η γ d h) ^ (2 : ℕ) +
              ∑ u : LongCodePaperRealCoord q, (s.noisyCoeff η γ d h u) ^ (2 : ℕ)) ^
                (3 / 2 : ℝ)
          simpa [noisySqMass] using hlocal

end LongCodePaperRealChainOuterState

end

end UniqueGames.ConstantRegime
