import UniqueGames.ConstantRegime.RealChain.NoisyJoin.ActiveCoeff
import UniqueGames.ConstantRegime.RealChain.NoisyJoin.TailFamily
import UniqueGames.ConstantRegime.RealChain.Basis.Symmetry
import UniqueGames.ConstantRegime.RealChain.SymmetricReconstruction
import UniqueGames.LongCodeMOO.Gaussian.LinearIntegrable

/-!
# UniqueGames.ConstantRegime.RealChain.NoisyJoin.Local

Local one-coordinate reduction for the noisy join proof on reconstructed real data.

This packages the discrete active-coordinate step after reconstructing a real long-code function
from a symmetric coefficient family. The conclusion is the exact local cubic bound that the
global noisy join induction must average over the outer state.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian

noncomputable section

theorem longCodePointConjSymmetric_mul_degreeScale
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    {c : LongCodePoint q R → ℂ}
    (hc : LongCodePointConjSymmetric c) :
    LongCodePointConjSymmetric
      (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β)) := by
  intro β
  simp [hc β, longCodeDegree_neg, Complex.conj_mul, Complex.conj_ofReal]

@[simp] theorem longCodePaperRealGaussianFactor_insertAt_zero_eq_const
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (b : LongCodeValue q)
    (y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) :
    longCodePaperRealGaussianFactor (q := q) (R := R + 1)
      (longCodePointInsertAt (q := q) k b 0) k y
      =
    longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y := by
  simp [longCodePaperRealGaussianFactor, longCodePointInsertAt]

theorem longCodePointTailGaussian_splitAssemble_eq
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ)
    (yt : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
      yt ((longCodePaperRealGaussianEquiv q R)
        (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
    let y :=
      longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
        (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
        yr
    longCodePointTailGaussian (q := q) k y = yt := by
  funext j
  dsimp [longCodePointTailGaussian]
  let p : longCodePaperRealGaussianIndex q R := (longCodePaperRealGaussianEquiv q R).symm j
  change
      longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
        (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
        (fun i : longCodePaperRealInactiveIndex q (R + 1) k =>
          yt ((longCodePaperRealGaussianEquiv q R)
            (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2))))
        ((longCodePaperRealGaussianEquiv q (R + 1)) (k.succAbove p.1, p.2))
      =
    yt j
  rw [longCodePaperRealSplitAssemble_apply_inactive
    (q := q) (R := R + 1) k
    (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
    (fun i : longCodePaperRealInactiveIndex q (R + 1) k =>
      yt ((longCodePaperRealGaussianEquiv q R)
        (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2))))
    (Fin.succAbove_ne k p.1) p.2]
  change
      yt ((longCodePaperRealGaussianEquiv q R)
        (((finSuccAboveEquiv k).symm (finSuccAboveEquiv k p.1)), p.2))
      =
    yt j
  simp [p]

theorem longCodePaperRealGaussianFactor_const_splitAssemble_eq_zeroInactive
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (b : LongCodeValue q)
    (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ)
    (yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ) :
    longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k
      (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
        (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
        yr)
      =
    longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k
      (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
        (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
        (fun _ => 0)) := by
  let ya : LongCodePaperRealCoord q → ℝ := fun u => yk ((localPaperRealActiveGaussianEquiv q) u)
  by_cases hzero : b = 0
  · simp [longCodePaperRealGaussianFactor, hzero]
  · let r := longCodePaperRealRep (q := q) hzero
    by_cases hself : r.1 = -r.1
    · rw [longCodePaperRealGaussianFactor, dite_eq_right hzero,
        longCodePaperRealGaussianFactor, dite_eq_right hzero]
      rw [dite_eq_left hself, dite_eq_left hself]
      rw [longCodePaperRealSplitAssemble_apply_active (q := q) (R := R + 1) k ya yr (.re r),
        longCodePaperRealSplitAssemble_apply_active (q := q) (R := R + 1) k ya (fun _ => 0)
          (.re r)]
    · by_cases hrep : b = r.1
      · rw [longCodePaperRealGaussianFactor, dite_eq_right hzero,
          longCodePaperRealGaussianFactor, dite_eq_right hzero]
        rw [dite_eq_right hself, dite_eq_right hself, dite_eq_left hrep, dite_eq_left hrep]
        rw [longCodePaperRealSplitAssemble_apply_active (q := q) (R := R + 1) k ya yr (.re r),
          longCodePaperRealSplitAssemble_apply_active (q := q) (R := R + 1) k ya (fun _ => 0)
            (.re r)]
        rw [longCodePaperRealSplitAssemble_apply_active (q := q) (R := R + 1) k ya yr
            (.im ⟨r, hself⟩),
          longCodePaperRealSplitAssemble_apply_active (q := q) (R := R + 1) k ya (fun _ => 0)
            (.im ⟨r, hself⟩)]
      · rw [longCodePaperRealGaussianFactor, dite_eq_right hzero,
          longCodePaperRealGaussianFactor, dite_eq_right hzero]
        rw [dite_eq_right hself, dite_eq_right hself, dite_eq_right hrep, dite_eq_right hrep]
        rw [longCodePaperRealSplitAssemble_apply_active (q := q) (R := R + 1) k ya yr (.re r),
          longCodePaperRealSplitAssemble_apply_active (q := q) (R := R + 1) k ya (fun _ => 0)
            (.re r)]
        rw [longCodePaperRealSplitAssemble_apply_active (q := q) (R := R + 1) k ya yr
            (.im ⟨r, hself⟩),
          longCodePaperRealSplitAssemble_apply_active (q := q) (R := R + 1) k ya (fun _ => 0)
            (.im ⟨r, hself⟩)]

theorem sum_activeUnscaled_noisyTailCoeff_mul_gaussian_eq_tailBasisSum_splitAssemble
    {q R : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (xt : LongCodePoint q R)
    (yt : Fin (longCodePaperRealGaussianDim q R) → ℝ)
    (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ) :
    let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
      yt ((longCodePaperRealGaussianEquiv q R)
        (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
    let y :=
      longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
        (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
        yr
    ∑ b : LongCodeValue q,
      longCodePaperRealActiveUnscaled (q := q) η
          (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt) b *
        longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y
      =
    longCodePaperRealChainBasisSumC (q := q) (R := R) Finset.univ k.1
      (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
      xt yt := by
  dsimp
  calc
    ∑ b : LongCodeValue q,
      longCodePaperRealActiveUnscaled (q := q) η
          (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt) b *
        longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k
          (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
            (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
            (fun i =>
              yt ((longCodePaperRealGaussianEquiv q R)
                (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))))
      =
    ∑ b : LongCodeValue q,
      longCodePaperRealActiveUnscaled (q := q) η
          (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt) b *
        longCodePaperRealGaussianFactor (q := q) (R := R + 1)
          (longCodePointInsertAt (q := q) k b 0) k
          (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
            (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
            (fun _ => 0)) := by
          refine Finset.sum_congr rfl ?_
          intro b hb
          rw [longCodePaperRealGaussianFactor_const_splitAssemble_eq_zeroInactive
            (q := q) (R := R) k b yk
            (fun i =>
              yt ((longCodePaperRealGaussianEquiv q R)
                (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2))))]
          rw [← longCodePaperRealGaussianFactor_insertAt_zero_eq_const
            (q := q) (R := R) k b
            (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
              (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
              (fun _ => 0))]
    _ =
    longCodePaperRealChainBasisSumC (q := q) (R := R) Finset.univ k.1
      (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
      xt yt := by
        exact sum_activeUnscaled_noisyTailCoeff_mul_gaussian_eq_tailBasisSum
          (q := q) (R := R) hη k s c xt yt yk

theorem abs_sum_activeUnscaled_noisyTailCoeff_mul_gaussian_eq_abs_tailBasisSum_splitAssemble
    {q R : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (x : LongCodePoint q (R + 1))
    (yt : Fin (longCodePaperRealGaussianDim q R) → ℝ)
    (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ) :
    let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
      yt ((longCodePaperRealGaussianEquiv q R)
        (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
    let y :=
      longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
        (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
        yr
    Complex.abs
      (∑ b : LongCodeValue q,
        longCodePaperRealActiveUnscaled (q := q) η
            (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
              (longCodePointTail (q := q) k x) yt) b *
          longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y)
      =
    Complex.abs
      (longCodePaperRealChainBasisSumC (q := q) (R := R) Finset.univ k.1
        (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
        (longCodePointTail (q := q) k x) yt)
      := by
  dsimp
  simpa using congrArg Complex.abs
    (sum_activeUnscaled_noisyTailCoeff_mul_gaussian_eq_tailBasisSum_splitAssemble
      (q := q) (R := R) hη k s c (longCodePointTail (q := q) k x) yt yk)

theorem measurable_active_noisyTailBasisSum_abs
    {q R : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (xt : LongCodePoint q R)
    (yt : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    Measurable
      (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
        Complex.abs
          (longCodePaperRealChainBasisSumC (q := q) (R := R)
            (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
            (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
            xt yt)) := by
  let A := longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt
  have hcongr :
      (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
        Complex.abs
          (longCodePaperRealChainBasisSumC (q := q) (R := R)
            (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
            (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
            xt yt))
        =
      fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
        |longCodePaperRealGaussianAffineCombo (q := q)
          (longCodePaperRealActiveBase (q := q) A)
          (longCodePaperRealActiveScaledCoeff (q := q) η A)
          (fun j => yk j)| := by
    funext yk
    let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
      yt ((longCodePaperRealGaussianEquiv q R)
        (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
    let y :=
      longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
        (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
        yr
    have hsum :=
      sum_activeUnscaled_noisyTailCoeff_mul_gaussian_eq_tailBasisSum_splitAssemble
        (q := q) (R := R) hη k s c xt yt yk
    have hre :
        Complex.re
          (longCodePaperRealChainBasisSumC (q := q) (R := R)
            (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
            (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
            xt yt)
          =
        longCodePaperRealGaussianAffineCombo (q := q)
          (longCodePaperRealActiveBase (q := q) A)
          (longCodePaperRealActiveScaledCoeff (q := q) η A)
          (fun j => yk j) := by
      rw [← longCodePaperRealChainBasisSumC_noisyGaussianTailCoeff_eq_support
        (q := q) (R := R) η k s c yk xt yt]
      rw [← hsum]
      calc
        Complex.re
            (∑ b : LongCodeValue q,
              longCodePaperRealActiveUnscaled (q := q) η A b *
                longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y)
            =
          longCodePaperRealGaussianAffineCombo (q := q)
            (longCodePaperRealActiveBase (q := q) A)
            (longCodePaperRealActiveScaledCoeff (q := q) η A)
            (longCodePaperRealActiveSlice (q := q) (R := R + 1) k y) := by
              simpa [A] using
                re_sum_mul_longCodePaperRealGaussianFactor_eq_scaledAffine
                  (q := q) (R := R + 1) η A k y
        _ =
          longCodePaperRealGaussianAffineCombo (q := q)
            (longCodePaperRealActiveBase (q := q) A)
            (longCodePaperRealActiveScaledCoeff (q := q) η A)
            (fun j => yk j) := by
              have hvec :
                  longCodePaperRealActiveVec (q := q)
                    (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
                    =
                  fun j => yk j := by
                funext j
                let j0 : Fin (localPaperRealActiveGaussianDim q) := j
                exact congrArg yk
                  ((localPaperRealActiveGaussianEquiv q).apply_symm_apply j0)
              rw [longCodePaperRealActiveSlice_splitAssemble
                (q := q) (R := R + 1) k
                (fun u => yk ((localPaperRealActiveGaussianEquiv q) u)) yr]
              exact congrArg
                (longCodePaperRealGaussianAffineCombo (q := q)
                  (longCodePaperRealActiveBase (q := q) A)
                  (longCodePaperRealActiveScaledCoeff (q := q) η A))
                hvec
    calc
      Complex.abs
          (longCodePaperRealChainBasisSumC (q := q) (R := R)
            (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
            (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
            xt yt)
          =
      |Complex.re
        (longCodePaperRealChainBasisSumC (q := q) (R := R)
          (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
          (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
          xt yt)| := by
            simpa using
              abs_longCodePaperRealChainBasisSumC_eq_abs_re
                (q := q) (R := R)
                (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
                (longCodePaperRealChainNoisyTailSupport_negClosed (q := q) (R := R) k s hs)
                (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                (longCodePaperRealChainNoisyGaussianTailCoeffC_neg_eq_conj
                  (q := q) (R := R) η k s hs c hc yk)
                k.1 xt yt
      _ =
      |longCodePaperRealGaussianAffineCombo (q := q)
        (longCodePaperRealActiveBase (q := q) A)
        (longCodePaperRealActiveScaledCoeff (q := q) η A)
        (fun j => yk j)| := by
            rw [hre]
  rw [hcongr]
  change
    Measurable
      (fun yk : Fin (localPaperRealActiveGaussianDim q) → ℝ =>
        |longCodePaperRealGaussianAffineCombo (q := q)
          (longCodePaperRealActiveBase (q := q) A)
          (longCodePaperRealActiveScaledCoeff (q := q) η A) yk|)
  let n := localPaperRealActiveGaussianDim q
  let a : Fin n → ℝ :=
    fun j =>
      (longCodePaperRealActiveScaledCoeff (q := q) η A)
        ((localPaperRealActiveGaussianEquiv q).symm j)
  have hlin_meas :
      Measurable
        (fun yk : Fin (localPaperRealActiveGaussianDim q) → ℝ =>
          longCodePaperRealGaussianLinearCombo (q := q)
            (longCodePaperRealActiveScaledCoeff (q := q) η A) yk) := by
    have hlinear :
        (fun yk : Fin (localPaperRealActiveGaussianDim q) → ℝ =>
          longCodePaperRealGaussianLinearCombo (q := q)
            (longCodePaperRealActiveScaledCoeff (q := q) η A) yk) =
          Gaussian.linearFunctional a := by
      funext yk
      let yk0 : Fin (longCodePaperRealActiveGaussianDim q) → ℝ := yk
      exact longCodePaperRealGaussianLinearCombo_eq_linearFunctional
        (q := q) (longCodePaperRealActiveScaledCoeff (q := q) η A) yk0
    rw [hlinear]
    exact Gaussian.linearFunctional_measurable a
  simpa [longCodePaperRealGaussianAffineCombo] using
    ((measurable_const.add hlin_meas).abs)

theorem integrable_active_noisyTailBasisSum_cube
    {q R : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (xt : LongCodePoint q R)
    (yt : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    Integrable
      (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
        Complex.abs
          (longCodePaperRealChainBasisSumC (q := q) (R := R)
            (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
            (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
            xt yt) ^ (3 : ℕ))
      (Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)) := by
  let A := longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt
  have hcongr :
      (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
        Complex.abs
          (longCodePaperRealChainBasisSumC (q := q) (R := R)
            (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
            (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
            xt yt) ^ (3 : ℕ))
        =
      fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
        |longCodePaperRealGaussianAffineCombo (q := q)
          (longCodePaperRealActiveBase (q := q) A)
          (longCodePaperRealActiveScaledCoeff (q := q) η A)
          (fun j => yk j)| ^ (3 : ℕ) := by
    funext yk
    let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
      yt ((longCodePaperRealGaussianEquiv q R)
        (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
    let y :=
      longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
        (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
        yr
    have hsum :=
      sum_activeUnscaled_noisyTailCoeff_mul_gaussian_eq_tailBasisSum_splitAssemble
        (q := q) (R := R) hη k s c xt yt yk
    have hre :
        Complex.re
          (longCodePaperRealChainBasisSumC (q := q) (R := R)
            (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
            (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
            xt yt)
          =
        longCodePaperRealGaussianAffineCombo (q := q)
          (longCodePaperRealActiveBase (q := q) A)
          (longCodePaperRealActiveScaledCoeff (q := q) η A)
          (fun j => yk j) := by
      rw [← longCodePaperRealChainBasisSumC_noisyGaussianTailCoeff_eq_support
        (q := q) (R := R) η k s c yk xt yt]
      rw [← hsum]
      calc
        Complex.re
            (∑ b : LongCodeValue q,
              longCodePaperRealActiveUnscaled (q := q) η A b *
                longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y)
            =
          longCodePaperRealGaussianAffineCombo (q := q)
            (longCodePaperRealActiveBase (q := q) A)
            (longCodePaperRealActiveScaledCoeff (q := q) η A)
            (longCodePaperRealActiveSlice (q := q) (R := R + 1) k y) := by
              simpa [A] using
                re_sum_mul_longCodePaperRealGaussianFactor_eq_scaledAffine
                  (q := q) (R := R + 1) η A k y
        _ =
          longCodePaperRealGaussianAffineCombo (q := q)
            (longCodePaperRealActiveBase (q := q) A)
            (longCodePaperRealActiveScaledCoeff (q := q) η A)
            (fun j => yk j) := by
              have hvec :
                  longCodePaperRealActiveVec (q := q)
                    (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
                    =
                  fun j => yk j := by
                funext j
                let j0 : Fin (localPaperRealActiveGaussianDim q) := j
                exact congrArg yk
                  ((localPaperRealActiveGaussianEquiv q).apply_symm_apply j0)
              rw [longCodePaperRealActiveSlice_splitAssemble
                (q := q) (R := R + 1) k
                (fun u => yk ((localPaperRealActiveGaussianEquiv q) u)) yr]
              exact congrArg
                (longCodePaperRealGaussianAffineCombo (q := q)
                  (longCodePaperRealActiveBase (q := q) A)
                  (longCodePaperRealActiveScaledCoeff (q := q) η A))
                hvec
    calc
      Complex.abs
          (longCodePaperRealChainBasisSumC (q := q) (R := R)
            (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
            (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
            xt yt) ^ (3 : ℕ)
          =
      |Complex.re
        (longCodePaperRealChainBasisSumC (q := q) (R := R)
          (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
          (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
          xt yt)| ^ (3 : ℕ) := by
            rw [abs_longCodePaperRealChainBasisSumC_eq_abs_re
              (q := q) (R := R)
              (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
              (longCodePaperRealChainNoisyTailSupport_negClosed (q := q) (R := R) k s hs)
              (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
              (longCodePaperRealChainNoisyGaussianTailCoeffC_neg_eq_conj
                (q := q) (R := R) η k s hs c hc yk)
              k.1 xt yt]
      _ =
      |longCodePaperRealGaussianAffineCombo (q := q)
        (longCodePaperRealActiveBase (q := q) A)
        (longCodePaperRealActiveScaledCoeff (q := q) η A)
        (fun j => yk j)| ^ (3 : ℕ) := by
            rw [hre]
  rw [hcongr]
  change
    Integrable
      (fun yk : Fin (localPaperRealActiveGaussianDim q) → ℝ =>
        |longCodePaperRealGaussianAffineCombo (q := q)
          (longCodePaperRealActiveBase (q := q) A)
          (longCodePaperRealActiveScaledCoeff (q := q) η A) yk| ^ (3 : ℕ))
      (Gaussian.gaussianPi (localPaperRealActiveGaussianDim q))
  simpa [A] using
    integrable_abs_longCodePaperRealGaussianAffineCombo_pow_three
      (q := q)
      (longCodePaperRealActiveBase (q := q) A)
      (longCodePaperRealActiveScaledCoeff (q := q) η A)

theorem gaussianMean_abs_longCodePaperRealChainBasisSumC_succ_le_activeScaledSqMass
    {q R : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (hgauss : MooGaussianPaperRealCoordLocalAffineHypercontractive q η)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (x : LongCodePoint q (R + 1))
    (yt : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
          yt ((longCodePaperRealGaussianEquiv q R)
            (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
        let y :=
          longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
            (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
            yr
        (Complex.abs
          (longCodePaperRealChainBasisSumC (q := q) (R := R + 1) s (k.1 + 1)
            (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β)) x y))
          ^ (3 : ℕ))
      ≤
    (longCodePaperRealActiveScaledSqMass (q := q) η
      (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
        (longCodePointTail (q := q) k x) yt)) ^ (3 / 2 : ℝ) := by
  calc
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
          yt ((longCodePaperRealGaussianEquiv q R)
            (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
        let y :=
          longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
            (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
            yr
        (Complex.abs
          (longCodePaperRealChainBasisSumC (q := q) (R := R + 1) s (k.1 + 1)
            (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β)) x y))
          ^ (3 : ℕ))
      =
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
          yt ((longCodePaperRealGaussianEquiv q R)
            (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
        let y :=
          longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
            (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
            yr
        (Complex.abs
          (longCodePaperRealChainBasisSumC (q := q) (R := R + 1) s (k.1 + 1)
            (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β)) x y)) ^ (3 : ℕ)) := by
          refine Gaussian.gaussianMean_eq_of_pointwise ?_
          intro yk
          let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
            yt ((longCodePaperRealGaussianEquiv q R)
              (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
          let y :=
            longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
              (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
              yr
          rfl
    _ =
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
          yt ((longCodePaperRealGaussianEquiv q R)
            (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
        let y :=
          longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
            (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
            yr
        |Complex.re
          (longCodePaperRealChainBasisSumC (q := q) (R := R + 1) s (k.1 + 1)
            (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β)) x y)| ^ (3 : ℕ)) := by
          refine Gaussian.gaussianMean_eq_of_pointwise ?_
          intro yk
          let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
            yt ((longCodePaperRealGaussianEquiv q R)
              (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
          let y :=
            longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
              (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
              yr
          have habs :=
            abs_longCodePaperRealChainBasisSumC_eq_abs_re
              (q := q) (R := R + 1) s hs
              (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
              (longCodePointConjSymmetric_mul_degreeScale (q := q) (R := R + 1) η hc)
              (k.1 + 1) x y
          simpa [y, yr] using congrArg (fun t : ℝ => t ^ (3 : ℕ)) habs
    _ ≤
    (longCodePaperRealActiveScaledSqMass (q := q) η
      (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
        (longCodePointTail (q := q) k x) yt)) ^ (3 / 2 : ℝ) := by
          simpa using
            gaussianMean_abs_re_longCodePaperRealChainNoisyBasisSumC_succ_le_activeScaledSqMass
              (q := q) (R := R) hη hgauss k s c x yt

theorem avg_abs_longCodePaperRealChainPoly_update_le_activeScaledSqMass
    {q R : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (hdisc : MooUniformQaryPaperRealCoordLocalAffineHypercontractive q η)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (d : ℕ)
    (hsdeg : ∀ β ∈ s, longCodeDegree (q := q) β ≤ d)
    (x : LongCodePoint q (R + 1))
    (y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) :
    let h :=
      longCodeSparseBasisSumR (q := q) (R := R + 1) s c
    Probability.avg (fun a : LongCodeValue q =>
      |longCodePaperRealChainPoly (q := q) (R := R + 1) (1 - η) d h k.1
        (Function.update x k a) y| ^ (3 : ℕ))
      ≤
    (longCodePaperRealActiveScaledSqMass (q := q) η
      (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
        (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y)))
      ^ (3 / 2 : ℝ) := by
  dsimp
  calc
    Probability.avg (fun a : LongCodeValue q =>
      |longCodePaperRealChainPoly (q := q) (R := R + 1) (1 - η) d
        (longCodeSparseBasisSumR (q := q) (R := R + 1) s c) k.1
        (Function.update x k a) y| ^ (3 : ℕ))
        =
    Probability.avg (fun a : LongCodeValue q =>
      |Complex.re
        (longCodePaperRealChainBasisSumC (q := q) (R := R + 1) s k.1
          (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
          (Function.update x k a) y)| ^ (3 : ℕ)) := by
          refine Probability.avg_eq_of_const ?_
          intro a
          have hpoly :
              longCodePaperRealChainBasisSumC (q := q) (R := R + 1) s k.1
                (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
                (Function.update x k a) y
                =
              longCodePaperRealChainPolyC (q := q) (R := R + 1) (1 - η) d
                (longCodeSparseBasisSumR (q := q) (R := R + 1) s c)
                k.1 (Function.update x k a) y := by
                  symm
                  simpa [sub_eq_add_neg] using
                    longCodePaperRealChainPolyC_eq_sparseBasisSum
                      (q := q) (R := R + 1) s hs c hc (1 - η) d hsdeg
                      k.1 (Function.update x k a) y
          calc
            |longCodePaperRealChainPoly (q := q) (R := R + 1) (1 - η) d
                (longCodeSparseBasisSumR (q := q) (R := R + 1) s c) k.1
                (Function.update x k a) y| ^ (3 : ℕ)
                =
            Complex.abs
                (longCodePaperRealChainPolyC (q := q) (R := R + 1) (1 - η) d
                  (longCodeSparseBasisSumR (q := q) (R := R + 1) s c)
                  k.1 (Function.update x k a) y) ^ (3 : ℕ) := by
                    rw [abs_longCodePaperRealChainPoly_eq_cabs
                      (q := q) (R := R + 1) (γ := 1 - η) d
                      (longCodeSparseBasisSumR (q := q) (R := R + 1) s c)
                      k.1 (Function.update x k a) y]
            _ =
            |Complex.re
              (longCodePaperRealChainBasisSumC (q := q) (R := R + 1) s k.1
                (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
                (Function.update x k a) y)| ^ (3 : ℕ) := by
                  rw [← hpoly]
                  simpa using
                    abs_longCodePaperRealChainBasisSumC_eq_abs_re
                      (q := q) (R := R + 1) s hs
                      (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
                      (longCodePointConjSymmetric_mul_degreeScale (q := q) (R := R + 1) η hc)
                      k.1 (Function.update x k a) y
    _ ≤
    (longCodePaperRealActiveScaledSqMass (q := q) η
      (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
        (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y)))
      ^ (3 / 2 : ℝ) := by
          exact avg_abs_re_longCodePaperRealChainNoisyBasisSumC_update_le_activeScaledSqMass
            (q := q) (R := R) hη hdisc k s c x y

theorem gaussianMean_abs_longCodePaperRealChainPoly_succ_le_activeScaledSqMass
    {q R : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (hgauss : MooGaussianPaperRealCoordLocalAffineHypercontractive q η)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (d : ℕ)
    (hsdeg : ∀ β ∈ s, longCodeDegree (q := q) β ≤ d)
    (x : LongCodePoint q (R + 1))
    (yt : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    let h :=
      longCodeSparseBasisSumR (q := q) (R := R + 1) s c
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
          yt ((longCodePaperRealGaussianEquiv q R)
            (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
        let y :=
          longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
            (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
            yr
        |longCodePaperRealChainPoly (q := q) (R := R + 1) (1 - η) d h (k.1 + 1) x y| ^ (3 : ℕ))
      ≤
    (longCodePaperRealActiveScaledSqMass (q := q) η
      (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
        (longCodePointTail (q := q) k x) yt)) ^ (3 / 2 : ℝ) := by
  dsimp
  let A :=
    longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
      (longCodePointTail (q := q) k x) yt
  have hAsymm : ∀ b, A (-b) = Complex.conj (A b) := by
    intro b
    simpa [A] using
      longCodePaperRealChainNoisyTailCoeffC_neg_eq_conj
        (q := q) (R := R) η k s hs c hc
        (longCodePointTail (q := q) k x) yt b
  calc
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
          yt ((longCodePaperRealGaussianEquiv q R)
            (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
        let y :=
          longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
            (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
            yr
        |longCodePaperRealChainPoly (q := q) (R := R + 1) (1 - η) d
          (longCodeSparseBasisSumR (q := q) (R := R + 1) s c)
          (k.1 + 1) x y| ^ (3 : ℕ))
        =
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
          yt ((longCodePaperRealGaussianEquiv q R)
            (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
        let y :=
          longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
            (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
            yr
        Complex.abs
          (longCodePaperRealChainBasisSumC (q := q) (R := R + 1) s (k.1 + 1)
            (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β)) x y) ^ (3 : ℕ)) := by
          refine Gaussian.gaussianMean_eq_of_pointwise ?_
          intro yk
          let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
            yt ((longCodePaperRealGaussianEquiv q R)
              (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
          let y :=
            longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
              (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
              yr
          have hpoly :
              longCodePaperRealChainBasisSumC (q := q) (R := R + 1) s (k.1 + 1)
                (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β)) x y
                =
              longCodePaperRealChainPolyC (q := q) (R := R + 1) (1 - η) d
                (longCodeSparseBasisSumR (q := q) (R := R + 1) s c)
                (k.1 + 1) x y := by
                  symm
                  simpa [sub_eq_add_neg] using
                    longCodePaperRealChainPolyC_eq_sparseBasisSum
                      (q := q) (R := R + 1) s hs c hc (1 - η) d hsdeg
                      (k.1 + 1) x y
          calc
            |longCodePaperRealChainPoly (q := q) (R := R + 1) (1 - η) d
                (longCodeSparseBasisSumR (q := q) (R := R + 1) s c)
                (k.1 + 1) x y| ^ (3 : ℕ)
                =
            Complex.abs
                (longCodePaperRealChainPolyC (q := q) (R := R + 1) (1 - η) d
                  (longCodeSparseBasisSumR (q := q) (R := R + 1) s c)
                  (k.1 + 1) x y) ^ (3 : ℕ) := by
                    rw [abs_longCodePaperRealChainPoly_eq_cabs
                      (q := q) (R := R + 1) (γ := 1 - η) d
                      (longCodeSparseBasisSumR (q := q) (R := R + 1) s c)
                      (k.1 + 1) x y]
            _ =
            Complex.abs
              (longCodePaperRealChainBasisSumC (q := q) (R := R + 1) s (k.1 + 1)
                (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β)) x y) ^ (3 : ℕ) := by
                  rw [hpoly]
    _ =
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
          yt ((longCodePaperRealGaussianEquiv q R)
            (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
        let y :=
          longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
            (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
            yr
        |Complex.re
          (longCodePaperRealChainBasisSumC (q := q) (R := R + 1) s (k.1 + 1)
            (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β)) x y)| ^ (3 : ℕ)) := by
          refine Gaussian.gaussianMean_eq_of_pointwise ?_
          intro yk
          let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
            yt ((longCodePaperRealGaussianEquiv q R)
              (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
          let y :=
            longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
              (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
              yr
          have hsum :
              longCodePaperRealChainBasisSumC (q := q) (R := R + 1) s (k.1 + 1)
                (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β)) x y
                =
              ∑ b : LongCodeValue q,
                A b * longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y := by
                  rw [longCodePaperRealChainNoisyBasisSumC_succ_eq_sum_tailCoeff_mul_activeGaussian
                    (q := q) (R := R) η k s c x y]
                  rw [longCodePointTailGaussian_splitAssemble_eq
                    (q := q) (R := R) k yk yt]
                  simp [A, longCodePaperRealGaussianFactor_insertAt_zero_eq_const]
          calc
            Complex.abs
                (longCodePaperRealChainBasisSumC (q := q) (R := R + 1) s (k.1 + 1)
                  (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β)) x y) ^ (3 : ℕ)
              =
            Complex.abs
                (∑ b : LongCodeValue q,
                  A b * longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y)
                ^ (3 : ℕ) := by rw [hsum]
            _ =
            |Complex.re
              (∑ b : LongCodeValue q,
                A b * longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y)|
                ^ (3 : ℕ) := by
                  simpa using
                    abs_sum_mul_longCodePaperRealGaussianFactor_eq_abs_re_of_symm
                      (q := q) (R := R + 1) A hAsymm k y
            _ =
            |Complex.re
              (longCodePaperRealChainBasisSumC (q := q) (R := R + 1) s (k.1 + 1)
                (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β)) x y)| ^ (3 : ℕ) := by
                  rw [hsum]
    _ ≤
    (longCodePaperRealActiveScaledSqMass (q := q) η A) ^ (3 / 2 : ℝ) := by
          simpa [A] using
            gaussianMean_abs_re_longCodePaperRealChainNoisyBasisSumC_succ_le_activeScaledSqMass
              (q := q) (R := R) hη hgauss k s c x yt

theorem gaussianMean_sq_unscaledTailCoeff_eq_activeScaledSqMass
    {q R : ℕ} [NeZero q] {η : ℝ}
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (x : LongCodePoint q (R + 1))
    (yt : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    let A :=
      longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
        (longCodePointTail (q := q) k x) yt
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
          yt ((longCodePaperRealGaussianEquiv q R)
            (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
        let y :=
          longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
            (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
            yr
        (Complex.re
          (∑ b : LongCodeValue q,
            longCodePaperRealActiveUnscaled (q := q) η A b *
              longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y))
          ^ (2 : ℕ))
      =
    longCodePaperRealActiveScaledSqMass (q := q) η A := by
  dsimp
  exact gaussianMean_sq_re_sum_mul_longCodePaperRealGaussianFactor_unscaled_eq_scaledSqMass
    (q := q) (R := R) η
    (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
      (longCodePointTail (q := q) k x) yt)
    k yt

theorem gaussianMean_sq_tailBasisSum_eq_activeScaledSqMass
    {q R : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (x : LongCodePoint q (R + 1))
    (yt : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    let st :=
      longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s
    let ct :=
      fun yk =>
        longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        (Complex.re
          (longCodePaperRealChainBasisSumC (q := q) (R := R) st k.1 (ct yk)
            (longCodePointTail (q := q) k x) yt)) ^ (2 : ℕ))
      =
    longCodePaperRealActiveScaledSqMass (q := q) η
      (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
        (longCodePointTail (q := q) k x) yt) := by
  dsimp
  calc
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        (Complex.re
          (longCodePaperRealChainBasisSumC (q := q) (R := R)
            (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
            (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
            (longCodePointTail (q := q) k x) yt)) ^ (2 : ℕ))
        =
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        (Complex.re
          (longCodePaperRealChainBasisSumC (q := q) (R := R) Finset.univ k.1
            (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
            (longCodePointTail (q := q) k x) yt)) ^ (2 : ℕ)) := by
          refine Gaussian.gaussianMean_eq_of_pointwise ?_
          intro yk
          congr 1
          rw [longCodePaperRealChainBasisSumC_noisyGaussianTailCoeff_eq_support
            (q := q) (R := R) η k s c yk
            (longCodePointTail (q := q) k x) yt]
    _ =
    longCodePaperRealActiveScaledSqMass (q := q) η
      (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
        (longCodePointTail (q := q) k x) yt) := by
          calc
            Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
              (fun yk =>
                (Complex.re
                  (longCodePaperRealChainBasisSumC (q := q) (R := R) Finset.univ k.1
                    (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                    (longCodePointTail (q := q) k x) yt)) ^ (2 : ℕ))
                =
            Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
              (fun yk =>
                let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
                  yt ((longCodePaperRealGaussianEquiv q R)
                    (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
                let y :=
                  longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
                    (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
                    yr
                (Complex.re
                  (∑ b : LongCodeValue q,
                    longCodePaperRealActiveUnscaled (q := q) η
                        (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
                          (longCodePointTail (q := q) k x) yt) b *
                      longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y))
                  ^ (2 : ℕ)) := by
                    refine Gaussian.gaussianMean_eq_of_pointwise ?_
                    intro yk
                    have hsum :=
                      sum_activeUnscaled_noisyTailCoeff_mul_gaussian_eq_tailBasisSum_splitAssemble
                        (q := q) (R := R) hη k s c
                        (longCodePointTail (q := q) k x) yt yk
                    simpa using congrArg (fun z : ℂ => (Complex.re z) ^ (2 : ℕ)) hsum.symm
            _ = longCodePaperRealActiveScaledSqMass (q := q) η
                (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
                  (longCodePointTail (q := q) k x) yt) := by
                    simpa using
                      gaussianMean_sq_unscaledTailCoeff_eq_activeScaledSqMass
                        (q := q) (R := R) (η := η) k s c x yt

theorem gaussianMean_sq_abs_tailBasisSum_eq_activeScaledSqMass
    {q R : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (x : LongCodePoint q (R + 1))
    (yt : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    let st :=
      longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s
    let ct :=
      fun yk =>
        longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        (Complex.abs
          (longCodePaperRealChainBasisSumC (q := q) (R := R) st k.1 (ct yk)
            (longCodePointTail (q := q) k x) yt)) ^ (2 : ℕ))
      =
    longCodePaperRealActiveScaledSqMass (q := q) η
      (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
        (longCodePointTail (q := q) k x) yt) := by
  dsimp
  calc
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        (Complex.abs
          (longCodePaperRealChainBasisSumC (q := q) (R := R)
            (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
            (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
            (longCodePointTail (q := q) k x) yt)) ^ (2 : ℕ))
        =
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        (Complex.re
          (longCodePaperRealChainBasisSumC (q := q) (R := R)
            (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
            (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
            (longCodePointTail (q := q) k x) yt)) ^ (2 : ℕ)) := by
          refine Gaussian.gaussianMean_eq_of_pointwise ?_
          intro yk
          let z :=
            longCodePaperRealChainBasisSumC (q := q) (R := R)
              (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
              (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
              (longCodePointTail (q := q) k x) yt
          have hz : Complex.abs z = |Complex.re z| := by
            dsimp [z]
            simpa using
              abs_longCodePaperRealChainBasisSumC_eq_abs_re
                (q := q) (R := R)
                (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
                (longCodePaperRealChainNoisyTailSupport_negClosed (q := q) (R := R) k s hs)
                (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
                (longCodePaperRealChainNoisyGaussianTailCoeffC_neg_eq_conj
                  (q := q) (R := R) η k s hs c hc yk)
                k.1
                (longCodePointTail (q := q) k x) yt
          calc
            (Complex.abs z) ^ (2 : ℕ) = |Complex.re z| ^ (2 : ℕ) := by rw [hz]
            _ = (Complex.re z) ^ (2 : ℕ) := by
              simp [pow_two]
    _ =
    longCodePaperRealActiveScaledSqMass (q := q) η
      (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
        (longCodePointTail (q := q) k x) yt) := by
          exact gaussianMean_sq_tailBasisSum_eq_activeScaledSqMass
            (q := q) (R := R) hη k s c x yt

end

end UniqueGames.ConstantRegime
