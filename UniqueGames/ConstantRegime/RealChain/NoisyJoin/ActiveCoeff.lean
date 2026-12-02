import UniqueGames.ConstantRegime.RealChain.Basis.Split
import UniqueGames.LongCodeMOO.RealChain.Ensemble.ActiveCharExpansion
import UniqueGames.LongCodeMOO.RealChain.Conjugation
import UniqueGames.ConstantRegime.RealChain.SymmetryData

/-!
# UniqueGames.ConstantRegime.RealChain.NoisyJoin.ActiveCoeff

Coefficient-side one-coordinate decomposition of the noisy real-chain basis sum.

For a fixed active coordinate `k`, this file isolates the tail coefficient attached to each active
value `b`. The full noisy basis sum is then the finite sum of these tail coefficients times the
active discrete character.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

def longCodePaperRealChainNoisyTailCoeffC
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (xt : LongCodePoint q R)
    (yt : Fin (longCodePaperRealGaussianDim q R) → ℝ)
    (b : LongCodeValue q) : ℂ :=
  ∑ β : LongCodePoint q R,
    if _h : longCodePointInsertAt (q := q) k b β ∈ s then
      (((((if b = 0 then 1 else η) * η ^ longCodeDegree (q := q) (R := R) β : ℝ) : ℂ) *
        c (longCodePointInsertAt (q := q) k b β))) *
        longCodePaperRealChainBasisC (q := q) (R := R) k.1 β xt yt
    else 0

theorem longCodePaperRealChainNoisyTailCoeffC_neg_eq_conj
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (xt : LongCodePoint q R)
    (yt : Fin (longCodePaperRealGaussianDim q R) → ℝ)
    (b : LongCodeValue q) :
    longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt (-b)
      =
    Complex.conj (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt b) := by
  unfold longCodePaperRealChainNoisyTailCoeffC
  rw [Complex.conj_sum]
  refine Finset.sum_bij (fun β _ => -β) ?_ ?_ ?_ ?_
  · intro β hβ
    simp
  · intro β hβ β' hβ' hEq
    simpa using congrArg Neg.neg hEq
  · intro β hβ
    refine ⟨-β, by simp, by simp⟩
  · intro β hβ
    by_cases hmem : longCodePointInsertAt (q := q) k b (-β) ∈ s
    · have hmemNeg : longCodePointInsertAt (q := q) k (-b) β ∈ s := by
        have hneg : -(longCodePointInsertAt (q := q) k b (-β)) ∈ s := (hs _).1 hmem
        have hEq :
            longCodePointInsertAt (q := q) k (-b) β =
              -(longCodePointInsertAt (q := q) k b (-β)) := by
          simpa using longCodePointInsertAt_neg (q := q) (R := R) k b (-β)
        rw [hEq]
        exact hneg
      have hc' :
          c (longCodePointInsertAt (q := q) k (-b) β) =
            Complex.conj (c (longCodePointInsertAt (q := q) k b (-β))) := by
        have hEq :
            longCodePointInsertAt (q := q) k (-b) β =
              -(longCodePointInsertAt (q := q) k b (-β)) := by
          simpa using longCodePointInsertAt_neg (q := q) (R := R) k b (-β)
        rw [hEq]
        exact hc (longCodePointInsertAt (q := q) k b (-β))
      simp [hmem, hmemNeg, hc', longCodeDegree_neg,
        Complex.conj_mul, Complex.conj_ofReal,
        longCodePaperRealChainBasisC_neg_eq_conj, mul_left_comm, mul_comm]
    · have hmemNeg : ¬ longCodePointInsertAt (q := q) k (-b) β ∈ s := by
        intro h
        have hpos : -(longCodePointInsertAt (q := q) k (-b) β) ∈ s := (hs _).1 h
        have hpos' : longCodePointInsertAt (q := q) k b (-β) ∈ s := by
          have hEq :
              -(longCodePointInsertAt (q := q) k (-b) β) =
                longCodePointInsertAt (q := q) k b (-β) := by
            simpa using
              (longCodePointInsertAt_neg (q := q) (R := R) k (-b) β).symm
          rw [hEq] at hpos
          exact hpos
        exact hmem hpos'
      simp [hmem, hmemNeg]

theorem longCodePaperRealChainNoisyBasisSumC_eq_sum_tailCoeff_mul_active
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (x : LongCodePoint q (R + 1))
    (y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) :
    longCodePaperRealChainBasisSumC (q := q) (R := R + 1) s k.1
      (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β)) x y
      =
    ∑ b : LongCodeValue q,
      longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
        (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y) b *
      ZMod.stdAddChar (N := q) (b * x k) := by
  rw [longCodePaperRealChainNoisyBasisSumC_split_active (q := q) (R := R) η k s c x y]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro b hb
  have hdisc :
      ∀ β : LongCodePoint q R,
        longCodePaperDiscreteFactor (q := q) (R := R + 1)
          (longCodePointInsertAt (q := q) k b β) k x
          =
        ZMod.stdAddChar (N := q) (b * x k) := by
    intro β
    simp [longCodePaperDiscreteFactor, longCodePointInsertAt]
  let χ : ℂ := ZMod.stdAddChar (N := q) (b * x k)
  let G : LongCodePoint q R → ℂ := fun β =>
    if h : longCodePointInsertAt (q := q) k b β ∈ s then
      (((((if b = 0 then 1 else η) * η ^ longCodeDegree (q := q) (R := R) β : ℝ) : ℂ) *
          c (longCodePointInsertAt (q := q) k b β)) *
        longCodePaperRealChainBasisC (q := q) (R := R) k.1 β
          (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y)) *
        longCodePaperDiscreteFactor (q := q) (R := R + 1)
          (longCodePointInsertAt (q := q) k b β) k x
    else 0
  let F : LongCodePoint q R → ℂ := fun β =>
    if h : longCodePointInsertAt (q := q) k b β ∈ s then
      (((((if b = 0 then 1 else η) * η ^ longCodeDegree (q := q) (R := R) β : ℝ) : ℂ) *
          c (longCodePointInsertAt (q := q) k b β)) *
        longCodePaperRealChainBasisC (q := q) (R := R) k.1 β
          (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y))
    else 0
  have hsplit :
      (∑ β : LongCodePoint q R, G β) =
      ∑ β : LongCodePoint q R, F β * χ := by
    refine Finset.sum_congr rfl ?_
    intro β hβ
    by_cases hmem : longCodePointInsertAt (q := q) k b β ∈ s
    · simp [G, F, χ, hmem, hdisc β, mul_assoc]
    · simp [G, F, χ, hmem]
  calc
    (∑ β : LongCodePoint q R, G β) = ∑ β : LongCodePoint q R, F β * χ := hsplit
    _ = (∑ β : LongCodePoint q R, F β) * χ := by
      rw [← Finset.sum_mul]
    _ = _ := by
      simp [longCodePaperRealChainNoisyTailCoeffC, F, χ]

theorem longCodePaperRealChainNoisyBasisSumC_succ_eq_sum_tailCoeff_mul_activeGaussian
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (x : LongCodePoint q (R + 1))
    (y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) :
    longCodePaperRealChainBasisSumC (q := q) (R := R + 1) s (k.1 + 1)
      (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β)) x y
      =
    ∑ b : LongCodeValue q,
      longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
        (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y) b *
      longCodePaperRealGaussianFactor (q := q) (R := R + 1)
        (longCodePointInsertAt (q := q) k b 0) k y := by
  unfold longCodePaperRealChainBasisSumC
  rw [show
    ∑ β ∈ s, (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β)) β *
      longCodePaperRealChainBasisC (q := q) (R := R + 1) (k.1 + 1) β x y
      =
    ∑ β : LongCodePoint q (R + 1),
      if hβ : β ∈ s then
        ((((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β) *
          longCodePaperRealChainBasisC (q := q) (R := R + 1) (k.1 + 1) β x y)
      else 0 by
    simp]
  rw [sum_longCodePoint_eq_sum_split_active (q := q) (R := R) k
    (fun β : LongCodePoint q (R + 1) =>
      if hβ : β ∈ s then
        ((((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β) *
          longCodePaperRealChainBasisC (q := q) (R := R + 1) (k.1 + 1) β x y)
      else 0)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro b hb
  have hgauss :
      ∀ β : LongCodePoint q R,
        longCodePaperRealGaussianFactor (q := q) (R := R + 1)
          (longCodePointInsertAt (q := q) k b β) k y
          =
        longCodePaperRealGaussianFactor (q := q) (R := R + 1)
          (longCodePointInsertAt (q := q) k b 0) k y := by
    intro β
    simp [longCodePaperRealGaussianFactor, longCodePointInsertAt]
  let χ : ℂ :=
    longCodePaperRealGaussianFactor (q := q) (R := R + 1)
      (longCodePointInsertAt (q := q) k b 0) k y
  let F : LongCodePoint q R → ℂ := fun β =>
    if hmem : longCodePointInsertAt (q := q) k b β ∈ s then
      (((((if b = 0 then 1 else η) * η ^ longCodeDegree (q := q) (R := R) β : ℝ) : ℂ) *
          c (longCodePointInsertAt (q := q) k b β)) *
        longCodePaperRealChainBasisC (q := q) (R := R) k.1 β
          (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y))
    else 0
  have hsplit :
      (∑ β : LongCodePoint q R,
        if hmem : longCodePointInsertAt (q := q) k b β ∈ s then
          ((((η ^ longCodeDegree (q := q) (R := R + 1)
              (longCodePointInsertAt (q := q) k b β) : ℝ) : ℂ) *
            c (longCodePointInsertAt (q := q) k b β)) *
            longCodePaperRealChainBasisC (q := q) (R := R + 1) (k.1 + 1)
              (longCodePointInsertAt (q := q) k b β) x y)
        else 0)
        =
      ∑ β : LongCodePoint q R, F β * χ := by
    refine Finset.sum_congr rfl ?_
    intro β hβ
    by_cases hmem : longCodePointInsertAt (q := q) k b β ∈ s
    · by_cases hb0 : b = 0
      · subst b
        simp [F, χ, hmem, hgauss,
          longCodePaperRealChainBasisC_insertAt_succ_eq_tail_mul_gaussian,
          mul_assoc, mul_left_comm, mul_comm]
      · rw [longCodeDegree_insertAt_nonzero (q := q) (R := R) k b hb0 β]
        simp [F, χ, hmem, hb0, hgauss, pow_succ,
          longCodePaperRealChainBasisC_insertAt_succ_eq_tail_mul_gaussian,
          mul_assoc, mul_left_comm, mul_comm]
    · simp [F, χ, hmem]
  calc
    (∑ β : LongCodePoint q R,
      if hmem : longCodePointInsertAt (q := q) k b β ∈ s then
        (((((η ^ longCodeDegree (q := q) (R := R + 1)
            (longCodePointInsertAt (q := q) k b β) : ℝ) : ℂ) *
          c (longCodePointInsertAt (q := q) k b β)) *
          longCodePaperRealChainBasisC (q := q) (R := R + 1) (k.1 + 1)
            (longCodePointInsertAt (q := q) k b β) x y))
      else 0)
      = ∑ β : LongCodePoint q R, F β * χ := hsplit
    _ = (∑ β : LongCodePoint q R, F β) * χ := by
      rw [← Finset.sum_mul]
    _ = _ := by
      simp [longCodePaperRealChainNoisyTailCoeffC, F, χ]

theorem re_longCodePaperRealChainNoisyBasisSumC_eq_activeAffine
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (x : LongCodePoint q (R + 1))
    (y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) :
    Complex.re
      (longCodePaperRealChainBasisSumC (q := q) (R := R + 1) s k.1
        (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β)) x y)
      =
    longCodePaperRealCoordAffineCombo (q := q)
      (longCodePaperRealActiveBase (q := q)
        (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
          (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y)))
      (longCodePaperRealActiveCoeff (q := q)
        (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
          (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y)))
      (x k) := by
  rw [longCodePaperRealChainNoisyBasisSumC_eq_sum_tailCoeff_mul_active
    (q := q) (R := R) η k s c x y]
  simpa [longCodePaperRealChainNoisyTailCoeffC] using
    re_sum_mul_longCodeValueChar_eq_affine (q := q)
      (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
        (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y))
      (x k)

theorem avg_abs_re_longCodePaperRealChainNoisyBasisSumC_update_le_activeScaledSqMass
    {q R : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (hdisc : MooUniformQaryPaperRealCoordLocalAffineHypercontractive q η)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (x : LongCodePoint q (R + 1))
    (y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) :
    Probability.avg (fun a : LongCodeValue q =>
      |Complex.re
        (longCodePaperRealChainBasisSumC (q := q) (R := R + 1) s k.1
          (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
          (Function.update x k a) y)| ^ (3 : ℕ))
      ≤
    (longCodePaperRealActiveScaledSqMass (q := q) η
      (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
        (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y)))
      ^ (3 / 2 : ℝ) := by
  let A :=
    longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
      (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y)
  have hlocal :=
    hdisc
      (longCodePaperRealActiveBase (q := q) A)
      (longCodePaperRealActiveScaledCoeff (q := q) η A)
  calc
    Probability.avg (fun a : LongCodeValue q =>
      |Complex.re
        (longCodePaperRealChainBasisSumC (q := q) (R := R + 1) s k.1
          (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
          (Function.update x k a) y)| ^ (3 : ℕ))
        =
    Probability.avg (fun a : LongCodeValue q =>
      |longCodePaperRealCoordAffineCombo (q := q)
        (longCodePaperRealActiveBase (q := q) A)
        (fun u => η * longCodePaperRealActiveScaledCoeff (q := q) η A u) a| ^ (3 : ℕ)) := by
          refine Probability.avg_eq_of_const ?_
          intro a
          have htail :
              longCodePointTail (q := q) k (Function.update x k a)
                =
              longCodePointTail (q := q) k x := by
            funext j
            simp [longCodePointTail, Function.update, Fin.succAbove_ne]
          rw [re_longCodePaperRealChainNoisyBasisSumC_eq_activeAffine
            (q := q) (R := R) η k s c (Function.update x k a) y]
          simp only [Function.update_self]
          rw [show
              longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
                (longCodePointTail (q := q) k (Function.update x k a))
                (longCodePointTailGaussian (q := q) k y)
                =
              A by
                simp [A, htail]]
          have hcombo :
              longCodePaperRealCoordAffineCombo (q := q)
                (longCodePaperRealActiveBase (q := q) A)
                (longCodePaperRealActiveCoeff (q := q) A) a
                =
              longCodePaperRealCoordAffineCombo (q := q)
                (longCodePaperRealActiveBase (q := q) A)
                (fun u => η * longCodePaperRealActiveScaledCoeff (q := q) η A u) a := by
            unfold longCodePaperRealCoordAffineCombo longCodePaperRealCoordLinearCombo
            congr 1
            refine Finset.sum_congr rfl ?_
            intro u hu
            unfold longCodePaperRealActiveScaledCoeff
            field_simp [hη]
          rw [hcombo]
    _ ≤
    ((longCodePaperRealActiveBase (q := q) A) ^ (2 : ℕ) +
      ∑ u : LongCodePaperRealCoord q,
        (longCodePaperRealActiveScaledCoeff (q := q) η A u) ^ (2 : ℕ)) ^ (3 / 2 : ℝ) := by
          simpa using hlocal
    _ = (longCodePaperRealActiveScaledSqMass (q := q) η A) ^ (3 / 2 : ℝ) := by
          rfl

theorem re_longCodePaperRealChainNoisyBasisSumC_succ_eq_activeGaussianAffine
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (x : LongCodePoint q (R + 1))
    (y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) :
    Complex.re
      (longCodePaperRealChainBasisSumC (q := q) (R := R + 1) s (k.1 + 1)
        (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β)) x y)
      =
    longCodePaperRealGaussianAffineCombo (q := q)
      (longCodePaperRealActiveBase (q := q)
        (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
          (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y)))
      (longCodePaperRealActiveCoeff (q := q)
        (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
          (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y)))
      (longCodePaperRealActiveSlice (q := q) (R := R + 1) k y) := by
  classical
  let A : LongCodeValue q → ℂ :=
    longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
      (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y)
  rw [longCodePaperRealChainNoisyBasisSumC_succ_eq_sum_tailCoeff_mul_activeGaussian
    (q := q) (R := R) η k s c x y]
  have hfactor :
      ∀ b : LongCodeValue q,
        longCodePaperRealGaussianFactor (q := q) (R := R + 1)
            (longCodePointInsertAt (q := q) k b 0) k y
          =
        longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y := by
    intro b
    unfold longCodePaperRealGaussianFactor
    simp [longCodePointInsertAt]
  have hsum :
      (∑ b : LongCodeValue q,
        A b *
          longCodePaperRealGaussianFactor (q := q) (R := R + 1)
            (longCodePointInsertAt (q := q) k b 0) k y)
        =
      ∑ b : LongCodeValue q,
        A b *
          longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y := by
    refine Finset.sum_congr rfl ?_
    intro b hb
    rw [hfactor b]
  rw [show
      (∑ b : LongCodeValue q,
        longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
          (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y) b *
        longCodePaperRealGaussianFactor (q := q) (R := R + 1)
          (longCodePointInsertAt (q := q) k b 0) k y)
        =
      (∑ b : LongCodeValue q,
        A b *
          longCodePaperRealGaussianFactor (q := q) (R := R + 1)
            (longCodePointInsertAt (q := q) k b 0) k y) by
        simp [A]]
  rw [hsum]
  simpa [A] using
    re_sum_mul_longCodePaperRealGaussianFactor_eq_affine
      (q := q) (R := R + 1) A k y

theorem gaussianMean_abs_re_longCodePaperRealChainNoisyBasisSumC_succ_le_activeScaledSqMass
    {q R : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (hgauss : MooGaussianPaperRealCoordLocalAffineHypercontractive q η)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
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
        |Complex.re
          (longCodePaperRealChainBasisSumC (q := q) (R := R + 1) s (k.1 + 1)
            (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β)) x y)| ^ (3 : ℕ))
      ≤
    (longCodePaperRealActiveScaledSqMass (q := q) η
      (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
        (longCodePointTail (q := q) k x) yt)) ^ (3 / 2 : ℝ) := by
  let A :=
    longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
      (longCodePointTail (q := q) k x) yt
  let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
    yt ((longCodePaperRealGaussianEquiv q R)
      (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
  have hlocal := gaussianMean_abs_affine_of_activeChar_le_scaledSqMass
    (q := q) hη hgauss A
  calc
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        let y :=
          longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
            (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
            yr
        |Complex.re
          (longCodePaperRealChainBasisSumC (q := q) (R := R + 1) s (k.1 + 1)
            (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β)) x y)| ^ (3 : ℕ))
        =
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        |longCodePaperRealGaussianAffineCombo (q := q)
          (longCodePaperRealActiveBase (q := q) A)
          (longCodePaperRealActiveCoeff (q := q) A)
          (fun j => yk j)| ^ (3 : ℕ)) := by
          refine Gaussian.gaussianMean_eq_of_pointwise ?_
          intro yk
          let y :=
            longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
              (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
              yr
          have hpoint :=
            re_longCodePaperRealChainNoisyBasisSumC_succ_eq_activeGaussianAffine
              (q := q) (R := R) η k s c x y
          have htail :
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
          have hA :
              longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
                (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y)
                =
              A := by
            simp [A, htail]
          have hvec :
              longCodePaperRealActiveSlice (q := q) (R := R + 1) k y = fun j => yk j := by
            rw [longCodePaperRealActiveSlice_splitAssemble
              (q := q) (R := R + 1) k
              (fun u => yk ((localPaperRealActiveGaussianEquiv q) u)) yr]
            funext j
            let j0 : Fin (localPaperRealActiveGaussianDim q) := j
            exact congrArg yk ((localPaperRealActiveGaussianEquiv q).apply_symm_apply j0)
          calc
            |Complex.re
              (longCodePaperRealChainBasisSumC (q := q) (R := R + 1) s (k.1 + 1)
                (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β)) x y)| ^ (3 : ℕ)
                =
            |longCodePaperRealGaussianAffineCombo (q := q)
              (longCodePaperRealActiveBase (q := q)
                (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
                  (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y)))
              (longCodePaperRealActiveCoeff (q := q)
                (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
                  (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y)))
              (longCodePaperRealActiveSlice (q := q) (R := R + 1) k y)| ^ (3 : ℕ) := by
                  exact congrArg (fun t : ℝ => |t| ^ (3 : ℕ)) hpoint
            _ =
            |longCodePaperRealGaussianAffineCombo (q := q)
              (longCodePaperRealActiveBase (q := q) A)
              (longCodePaperRealActiveCoeff (q := q) A)
              (fun j => yk j)| ^ (3 : ℕ) := by
                  have hcoeff :
                      longCodePaperRealGaussianAffineCombo (q := q)
                        (longCodePaperRealActiveBase (q := q)
                          (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
                            (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y)))
                        (longCodePaperRealActiveCoeff (q := q)
                          (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
                            (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y)))
                        (longCodePaperRealActiveSlice (q := q) (R := R + 1) k y)
                        =
                      longCodePaperRealGaussianAffineCombo (q := q)
                        (longCodePaperRealActiveBase (q := q) A)
                        (longCodePaperRealActiveCoeff (q := q) A)
                        (longCodePaperRealActiveSlice (q := q) (R := R + 1) k y) := by
                    simp [A, htail]
                  have hslice :
                      longCodePaperRealGaussianAffineCombo (q := q)
                        (longCodePaperRealActiveBase (q := q) A)
                        (longCodePaperRealActiveCoeff (q := q) A)
                        (longCodePaperRealActiveSlice (q := q) (R := R + 1) k y)
                        =
                      longCodePaperRealGaussianAffineCombo (q := q)
                        (longCodePaperRealActiveBase (q := q) A)
                        (longCodePaperRealActiveCoeff (q := q) A)
                        (fun j => yk j) := by
                    exact congrArg
                      (longCodePaperRealGaussianAffineCombo (q := q)
                        (longCodePaperRealActiveBase (q := q) A)
                        (longCodePaperRealActiveCoeff (q := q) A))
                      hvec
                  calc
                    |longCodePaperRealGaussianAffineCombo (q := q)
                      (longCodePaperRealActiveBase (q := q)
                        (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
                          (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y)))
                      (longCodePaperRealActiveCoeff (q := q)
                        (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c
                          (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y)))
                      (longCodePaperRealActiveSlice (q := q) (R := R + 1) k y)| ^ (3 : ℕ)
                        =
                    |longCodePaperRealGaussianAffineCombo (q := q)
                      (longCodePaperRealActiveBase (q := q) A)
                      (longCodePaperRealActiveCoeff (q := q) A)
                      (longCodePaperRealActiveSlice (q := q) (R := R + 1) k y)| ^ (3 : ℕ) := by
                          exact congrArg (fun t : ℝ => |t| ^ (3 : ℕ)) hcoeff
                    _ =
                    |longCodePaperRealGaussianAffineCombo (q := q)
                      (longCodePaperRealActiveBase (q := q) A)
                      (longCodePaperRealActiveCoeff (q := q) A)
                      (fun j => yk j)| ^ (3 : ℕ) := by
                          exact congrArg (fun t : ℝ => |t| ^ (3 : ℕ)) hslice
    _ ≤ (longCodePaperRealActiveScaledSqMass (q := q) η A) ^ (3 / 2 : ℝ) := by
          change
            Gaussian.gaussianMean (localPaperRealActiveGaussianDim q)
              (fun y =>
                |longCodePaperRealGaussianAffineCombo (q := q)
                  (longCodePaperRealActiveBase (q := q) A)
                  (fun u => longCodePaperRealActiveCoeff (q := q) A u) y| ^ (3 : ℕ))
              ≤
            (longCodePaperRealActiveScaledSqMass (q := q) η A) ^ (3 / 2 : ℝ)
          exact hlocal

end

end UniqueGames.ConstantRegime
