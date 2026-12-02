import UniqueGames.ConstantRegime.RealChain.NoisyJoin.ActiveCoeff
import UniqueGames.ConstantRegime.RealChain.Basis.Symmetry
import UniqueGames.LongCodeMOO.RealChain.MixedBasis
import UniqueGames.ConstantRegime.RealChain.SymmetricReconstruction
import Gaussian.Measure.MeanComplex

/-!
# UniqueGames.ConstantRegime.RealChain.NoisyJoin.TailFamily

Tail coefficient family for the recursive noisy join proof.

For a fixed active Gaussian slice `yk`, the active-character Gaussian combination coming from the
tail coefficients can be re-expanded as a tail chain basis sum with a `yk`-dependent coefficient
family on `LongCodePoint q R`.
-/

namespace UniqueGames.ConstantRegime

open Gaussian
open scoped BigOperators

noncomputable section

lemma longCodePaperRealActiveUnscaled_noisyTailCoeff_apply
    {q R : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (xt : LongCodePoint q R)
    (yt : Fin (longCodePaperRealGaussianDim q R) → ℝ)
    (b : LongCodeValue q) :
    longCodePaperRealActiveUnscaled (q := q) η
      (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt) b
      =
    ∑ β : LongCodePoint q R,
      if _h : longCodePointInsertAt (q := q) k b β ∈ s then
        ((((η ^ longCodeDegree (q := q) (R := R) β : ℝ) : ℂ) *
          c (longCodePointInsertAt (q := q) k b β))) *
          longCodePaperRealChainBasisC (q := q) (R := R) k.1 β xt yt
      else 0 := by
  by_cases hb : b = 0
  · subst hb
    simp [longCodePaperRealActiveUnscaled, longCodePaperRealChainNoisyTailCoeffC]
  · simp [longCodePaperRealActiveUnscaled, longCodePaperRealChainNoisyTailCoeffC, hb]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro β hβ
    by_cases hmem : longCodePointInsertAt (q := q) k b β ∈ s
    · have hη' : (η : ℂ) ≠ 0 := by exact_mod_cast hη
      simp only [hmem, ↓reduceIte]
      rw [inv_mul_eq_iff_eq_mul₀ hη']
      ring
    · simp [hmem]

def longCodePaperRealChainNoisyGaussianTailCoeffC
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ) :
    LongCodePoint q R → ℂ :=
  fun β =>
    ∑ b : LongCodeValue q,
      if _h : longCodePointInsertAt (q := q) k b β ∈ s then
        ((((η ^ longCodeDegree (q := q) (R := R) β : ℝ) : ℂ) *
          c (longCodePointInsertAt (q := q) k b β))) *
          longCodePaperRealGaussianFactor (q := q) (R := R + 1)
            (longCodePointInsertAt (q := q) k b 0) k
            (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
              (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
              (fun _ => 0))
      else 0

def longCodePaperRealChainGaussianTailCoeffC
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ) :
    LongCodePoint q R → ℂ :=
  fun β =>
    ∑ b : LongCodeValue q,
      if _h : longCodePointInsertAt (q := q) k b β ∈ s then
        c (longCodePointInsertAt (q := q) k b β) *
          longCodePaperRealGaussianFactor (q := q) (R := R + 1)
            (longCodePointInsertAt (q := q) k b 0) k
            (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
              (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
              (fun _ => 0))
      else 0

theorem longCodePaperRealChainNoisyGaussianTailCoeffC_eq
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ)
    (β : LongCodePoint q R) :
    longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk β
      =
    (((η ^ longCodeDegree (q := q) (R := R) β : ℝ) : ℂ) *
      longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk β) := by
  unfold longCodePaperRealChainNoisyGaussianTailCoeffC
    longCodePaperRealChainGaussianTailCoeffC
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro b hb
  by_cases hmem : longCodePointInsertAt (q := q) k b β ∈ s
  · simp [hmem, mul_assoc, mul_left_comm, mul_comm]
  · simp [hmem]

def longCodePaperRealChainNoisyTailSupport
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1))) : Finset (LongCodePoint q R) :=
  Finset.univ.filter (fun β : LongCodePoint q R =>
    ∃ b : LongCodeValue q, longCodePointInsertAt (q := q) k b β ∈ s)

theorem mem_longCodePaperRealChainNoisyTailSupport
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (β : LongCodePoint q R) :
    β ∈ longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s
      ↔
    ∃ b : LongCodeValue q, longCodePointInsertAt (q := q) k b β ∈ s := by
  simp [longCodePaperRealChainNoisyTailSupport]

theorem longCodePaperRealChainNoisyTailSupport_negClosed
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s) :
    LongCodePointNegClosed
      (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) := by
  intro β
  rw [mem_longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s β,
    mem_longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s (-β)]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨-b, ?_⟩
    have hneg : -(longCodePointInsertAt (q := q) k b β) ∈ s := (hs _).1 hb
    simpa [longCodePointInsertAt_neg] using hneg
  · rintro ⟨b, hb⟩
    refine ⟨-b, ?_⟩
    have hneg : -(longCodePointInsertAt (q := q) k b (-β)) ∈ s := (hs _).1 hb
    have hEq :
        longCodePointInsertAt (q := q) k (-b) β =
          -(longCodePointInsertAt (q := q) k b (-β)) := by
      simpa using longCodePointInsertAt_neg (q := q) (R := R) k b (-β)
    rw [hEq]
    exact hneg

theorem longCodePaperRealChainNoisyGaussianTailCoeffC_zero_of_not_mem_support
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ)
    (β : LongCodePoint q R)
    (hβ : β ∉ longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) :
    longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk β = 0 := by
  unfold longCodePaperRealChainNoisyGaussianTailCoeffC
  refine Finset.sum_eq_zero ?_
  intro b hb
  have hmem : ¬ longCodePointInsertAt (q := q) k b β ∈ s := by
    intro h
    exact hβ ((mem_longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s β).2 ⟨b, h⟩)
  simp [hmem]

theorem longCodePaperRealChainNoisyTailSupport_degree_le
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (d : ℕ)
    (hsdeg : ∀ α ∈ s, longCodeDegree (q := q) α ≤ d)
    {β : LongCodePoint q R}
    (hβ : β ∈ longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) :
    longCodeDegree (q := q) β ≤ d := by
  rcases (mem_longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s β).1 hβ with ⟨b, hb⟩
  have hfull : longCodeDegree (q := q) (longCodePointInsertAt (q := q) k b β) ≤ d := hsdeg _ hb
  by_cases hb0 : b = 0
  · simpa [hb0] using hfull
  · rw [longCodeDegree_insertAt_nonzero (q := q) (R := R) k b hb0] at hfull
    exact le_trans (Nat.le_succ _) hfull

lemma longCodePaperRealChainGaussianTailCoeffC_neg_eq_conj_aux
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ)
    (β : LongCodePoint q R) :
    longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk (-β)
      =
    Complex.conj
      (longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk β) := by
  unfold longCodePaperRealChainGaussianTailCoeffC
  rw [Complex.conj_sum]
  refine Finset.sum_bij (fun b _ => -b) ?_ ?_ ?_ ?_
  · intro b hb
    simp
  · intro b hβ b' hβ' hEq
    simpa using congrArg Neg.neg hEq
  · intro b hb
    refine ⟨-b, by simp, by simp⟩
  · intro b hb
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
      have hfactor :
          longCodePaperRealGaussianFactor (q := q) (R := R + 1)
              (longCodePointInsertAt (q := q) k b 0) k
              (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
                (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
                (fun _ => 0))
            =
          Complex.conj
            (longCodePaperRealGaussianFactor (q := q) (R := R + 1)
              (longCodePointInsertAt (q := q) k (-b) 0) k
              (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
                (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
                (fun _ => 0))) := by
        have hEq :
            longCodePointInsertAt (q := q) k b 0 =
              -(longCodePointInsertAt (q := q) k (-b) 0) := by
          simpa using longCodePointInsertAt_neg (q := q) (R := R) k (-b) 0
        rw [hEq]
        exact longCodePaperRealGaussianFactor_neg_eq_conj (q := q) (R := R + 1)
          (longCodePointInsertAt (q := q) k (-b) 0) k
          (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
            (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
            (fun _ => 0))
      simp [hmem, hmemNeg, hc', hfactor, Complex.conj_mul]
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

theorem longCodePaperRealChainNoisyGaussianTailCoeffC_neg_eq_conj
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ)
    (β : LongCodePoint q R) :
    longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk (-β)
      =
    Complex.conj
      (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk β) := by
  calc
    longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk (-β)
        =
      (((η ^ longCodeDegree (q := q) (R := R) (-β) : ℝ) : ℂ) *
        longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk (-β)) := by
          rw [longCodePaperRealChainNoisyGaussianTailCoeffC_eq]
    _ =
      (((η ^ longCodeDegree (q := q) (R := R) β : ℝ) : ℂ) *
        Complex.conj
          (longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk β)) := by
            rw [longCodeDegree_neg,
              longCodePaperRealChainGaussianTailCoeffC_neg_eq_conj_aux (q := q) (R := R)
                k s hs c hc yk β]
    _ =
      Complex.conj
        ((((η ^ longCodeDegree (q := q) (R := R) β : ℝ) : ℂ) *
          longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk β)) := by
            simp [Complex.conj_mul, Complex.conj_ofReal]
    _ =
      Complex.conj
        (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk β) := by
          rw [longCodePaperRealChainNoisyGaussianTailCoeffC_eq]

theorem longCodePaperRealChainGaussianTailCoeffC_zero_of_not_mem_support
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ)
    (β : LongCodePoint q R)
    (hβ : β ∉ longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) :
    longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk β = 0 := by
  unfold longCodePaperRealChainGaussianTailCoeffC
  refine Finset.sum_eq_zero ?_
  intro b hb
  have hmem : ¬ longCodePointInsertAt (q := q) k b β ∈ s := by
    intro h
    exact hβ ((mem_longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s β).2 ⟨b, h⟩)
  simp [hmem]

theorem longCodePaperRealChainGaussianTailCoeffC_neg_eq_conj
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q (R + 1) → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ)
    (β : LongCodePoint q R) :
    longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk (-β)
      =
    Complex.conj
      (longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk β) := by
  exact longCodePaperRealChainGaussianTailCoeffC_neg_eq_conj_aux (q := q) (R := R)
    k s hs c hc yk β

theorem longCodePaperRealChainBasisSumC_noisyGaussianTailCoeff_eq_support
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ)
    (xt : LongCodePoint q R)
    (yt : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainBasisSumC (q := q) (R := R) Finset.univ k.1
      (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
      xt yt
      =
    longCodePaperRealChainBasisSumC (q := q) (R := R)
      (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) k.1
      (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
      xt yt := by
  let f : LongCodePoint q R → ℂ := fun β =>
    longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk β *
      longCodePaperRealChainBasisC (q := q) (R := R) k.1 β xt yt
  change Finset.sum Finset.univ f =
    Finset.sum (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s) f
  symm
  refine Finset.sum_subset (by intro β hβ; simp) ?_
  intro β hβuniv hβnot
  simp [longCodePaperRealChainNoisyGaussianTailCoeffC_zero_of_not_mem_support
    (q := q) (R := R) η k s c yk β hβnot]

theorem sum_activeUnscaled_noisyTailCoeff_mul_gaussian_eq_tailBasisSum
    {q R : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (xt : LongCodePoint q R)
    (yt : Fin (longCodePaperRealGaussianDim q R) → ℝ)
    (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ) :
    let A :=
      longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt
    ∑ b : LongCodeValue q,
      longCodePaperRealActiveUnscaled (q := q) η A b *
        longCodePaperRealGaussianFactor (q := q) (R := R + 1)
          (longCodePointInsertAt (q := q) k b 0) k
          (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
            (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
            (fun _ => 0))
      =
    longCodePaperRealChainBasisSumC (q := q) (R := R) Finset.univ k.1
      (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
      xt yt := by
  dsimp [longCodePaperRealChainNoisyGaussianTailCoeffC]
  calc
    ∑ b : LongCodeValue q,
      longCodePaperRealActiveUnscaled (q := q) η
          (longCodePaperRealChainNoisyTailCoeffC (q := q) (R := R) η k s c xt yt) b *
        longCodePaperRealGaussianFactor (q := q) (R := R + 1)
          (longCodePointInsertAt (q := q) k b 0) k
          (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
            (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
            (fun _ => 0))
        =
    ∑ b : LongCodeValue q,
      (∑ β : LongCodePoint q R,
        if h : longCodePointInsertAt (q := q) k b β ∈ s then
          ((((η ^ longCodeDegree (q := q) (R := R) β : ℝ) : ℂ) *
            c (longCodePointInsertAt (q := q) k b β))) *
            longCodePaperRealChainBasisC (q := q) (R := R) k.1 β xt yt
        else 0) *
        longCodePaperRealGaussianFactor (q := q) (R := R + 1)
          (longCodePointInsertAt (q := q) k b 0) k
          (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
            (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
            (fun _ => 0)) := by
          refine Finset.sum_congr rfl ?_
          intro b hb
          rw [longCodePaperRealActiveUnscaled_noisyTailCoeff_apply
            (q := q) (R := R) hη k s c xt yt b]
    _ =
    ∑ β : LongCodePoint q R,
      (∑ b : LongCodeValue q,
        if h : longCodePointInsertAt (q := q) k b β ∈ s then
          ((((η ^ longCodeDegree (q := q) (R := R) β : ℝ) : ℂ) *
            c (longCodePointInsertAt (q := q) k b β))) *
            longCodePaperRealGaussianFactor (q := q) (R := R + 1)
              (longCodePointInsertAt (q := q) k b 0) k
              (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
                (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
                (fun _ => 0))
        else 0) *
        longCodePaperRealChainBasisC (q := q) (R := R) k.1 β xt yt := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro β hβ
          refine Finset.sum_congr rfl ?_
          intro b hb
          by_cases hmem : longCodePointInsertAt (q := q) k b β ∈ s
          · simp [hmem, mul_assoc, mul_comm]
          · simp [hmem]
    _ =
    longCodePaperRealChainBasisSumC (q := q) (R := R) Finset.univ k.1
      (longCodePaperRealChainNoisyGaussianTailCoeffC (q := q) (R := R) η k s c yk)
      xt yt := by
          unfold longCodePaperRealChainBasisSumC longCodePaperRealChainNoisyGaussianTailCoeffC
          refine Finset.sum_congr rfl ?_
          intro β hβ
          ring

theorem gaussianMean_sum_normSq_longCodePaperRealChainGaussianTailCoeffC_eq_sum_normSq
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ) :
    Gaussian.gaussianMeanC (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        ((∑ β : LongCodePoint q R,
          Complex.normSq
            (longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk β)) : ℂ))
      =
    Finset.sum s (fun α => (Complex.normSq (c α) : ℂ)) := by
  let μ : MeasureTheory.Measure (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) :=
    MeasureTheory.Measure.pi
      (fun _ : Fin (longCodePaperRealActiveGaussianDim q) => ProbabilityTheory.gaussianReal 0 1)
  have houter_int :
      ∀ β ∈ (Finset.univ : Finset (LongCodePoint q R)),
        MeasureTheory.Integrable
          (fun yk =>
            ((Complex.normSq
              (longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk β)) : ℂ))
          μ := by
    intro β hβ
    let t :
        LongCodeValue q →
          (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) → ℂ :=
      fun b yk =>
        if h : longCodePointInsertAt (q := q) k b β ∈ s then
          c (longCodePointInsertAt (q := q) k b β) *
            longCodePaperRealGaussianFactor (q := q) (R := R + 1)
              (longCodePointInsertAt (q := q) k b 0) k
              (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
                (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
                (fun _ => 0))
        else 0
    have ht :
        ∀ yk,
          longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk β
            =
          ∑ b : LongCodeValue q, t b yk := by
      intro yk
      simp [t, longCodePaperRealChainGaussianTailCoeffC]
    have hprod_int :
        ∀ b ∈ (Finset.univ : Finset (LongCodeValue q)),
          ∀ b' ∈ (Finset.univ : Finset (LongCodeValue q)),
            MeasureTheory.Integrable (fun yk => Complex.conj (t b yk) * t b' yk) μ := by
      intro b hb b' hb'
      by_cases hmem : longCodePointInsertAt (q := q) k b β ∈ s
      · by_cases hmem' : longCodePointInsertAt (q := q) k b' β ∈ s
        · have hint :=
            UniqueGames.integrable_activeVec_longCodePaperRealGaussianFactor_mul_conj
              (q := q) (R := R + 1) k
              (longCodePointInsertAt (q := q) k b' 0)
              (longCodePointInsertAt (q := q) k b 0)
          have hraw :=
            ((hint.const_mul (Complex.conj (c (longCodePointInsertAt (q := q) k b β)))).const_mul
              (c (longCodePointInsertAt (q := q) k b' β)))
          have hfun :
              (fun yk =>
                c (longCodePointInsertAt (q := q) k b' β) *
                  (Complex.conj (c (longCodePointInsertAt (q := q) k b β)) *
                    (longCodePaperRealGaussianFactor (q := q) (R := R + 1)
                        (longCodePointInsertAt (q := q) k b' 0) k
                        (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
                          (fun u => yk ((longCodePaperRealActiveGaussianEquiv q) u))
                          (fun _ => 0)) *
                      (starRingEnd ℂ)
                        (longCodePaperRealGaussianFactor (q := q) (R := R + 1)
                          (longCodePointInsertAt (q := q) k b 0) k
                          (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
                            (fun u => yk ((longCodePaperRealActiveGaussianEquiv q) u))
                            (fun _ => 0))))))
                =
              (fun yk => Complex.conj (t b yk) * t b' yk) := by
            funext yk
            simp only [t, hmem, hmem', ↓reduceDIte, map_mul,
              localPaperRealActiveGaussianDim, longCodePaperRealActiveGaussianDim,
              localPaperRealActiveGaussianEquiv, longCodePaperRealActiveGaussianEquiv]
            ring!
          exact hfun ▸ hraw
        · simp [t, hmem, hmem', μ]
      · simp [t, hmem, μ]
    have hsum_int :
        MeasureTheory.Integrable
          (fun yk =>
            ∑ b : LongCodeValue q,
              ∑ b' : LongCodeValue q, Complex.conj (t b yk) * t b' yk)
          μ := by
      refine MeasureTheory.integrable_finsetSum _ ?_
      intro b hb
      exact MeasureTheory.integrable_finsetSum _ (fun b' hb' => hprod_int b hb b' hb')
    refine hsum_int.congr ?_
    filter_upwards with yk
    calc
      (∑ b : LongCodeValue q,
          ∑ b' : LongCodeValue q, Complex.conj (t b yk) * t b' yk)
          = ∑ b' : LongCodeValue q, ∑ b : LongCodeValue q, Complex.conj (t b yk) * t b' yk := by
              rw [Finset.sum_comm]
      _ = ∑ b' : LongCodeValue q, (∑ b : LongCodeValue q, Complex.conj (t b yk)) * t b' yk := by
            refine Finset.sum_congr rfl ?_
            intro b' hb'
            rw [Finset.sum_mul]
      _ = (∑ b : LongCodeValue q, Complex.conj (t b yk)) * (∑ b : LongCodeValue q, t b yk) := by
            rw [Finset.mul_sum]
      _ = Complex.conj (∑ b : LongCodeValue q, t b yk) * (∑ b : LongCodeValue q, t b yk) := by
            rw [Complex.conj_sum]
      _ = ((Complex.normSq
            (longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk β)) : ℂ) := by
            rw [ht yk, Complex.normSq_eq_conj_mul_self]
  unfold Gaussian.gaussianMeanC
  rw [MeasureTheory.integral_finsetSum _ houter_int]
  calc
    ∑ β : LongCodePoint q R,
      ∫ yk,
        ((Complex.normSq
          (longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk β)) : ℂ)
          ∂μ
      =
    ∑ β : LongCodePoint q R,
      ∑ b : LongCodeValue q,
        if h : longCodePointInsertAt (q := q) k b β ∈ s then
          (Complex.normSq (c (longCodePointInsertAt (q := q) k b β)) : ℂ)
        else 0 := by
          refine Finset.sum_congr rfl ?_
          intro β hβ
          let t :
              LongCodeValue q →
                (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) → ℂ :=
            fun b yk =>
              if h : longCodePointInsertAt (q := q) k b β ∈ s then
                c (longCodePointInsertAt (q := q) k b β) *
                  longCodePaperRealGaussianFactor (q := q) (R := R + 1)
                    (longCodePointInsertAt (q := q) k b 0) k
                    (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
                      (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
                      (fun _ => 0))
              else 0
          have ht :
              ∀ yk,
                longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk β
                  =
                ∑ b : LongCodeValue q, t b yk := by
            intro yk
            simp [t, longCodePaperRealChainGaussianTailCoeffC]
          have hprod_int :
              ∀ b ∈ (Finset.univ : Finset (LongCodeValue q)),
                ∀ b' ∈ (Finset.univ : Finset (LongCodeValue q)),
                  MeasureTheory.Integrable (fun yk => Complex.conj (t b yk) * t b' yk) μ := by
            intro b hb b' hb'
            by_cases hmem : longCodePointInsertAt (q := q) k b β ∈ s
            · by_cases hmem' : longCodePointInsertAt (q := q) k b' β ∈ s
              · have hint :=
                  UniqueGames.integrable_activeVec_longCodePaperRealGaussianFactor_mul_conj
                    (q := q) (R := R + 1) k
                    (longCodePointInsertAt (q := q) k b' 0)
                    (longCodePointInsertAt (q := q) k b 0)
                have hraw :=
                  ((hint.const_mul
                      (Complex.conj (c (longCodePointInsertAt (q := q) k b β)))).const_mul
                    (c (longCodePointInsertAt (q := q) k b' β)))
                have hfun :
                    (fun yk =>
                      c (longCodePointInsertAt (q := q) k b' β) *
                        (Complex.conj (c (longCodePointInsertAt (q := q) k b β)) *
                          (longCodePaperRealGaussianFactor (q := q) (R := R + 1)
                              (longCodePointInsertAt (q := q) k b' 0) k
                              (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
                                (fun u => yk ((longCodePaperRealActiveGaussianEquiv q) u))
                                (fun _ => 0)) *
                            (starRingEnd ℂ)
                              (longCodePaperRealGaussianFactor (q := q) (R := R + 1)
                                (longCodePointInsertAt (q := q) k b 0) k
                                (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
                                  (fun u => yk ((longCodePaperRealActiveGaussianEquiv q) u))
                                  (fun _ => 0))))))
                      =
                    (fun yk => Complex.conj (t b yk) * t b' yk) := by
                  funext yk
                  simp only [t, hmem, hmem', ↓reduceDIte, map_mul,
                    localPaperRealActiveGaussianDim, longCodePaperRealActiveGaussianDim,
                    localPaperRealActiveGaussianEquiv, longCodePaperRealActiveGaussianEquiv]
                  ring!
                exact hfun ▸ hraw
              · simp [t, hmem, hmem', μ]
            · simp [t, hmem, μ]
          calc
            ∫ yk,
                ((Complex.normSq
                  (longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk β)) : ℂ)
                ∂μ
                =
            ∫ yk, Complex.conj (∑ b : LongCodeValue q, t b yk) * (∑ b : LongCodeValue q, t b yk)
              ∂μ := by
                    refine MeasureTheory.integral_congr_ae ?_
                    filter_upwards with yk
                    rw [ht yk, Complex.normSq_eq_conj_mul_self]
            _ =
            ∫ yk,
              ∑ b : LongCodeValue q,
                ∑ b' : LongCodeValue q, Complex.conj (t b yk) * t b' yk
              ∂μ := by
                    refine MeasureTheory.integral_congr_ae ?_
                    filter_upwards with yk
                    rw [Complex.conj_sum, Finset.mul_sum]
                    simp_rw [Finset.sum_mul]
                    rw [Finset.sum_comm]
            _ =
            ∑ b : LongCodeValue q,
              ∑ b' : LongCodeValue q,
                ∫ yk, Complex.conj (t b yk) * t b' yk ∂μ := by
                        rw [MeasureTheory.integral_finsetSum _ (by
                          intro b hb
                          exact MeasureTheory.integrable_finsetSum _ (fun b' hb' => hprod_int b hb b' hb'))]
                        refine Finset.sum_congr rfl ?_
                        intro b hb
                        rw [MeasureTheory.integral_finsetSum _ (by
                          intro b' hb'
                          exact hprod_int b hb b' hb')]
            _ =
            ∑ b : LongCodeValue q,
              ∑ b' : LongCodeValue q,
                if hb : longCodePointInsertAt (q := q) k b β ∈ s then
                  if hb' : longCodePointInsertAt (q := q) k b' β ∈ s then
                    Complex.conj (c (longCodePointInsertAt (q := q) k b β)) *
                      c (longCodePointInsertAt (q := q) k b' β) *
                      (if b = b' then 1 else 0)
                  else 0
                else 0 := by
                    refine Finset.sum_congr rfl ?_
                    intro b hb
                    refine Finset.sum_congr rfl ?_
                    intro b' hb'
                    by_cases hmem : longCodePointInsertAt (q := q) k b β ∈ s
                    · by_cases hmem' : longCodePointInsertAt (q := q) k b' β ∈ s
                      · let F :
                            (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) → ℂ :=
                          fun yk =>
                            longCodePaperRealGaussianFactor (q := q) (R := R + 1)
                                (longCodePointInsertAt (q := q) k b' 0) k
                                (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
                                  (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
                                  (fun _ => 0)) *
                              Complex.conj
                                (longCodePaperRealGaussianFactor (q := q) (R := R + 1)
                                  (longCodePointInsertAt (q := q) k b 0) k
                                  (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
                                    (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
                                    (fun _ => 0)))
                        let K : ℂ :=
                          c (longCodePointInsertAt (q := q) k b' β) *
                            Complex.conj (c (longCodePointInsertAt (q := q) k b β))
                        have hconst :
                            (∫ yk, Complex.conj (t b yk) * t b' yk ∂μ)
                              =
                            K * ∫ yk, F yk ∂μ := by
                          calc
                            ∫ yk, Complex.conj (t b yk) * t b' yk ∂μ
                                =
                            ∫ yk, K * F yk ∂μ := by
                                    refine MeasureTheory.integral_congr_ae ?_
                                    filter_upwards with yk
                                    simp [F, K, t, hmem, hmem', Complex.conj_mul, mul_assoc,
                                      mul_left_comm, mul_comm]
                            _ =
                            K * ∫ yk, F yk ∂μ := by
                                  simpa using
                                    (MeasureTheory.integral_const_mul (μ := μ) (r := K) (f := F))
                        rw [hconst]
                        have hgauss :
                            ∫ yk, F yk ∂μ =
                            if b = b' then 1 else 0 := by
                          have hactive :
                              ∫ ya : LongCodePaperRealCoord q → ℝ,
                                  F (longCodePaperRealActiveVec (q := q) ya)
                                ∂(MeasureTheory.Measure.pi
                                    (fun _ : LongCodePaperRealCoord q => ProbabilityTheory.gaussianReal 0 1))
                                =
                              if b = b' then 1 else 0 := by
                            have hF :
                                (fun ya : LongCodePaperRealCoord q → ℝ =>
                                  F (longCodePaperRealActiveVec (q := q) ya))
                                  =
                                (fun ya : LongCodePaperRealCoord q → ℝ =>
                                  longCodePaperRealGaussianFactor (q := q) (R := R + 1)
                                      (longCodePointInsertAt (q := q) k b' 0) k
                                      (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k ya
                                        (fun _ => 0)) *
                                    Complex.conj
                                      (longCodePaperRealGaussianFactor (q := q) (R := R + 1)
                                        (longCodePointInsertAt (q := q) k b 0) k
                                        (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k ya
                                          (fun _ => 0)))) := by
                              funext ya
                              have hya :
                                  (fun u =>
                                    ya ((longCodePaperRealActiveGaussianEquiv q).symm
                                      ((localPaperRealActiveGaussianEquiv q) u)))
                                    =
                                  ya := by
                                funext u
                                change ya ((Fintype.equivFin (LongCodePaperRealCoord q)).symm
                                  ((Fintype.equivFin (LongCodePaperRealCoord q)) u)) = ya u
                                simp
                              simp [F, longCodePaperRealActiveVec, hya]
                            rw [hF]
                            simpa [eq_comm] using
                              (integral_active_longCodePaperRealGaussianFactor_mul_conj_eq_ite
                                (q := q) (R := R + 1) k
                                (longCodePointInsertAt (q := q) k b' 0)
                                (longCodePointInsertAt (q := q) k b 0))
                          have hmean :
                              Gaussian.gaussianMeanC (longCodePaperRealActiveGaussianDim q)
                                F
                                =
                              if b = b' then 1 else 0 := by
                            rw [← integral_gaussianPi_active_eq_gaussianMeanC (q := q)]
                            exact hactive
                          simpa [Gaussian.gaussianMeanC, μ] using hmean
                        rw [hgauss]
                        have hs :
                            (if hb : longCodePointInsertAt (q := q) k b β ∈ s then
                              if hb' : longCodePointInsertAt (q := q) k b' β ∈ s then
                                Complex.conj (c (longCodePointInsertAt (q := q) k b β)) *
                                  c (longCodePointInsertAt (q := q) k b' β) *
                                  (if b = b' then 1 else 0)
                              else 0
                            else 0)
                              =
                            Complex.conj (c (longCodePointInsertAt (q := q) k b β)) *
                              c (longCodePointInsertAt (q := q) k b' β) *
                              (if b = b' then 1 else 0) := by
                          simp [hmem, hmem']
                        rw [hs]
                        by_cases hbb' : b = b'
                        · subst hbb'
                          simp [K, mul_left_comm, mul_comm]
                        · simp [K, hbb', mul_left_comm, mul_comm]
                      · have hs :
                            (if hb : longCodePointInsertAt (q := q) k b β ∈ s then
                              if hb' : longCodePointInsertAt (q := q) k b' β ∈ s then
                                Complex.conj (c (longCodePointInsertAt (q := q) k b β)) *
                                  c (longCodePointInsertAt (q := q) k b' β) *
                                  (if b = b' then 1 else 0)
                              else 0
                            else 0)
                              = 0 := by
                          simp [hmem, hmem']
                        rw [hs]
                        simp [t, hmem, hmem']
                    · have hs :
                          (if hb : longCodePointInsertAt (q := q) k b β ∈ s then
                            if hb' : longCodePointInsertAt (q := q) k b' β ∈ s then
                              Complex.conj (c (longCodePointInsertAt (q := q) k b β)) *
                                c (longCodePointInsertAt (q := q) k b' β) *
                                (if b = b' then 1 else 0)
                            else 0
                          else 0)
                            = 0 := by
                        simp [hmem]
                      rw [hs]
                      simp [t, hmem]
            _ =
            ∑ b : LongCodeValue q,
              if h : longCodePointInsertAt (q := q) k b β ∈ s then
                (Complex.normSq (c (longCodePointInsertAt (q := q) k b β)) : ℂ)
              else 0 := by
                  refine Finset.sum_congr rfl ?_
                  intro b hb
                  by_cases hmem : longCodePointInsertAt (q := q) k b β ∈ s
                  · trans
                      ∑ b' : LongCodeValue q,
                        if b = b' then
                          (Complex.normSq (c (longCodePointInsertAt (q := q) k b β)) : ℂ)
                        else 0
                    · refine Finset.sum_congr rfl ?_
                      intro b' hb'
                      by_cases hmem' : longCodePointInsertAt (q := q) k b' β ∈ s
                      · by_cases hbb' : b = b'
                        · subst hbb'
                          simp [hmem, Complex.normSq_eq_conj_mul_self]
                        · simp [hmem, hmem', hbb']
                      · by_cases hbb' : b = b'
                        · subst hbb'
                          exact False.elim (hmem' hmem)
                        · simp [hmem, hmem', hbb']
                    · rw [Finset.sum_eq_single b]
                      · simp [hmem, Complex.normSq_eq_conj_mul_self]
                      · intro b' hb' hb'ne
                        by_cases hbb' : b = b'
                        · exact False.elim (hb'ne hbb'.symm)
                        · simp [hbb']
                      · intro hbnot
                        exact False.elim (hbnot hb)
                  · simp [hmem]
    _ =
    ∑ p : LongCodeValue q × LongCodePoint q R,
      if longCodePointInsertAt (q := q) k p.1 p.2 ∈ s then
        (Complex.normSq (c (longCodePointInsertAt (q := q) k p.1 p.2)) : ℂ)
      else 0 := by
        have hprod :
            (∑ β : LongCodePoint q R,
                ∑ b : LongCodeValue q,
                  if h : longCodePointInsertAt (q := q) k b β ∈ s then
                    (Complex.normSq (c (longCodePointInsertAt (q := q) k b β)) : ℂ)
                  else 0)
              =
            ∑ p : LongCodePoint q R × LongCodeValue q,
              if longCodePointInsertAt (q := q) k p.2 p.1 ∈ s then
                (Complex.normSq (c (longCodePointInsertAt (q := q) k p.2 p.1)) : ℂ)
              else 0 := by
          simpa using
            (Fintype.sum_prod_type
              (fun p : LongCodePoint q R × LongCodeValue q =>
                if longCodePointInsertAt (q := q) k p.2 p.1 ∈ s then
                  (Complex.normSq (c (longCodePointInsertAt (q := q) k p.2 p.1)) : ℂ)
                else 0)).symm
        rw [hprod]
        convert
          (Equiv.sum_comp
            (Equiv.prodComm (LongCodePoint q R) (LongCodeValue q)).symm
            (g := fun p : LongCodePoint q R × LongCodeValue q =>
              if longCodePointInsertAt (q := q) k p.2 p.1 ∈ s then
                (Complex.normSq (c (longCodePointInsertAt (q := q) k p.2 p.1)) : ℂ)
              else 0)).symm using 1
        all_goals rfl
    _ =
    ∑ α,
      if α ∈ s then (Complex.normSq (c α) : ℂ) else 0 := by
        symm
        simpa using
          (sum_longCodePoint_eq_sum_split_active (q := q) (R := R) k
            (fun α : LongCodePoint q (R + 1) =>
              if α ∈ s then (Complex.normSq (c α) : ℂ) else 0))
    _ = Finset.sum s (fun α => (Complex.normSq (c α) : ℂ)) := by
        simp

theorem gaussianMean_sum_normSq_longCodePaperRealChainGaussianTailCoeffC_eq_sum_normSq_real
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ) :
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        ∑ β : LongCodePoint q R,
          Complex.normSq
            (longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk β))
      =
    Finset.sum s (fun α => Complex.normSq (c α)) := by
  apply Complex.ofReal_injective
  rw [← Gaussian.gaussianMeanC_ofReal]
  simpa using
    gaussianMean_sum_normSq_longCodePaperRealChainGaussianTailCoeffC_eq_sum_normSq
      (q := q) (R := R) k s c

lemma integrable_sum_normSq_longCodePaperRealChainGaussianTailCoeffC
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ) :
    MeasureTheory.Integrable
      (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
        ∑ β : LongCodePoint q R,
          Complex.normSq
            (longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk β))
      (Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)) := by
  let μ : MeasureTheory.Measure (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) :=
    Gaussian.gaussianPi (longCodePaperRealActiveGaussianDim q)
  have houter_int :
      ∀ β ∈ (Finset.univ : Finset (LongCodePoint q R)),
        MeasureTheory.Integrable
          (fun yk =>
            ((Complex.normSq
              (longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk β)) : ℂ))
          μ := by
    intro β hβ
    let t :
        LongCodeValue q →
          (Fin (longCodePaperRealActiveGaussianDim q) → ℝ) → ℂ :=
      fun b yk =>
        if h : longCodePointInsertAt (q := q) k b β ∈ s then
          c (longCodePointInsertAt (q := q) k b β) *
            longCodePaperRealGaussianFactor (q := q) (R := R + 1)
              (longCodePointInsertAt (q := q) k b 0) k
              (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
                (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
                (fun _ => 0))
        else 0
    have ht :
        ∀ yk,
          longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk β
            =
          ∑ b : LongCodeValue q, t b yk := by
      intro yk
      simp [t, longCodePaperRealChainGaussianTailCoeffC]
    have hprod_int :
        ∀ b ∈ (Finset.univ : Finset (LongCodeValue q)),
          ∀ b' ∈ (Finset.univ : Finset (LongCodeValue q)),
            MeasureTheory.Integrable (fun yk => Complex.conj (t b yk) * t b' yk) μ := by
      intro b hb b' hb'
      by_cases hmem : longCodePointInsertAt (q := q) k b β ∈ s
      · by_cases hmem' : longCodePointInsertAt (q := q) k b' β ∈ s
        · have hint :=
            UniqueGames.integrable_activeVec_longCodePaperRealGaussianFactor_mul_conj
              (q := q) (R := R + 1) k
              (longCodePointInsertAt (q := q) k b' 0)
              (longCodePointInsertAt (q := q) k b 0)
          have hraw :=
            ((hint.const_mul (Complex.conj (c (longCodePointInsertAt (q := q) k b β)))).const_mul
              (c (longCodePointInsertAt (q := q) k b' β)))
          have hfun :
              (fun yk =>
                c (longCodePointInsertAt (q := q) k b' β) *
                  (Complex.conj (c (longCodePointInsertAt (q := q) k b β)) *
                    (longCodePaperRealGaussianFactor (q := q) (R := R + 1)
                        (longCodePointInsertAt (q := q) k b' 0) k
                        (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
                          (fun u => yk ((longCodePaperRealActiveGaussianEquiv q) u))
                          (fun _ => 0)) *
                      (starRingEnd ℂ)
                        (longCodePaperRealGaussianFactor (q := q) (R := R + 1)
                          (longCodePointInsertAt (q := q) k b 0) k
                          (longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
                            (fun u => yk ((longCodePaperRealActiveGaussianEquiv q) u))
                            (fun _ => 0))))))
                =
              (fun yk => Complex.conj (t b yk) * t b' yk) := by
            funext yk
            simp only [t, hmem, hmem', ↓reduceDIte, map_mul,
              localPaperRealActiveGaussianDim, longCodePaperRealActiveGaussianDim,
              localPaperRealActiveGaussianEquiv, longCodePaperRealActiveGaussianEquiv]
            ring!
          exact hfun ▸ hraw
        · simp [t, hmem, hmem', μ]
      · simp [t, hmem, μ]
    have hsum_int :
        MeasureTheory.Integrable
          (fun yk =>
            ∑ b : LongCodeValue q,
              ∑ b' : LongCodeValue q, Complex.conj (t b yk) * t b' yk)
          μ := by
      refine MeasureTheory.integrable_finsetSum _ ?_
      intro b hb
      exact MeasureTheory.integrable_finsetSum _ (fun b' hb' => hprod_int b hb b' hb')
    refine hsum_int.congr ?_
    filter_upwards with yk
    calc
      (∑ b : LongCodeValue q,
          ∑ b' : LongCodeValue q, Complex.conj (t b yk) * t b' yk)
          = ∑ b' : LongCodeValue q, ∑ b : LongCodeValue q, Complex.conj (t b yk) * t b' yk := by
              rw [Finset.sum_comm]
      _ = ∑ b' : LongCodeValue q, (∑ b : LongCodeValue q, Complex.conj (t b yk)) * t b' yk := by
            refine Finset.sum_congr rfl ?_
            intro b' hb'
            rw [Finset.sum_mul]
      _ = (∑ b : LongCodeValue q, Complex.conj (t b yk)) * (∑ b' : LongCodeValue q, t b' yk) := by
            rw [Finset.mul_sum]
      _ = Complex.conj (∑ b : LongCodeValue q, t b yk) * (∑ b' : LongCodeValue q, t b' yk) := by
            rw [Complex.conj_sum]
      _ = ((Complex.normSq
            (longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk β)) : ℂ) := by
            rw [ht yk, Complex.normSq_eq_conj_mul_self]
  have hsumC :
      MeasureTheory.Integrable
        (fun yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ =>
          ∑ β : LongCodePoint q R,
            ((Complex.normSq
              (longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk β)) : ℂ))
        μ := by
    refine MeasureTheory.integrable_finsetSum _ ?_
    intro β hβ
    exact houter_int β hβ
  simpa [μ] using hsumC.re

theorem sum_normSq_longCodePaperRealChainGaussianTailCoeffC_eq_support
    {q R : ℕ} [NeZero q]
    (k : Fin (R + 1))
    (s : Finset (LongCodePoint q (R + 1)))
    (c : LongCodePoint q (R + 1) → ℂ)
    (yk : Fin (longCodePaperRealActiveGaussianDim q) → ℝ) :
    ∑ β : LongCodePoint q R,
      Complex.normSq
        (longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk β)
      =
    Finset.sum (longCodePaperRealChainNoisyTailSupport (q := q) (R := R) k s)
      (fun β =>
        Complex.normSq
          (longCodePaperRealChainGaussianTailCoeffC (q := q) (R := R) k s c yk β)) := by
  symm
  refine Finset.sum_subset (by intro β hβ; simp) ?_
  intro β hβuniv hβnot
  simp [longCodePaperRealChainGaussianTailCoeffC_zero_of_not_mem_support
    (q := q) (R := R) k s c yk β hβnot]

end

end UniqueGames.ConstantRegime
