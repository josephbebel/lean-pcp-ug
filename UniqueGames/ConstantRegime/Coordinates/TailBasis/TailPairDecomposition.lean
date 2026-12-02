import UniqueGames.ConstantRegime.Coordinates.Active.TailCoeffSymmetry
import UniqueGames.ConstantRegime.RealChain.Basis.Split
import UniqueGames.LongCodeMOO.RealChain.Conjugation

/-!
# UniqueGames.ConstantRegime.Coordinates.TailBasis.TailPairDecomposition

Exact decomposition of the paired full-support real-chain basis sum.

The unconditional Wolff theorem now controls the paired support / paired coefficient class on the
corrected real-chain side. This file isolates the exact lower object that appears after splitting
along the active coordinate:

* the full paired-support sum rewrites as a sum over active values `b = ±a`;
* each active branch is a one-sided tail sum on the corrected real-chain tail basis;
* the `-b` branch is the complex conjugate of the `b` branch.

So the remaining cubic bridge is no longer opaque: it is a transfer from this one-sided
real-chain tail sum to the downstream paper-coordinate one-sided tail-basis sum.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators ComplexConjugate

noncomputable section

theorem mem_longCodePaperCoordinateTailPairSupport_insertAt_iff
    {q R : ℕ} [NeZero q]
    (d : ℕ)
    (k : Fin (R + 1))
    (a : LongCodePaperGaussianLabel q)
    (b : LongCodeValue q)
    (β : LongCodePoint q R) :
    longCodePointInsertAt (q := q) k b β
        ∈ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a
      ↔
    (b = a.1 ∨ b = -a.1) ∧ longCodeDegree (q := q) β < d := by
  constructor
  · intro hmem
    rcases Finset.mem_filter.mp hmem with ⟨_, hactive, hdeg⟩
    rw [longCodePointInsertAt_apply_self (q := q) (R := R) k b β] at hactive
    have hb0 : b ≠ 0 := by
      rcases hactive with hb | hb
      · simpa [hb] using a.2
      · simpa [hb] using neg_ne_zero.mpr a.2
    rw [longCodeDegree_insertAt_nonzero (q := q) (R := R) k b hb0 β] at hdeg
    exact ⟨hactive, Nat.lt_of_succ_le hdeg⟩
  · rintro ⟨hb | hb, hdeg⟩
    · subst hb
      simpa using
        (mem_longCodePaperCoordinateTailPairSupport_insertAt
          (q := q) (R := R) d k a β).2 hdeg
    · subst hb
      simpa using
        (mem_longCodePaperCoordinateTailPairSupport_insertAt_neg
          (q := q) (R := R) d k a β).2 hdeg

/-- One-sided tail sum on the corrected real-chain tail basis for a fixed active value `b`. -/
def longCodePaperCoordinateTailRealChainLabelSumC
    {q R : ℕ} [NeZero q]
    (γ : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1))
    (b : LongCodeValue q)
    (x : LongCodePoint q (R + 1))
    (y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) : ℂ :=
  ∑ β : LongCodePoint q R,
    if longCodeDegree (q := q) β < d then
      longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h b β *
        longCodePaperRealChainBasisC (q := q) (R := R) k.1 β
          (longCodePointTail (q := q) k x)
          (longCodePointTailGaussian (q := q) k y) *
        longCodePaperDiscreteFactor (q := q) (R := R + 1)
          (longCodePointInsertAt (q := q) k b β) k x
    else
      0

theorem longCodePaperCoordinateTailRealChainLabelSumC_neg_eq_conj
    {q R : ℕ} [NeZero q]
    (γ : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1))
    (b : LongCodeValue q)
    (hb : b ≠ 0)
    (x : LongCodePoint q (R + 1))
    (y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) :
    longCodePaperCoordinateTailRealChainLabelSumC
        (q := q) (R := R) γ d k h (-b) x y
      =
    conj (longCodePaperCoordinateTailRealChainLabelSumC
      (q := q) (R := R) γ d k h b x y) := by
  let Fm : LongCodePoint q R → ℂ := fun β =>
    if longCodeDegree (q := q) β < d then
      longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h (-b) β *
        longCodePaperRealChainBasisC (q := q) (R := R) k.1 β
          (longCodePointTail (q := q) k x)
          (longCodePointTailGaussian (q := q) k y) *
        longCodePaperDiscreteFactor (q := q) (R := R + 1)
          (longCodePointInsertAt (q := q) k (-b) β) k x
    else
      0
  let Fb : LongCodePoint q R → ℂ := fun β =>
    if longCodeDegree (q := q) β < d then
      longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h b β *
        longCodePaperRealChainBasisC (q := q) (R := R) k.1 β
          (longCodePointTail (q := q) k x)
          (longCodePointTailGaussian (q := q) k y) *
        longCodePaperDiscreteFactor (q := q) (R := R + 1)
          (longCodePointInsertAt (q := q) k b β) k x
    else
      0
  have hterm : ∀ β : LongCodePoint q R, Fm (-β) = conj (Fb β) := by
    intro β
    by_cases hdeg : longCodeDegree (q := q) β < d
    · unfold Fm Fb
      simp [hdeg, longCodeDegree_neg,
        longCodePaperCoordinateTailCoeffC_neg_eq_conj, hb,
        longCodePaperRealChainBasisC_neg_eq_conj, longCodePointInsertAt_neg,
        longCodePaperDiscreteFactor_neg_eq_conj, map_mul, mul_assoc]
    · unfold Fm Fb
      simp [hdeg, longCodeDegree_neg]
  calc
    longCodePaperCoordinateTailRealChainLabelSumC
        (q := q) (R := R) γ d k h (-b) x y
      =
    ∑ β : LongCodePoint q R, Fm β := by
        rfl
    _ =
    ∑ β : LongCodePoint q R, Fm (-β) := by
        symm
        simpa using
          (Fintype.sum_equiv (Equiv.neg (LongCodePoint q R))
            (fun β : LongCodePoint q R => Fm (-β))
            Fm
            (by intro β; rfl))
    _ =
    ∑ β : LongCodePoint q R, conj (Fb β) := by
        refine Finset.sum_congr rfl ?_
        intro β hβ
        exact hterm β
    _ =
    conj (∑ β : LongCodePoint q R, Fb β) := by
        rw [Complex.conj_sum]
    _ =
    conj (longCodePaperCoordinateTailRealChainLabelSumC
      (q := q) (R := R) γ d k h b x y) := by
        rfl

theorem longCodePaperRealChainBasisSumC_tailPairCoeff_eq_sum_activeValues
    {q R : ℕ} [NeZero q]
    (γ : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1))
    (a : LongCodePaperGaussianLabel q)
    (x : LongCodePoint q (R + 1))
    (y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) :
    longCodePaperRealChainBasisSumC (q := q) (R := R + 1)
      (longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a)
      k.1
      (fun α =>
        longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α)
      x y
      =
    ∑ b : LongCodeValue q,
      if b = a.1 ∨ b = -a.1 then
        longCodePaperCoordinateTailRealChainLabelSumC
          (q := q) (R := R) γ d k h b x y
      else
        0 := by
  rw [longCodePaperRealChainBasisSumC_split_active
    (q := q) (R := R) k
    (s := longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a)
    (c := fun α =>
      longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α)
    x y]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro b hb
  by_cases hbactive : b = a.1 ∨ b = -a.1
  · rw [ite_eq_left hbactive]
    unfold longCodePaperCoordinateTailRealChainLabelSumC
    refine Finset.sum_congr rfl ?_
    intro β hβ
    have hmem_iff :
        longCodePointInsertAt (q := q) k b β
            ∈ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a
          ↔
        longCodeDegree (q := q) β < d := by
      simpa [hbactive] using
        (mem_longCodePaperCoordinateTailPairSupport_insertAt_iff
          (q := q) (R := R) d k a b β)
    by_cases hdeg : longCodeDegree (q := q) β < d
    · have hmem :
          longCodePointInsertAt (q := q) k b β
              ∈ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a :=
        hmem_iff.mpr hdeg
      calc
        (if hmem' :
            longCodePointInsertAt (q := q) k b β
                ∈ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a then
          longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a
              (longCodePointInsertAt (q := q) k b β) *
            longCodePaperRealChainBasisC (q := q) (R := R) k.1 β
              (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y) *
            longCodePaperDiscreteFactor (q := q) (R := R + 1)
              (longCodePointInsertAt (q := q) k b β) k x
        else
          0)
            =
        longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a
            (longCodePointInsertAt (q := q) k b β) *
          longCodePaperRealChainBasisC (q := q) (R := R) k.1 β
            (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y) *
          longCodePaperDiscreteFactor (q := q) (R := R + 1)
            (longCodePointInsertAt (q := q) k b β) k x := by
              simp [hmem]
        _ =
        longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h b β *
          longCodePaperRealChainBasisC (q := q) (R := R) k.1 β
            (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y) *
          longCodePaperDiscreteFactor (q := q) (R := R + 1)
            (longCodePointInsertAt (q := q) k b β) k x := by
              unfold longCodePaperCoordinateTailPairCoeffC
              simp [hbactive]
        _ =
        (if longCodeDegree (q := q) β < d then
          longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h b β *
            longCodePaperRealChainBasisC (q := q) (R := R) k.1 β
              (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y) *
            longCodePaperDiscreteFactor (q := q) (R := R + 1)
              (longCodePointInsertAt (q := q) k b β) k x
        else
          0) := by
              simp [hdeg]
    · have hnotmem :
          longCodePointInsertAt (q := q) k b β
              ∉ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a := by
        intro hmem
        exact hdeg (hmem_iff.mp hmem)
      simp [hnotmem, hdeg]
  · rw [ite_eq_right hbactive]
    refine Finset.sum_eq_zero ?_
    intro β hβ
    have hnotmem :
        longCodePointInsertAt (q := q) k b β
            ∉ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a := by
      intro hmem
      exact hbactive
        ((mem_longCodePaperCoordinateTailPairSupport_insertAt_iff
          (q := q) (R := R) d k a b β).mp hmem).1
    simp [hnotmem]

end

end UniqueGames.ConstantRegime
