import UniqueGames.LongCodeMOO.MixedPrefix.WeightedMassReduction
import UniqueGames.ConstantRegime.Coordinates.Direct.TailCoeffCubicReduction
import UniqueGames.ConstantRegime.Coordinates.TailBasis.TailPairDecomposition
import UniqueGames.ConstantRegime.Coordinates.TailBasis.TailPairWolff
import UniqueGames.ConstantRegime.RealChain.Basis.Finiteness
import UniqueGames.ConstantRegime.RealChain.Basis.SymmWolff
import UniqueGames.ConstantRegime.RealChain.Gaussian.TailReduction

/-!
# UniqueGames.ConstantRegime.Coordinates.TailBasis.TailOneSidedWolff

Wolff-stage cubic bound for the one-sided corrected real-chain tail sum.

The symmetric real-chain bound controls paired full-support coefficient families. This file
extracts the corresponding one-sided consequence for a fixed active label `a`:

* if `a = -a`, the paired theorem is the one-sided theorem;
* otherwise, the raw paired family controls `Re F`, and a twisted paired family controls `Im F`;
* the pointwise inequality `|F|^3 ≤ sqrt 2 (|Re F|^3 + |Im F|^3)` preserves the exact Wolff
  constant because the paired support has twice the one-sided square mass.

The resulting estimate bounds the one-sided corrected real-chain cubic moment at the Wolff
constant.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate

noncomputable section

def longCodePaperCoordinateTailCoeffMassValue
    {q R : ℕ} [NeZero q]
    (γ : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1))
    (b : LongCodeValue q) : ℝ :=
  ∑ β : LongCodePoint q R,
    if longCodeDegree (q := q) β < d then
      Complex.normSq
        (longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h b β)
    else
      0

theorem longCodePaperCoordinateTailCoeffMassValue_nonneg
    {q R : ℕ} [NeZero q]
    (γ : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1))
    (b : LongCodeValue q) :
    0 ≤ longCodePaperCoordinateTailCoeffMassValue (q := q) (R := R) γ d k h b := by
  unfold longCodePaperCoordinateTailCoeffMassValue
  exact Finset.sum_nonneg fun β _ => by
    split_ifs <;> simp [Complex.normSq_nonneg]

@[simp] theorem longCodePaperCoordinateTailCoeffMassValue_eq_labelMass
    {q R : ℕ} [NeZero q]
    (γ : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1))
    (a : LongCodePaperGaussianLabel q) :
    longCodePaperCoordinateTailCoeffMassValue (q := q) (R := R) γ d k h a.1
      =
    longCodePaperCoordinateTailCoeffMass (q := q) (R := R) γ d k h a := by
  rfl

theorem longCodePaperCoordinateTailCoeffMassValue_neg_eq
    {q R : ℕ} [NeZero q]
    (γ : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1))
    (b : LongCodeValue q)
    (hb : b ≠ 0) :
    longCodePaperCoordinateTailCoeffMassValue (q := q) (R := R) γ d k h (-b)
      =
    longCodePaperCoordinateTailCoeffMassValue (q := q) (R := R) γ d k h b := by
  unfold longCodePaperCoordinateTailCoeffMassValue
  let Fm : LongCodePoint q R → ℝ := fun β =>
    if longCodeDegree (q := q) β < d then
      Complex.normSq (longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h (-b) β)
    else
      0
  let Fb : LongCodePoint q R → ℝ := fun β =>
    if longCodeDegree (q := q) β < d then
      Complex.normSq (longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h b β)
    else
      0
  have hterm :
      ∀ β : LongCodePoint q R, Fm β = Fb (-β) := by
    intro β
    dsimp [Fm, Fb]
    by_cases hdeg : longCodeDegree (q := q) β < d
    · have hdegneg : longCodeDegree (q := q) (-β) < d := by
        simpa [longCodeDegree_neg] using hdeg
      rw [ite_eq_left hdeg, ite_eq_left hdegneg]
      have hcoeff :
          longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h (-b) β
            =
          Complex.conj (longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h b (-β)) := by
        simpa using
          (longCodePaperCoordinateTailCoeffC_neg_eq_conj
            (q := q) (R := R) γ k h b (-β) hb)
      rw [hcoeff]
      simp
    · simp [hdeg, longCodeDegree_neg]
  calc
    ∑ β : LongCodePoint q R, Fm β
      = ∑ β : LongCodePoint q R, Fb (-β) := by
          refine Finset.sum_congr rfl ?_
          intro β hβ
          exact hterm β
    _ = ∑ β : LongCodePoint q R, Fb β := by
          simpa using
            (Fintype.sum_equiv (Equiv.neg (LongCodePoint q R))
              (fun β : LongCodePoint q R => Fb (-β))
              Fb
              (by intro β; rfl))

theorem sum_longCodeValue_activePair_eq_single
    {q : ℕ} [NeZero q]
    {α : Type*} [AddCommMonoid α]
    (a : LongCodeValue q)
    (hself : a = -a)
    (F : LongCodeValue q → α) :
    ∑ b : LongCodeValue q, (if b = a ∨ b = -a then F b else 0) = F a := by
  classical
  have hfun :
      (fun b : LongCodeValue q => if b = a ∨ b = -a then F b else 0)
        =
      fun b : LongCodeValue q => if b = a then F b else 0 := by
    funext b
    by_cases hb : b = a
    · simp [hb]
    · have hbneg : b ≠ -a := by
        intro hb'
        apply hb
        calc
          b = -a := hb'
          _ = a := hself.symm
      simp [hb, hbneg]
  have hsingle :
      ∑ b : LongCodeValue q, (if b = a then F b else 0) = F a := by
    simp
  rw [hfun]
  exact hsingle

theorem sum_longCodeValue_activePair_eq_add
    {q : ℕ} [NeZero q]
    {α : Type*} [AddCommMonoid α]
    (a : LongCodeValue q)
    (hne : a ≠ -a)
    (F : LongCodeValue q → α) :
    ∑ b : LongCodeValue q, (if b = a ∨ b = -a then F b else 0) = F a + F (-a) := by
  classical
  have hdecomp :
      (fun b : LongCodeValue q => if b = a ∨ b = -a then F b else 0)
        =
      fun b : LongCodeValue q =>
        (if b = a then F b else 0) + (if b = -a then F b else 0) := by
    funext b
    by_cases hba : b = a
    · simp [hba, hne]
    · by_cases hbneg : b = -a
      · have hne' : -a ≠ a := by
          simpa using hne.symm
        simp [hbneg, hne']
      · simp [hba, hbneg]
  have hsum_a :
      ∑ b : LongCodeValue q, (if b = a then F b else 0) = F a := by
    simp
  have hsum_neg :
      ∑ b : LongCodeValue q, (if b = -a then F b else 0) = F (-a) := by
    simp
  rw [hdecomp, Finset.sum_add_distrib]
  rw [hsum_a, hsum_neg]

theorem complex_abs_cube_le_sqrt_two_mul_re_cube_add_im_cube
    (z : ℂ) :
    Complex.abs z ^ (3 : ℕ)
      ≤
    Real.sqrt 2 * (|Complex.re z| ^ (3 : ℕ) + |Complex.im z| ^ (3 : ℕ)) := by
  let u : ℝ := |Complex.re z|
  let v : ℝ := |Complex.im z|
  have hu : 0 ≤ u := abs_nonneg _
  have hv : 0 ≤ v := abs_nonneg _
  have hpoly :
      (u ^ (2 : ℕ) + v ^ (2 : ℕ)) ^ (3 : ℕ)
        ≤
      2 * (u ^ (3 : ℕ) + v ^ (3 : ℕ)) ^ (2 : ℕ) := by
    have hfac :
        2 * (u ^ (3 : ℕ) + v ^ (3 : ℕ)) ^ (2 : ℕ)
          - (u ^ (2 : ℕ) + v ^ (2 : ℕ)) ^ (3 : ℕ)
          =
        (u - v) ^ (2 : ℕ) * (u ^ (4 : ℕ) + 2 * u ^ (3 : ℕ) * v + 2 * u * v ^ (3 : ℕ) + v ^ (4 : ℕ)) := by
      ring
    have hnonneg :
        0 ≤ (u - v) ^ (2 : ℕ) * (u ^ (4 : ℕ) + 2 * u ^ (3 : ℕ) * v + 2 * u * v ^ (3 : ℕ) + v ^ (4 : ℕ)) := by
      positivity
    nlinarith [hfac, hnonneg]
  let L : ℝ := Complex.abs z ^ (3 : ℕ)
  let R : ℝ := Real.sqrt 2 * (u ^ (3 : ℕ) + v ^ (3 : ℕ))
  have hL_nonneg : 0 ≤ L := by
    dsimp [L]
    positivity
  have hR_nonneg : 0 ≤ R := by
    dsimp [R]
    positivity
  have hsq_abs : Complex.abs z ^ (2 : ℕ) = u ^ (2 : ℕ) + v ^ (2 : ℕ) := by
    dsimp [u, v]
    rw [Complex.sq_abs]
    simp
  have hsq :
      L ^ (2 : ℕ) ≤ R ^ (2 : ℕ) := by
    dsimp [L, R]
    calc
      (Complex.abs z ^ (3 : ℕ)) ^ (2 : ℕ)
        = (Complex.abs z ^ (2 : ℕ)) ^ (3 : ℕ) := by
            ring
      _ = (u ^ (2 : ℕ) + v ^ (2 : ℕ)) ^ (3 : ℕ) := by
            rw [hsq_abs]
      _ ≤ 2 * (u ^ (3 : ℕ) + v ^ (3 : ℕ)) ^ (2 : ℕ) := hpoly
      _ = (Real.sqrt 2 * (u ^ (3 : ℕ) + v ^ (3 : ℕ))) ^ (2 : ℕ) := by
            have hs : Real.sqrt 2 ^ (2 : ℕ) = 2 := by
              nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by positivity)]
            rw [mul_pow, hs]
  have : L ≤ R := by
    nlinarith
  simpa [L, R, u, v] using this

/-- Twisted paired coefficient family: the `a` branch is multiplied by `I`, the `-a` branch by
`-I`. This is only used in the non-self-neg case `a ≠ -a`. -/
def longCodePaperCoordinateTailPairTwistedCoeffC
    {q R : ℕ} [NeZero q]
    (γ : ℝ)
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1))
    (a : LongCodePaperGaussianLabel q) :
    LongCodePoint q (R + 1) → ℂ :=
  fun α =>
    if α k = a.1 then
      Complex.I * longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α
    else if α k = -a.1 then
      (-Complex.I) * longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α
    else
      0

theorem longCodePaperCoordinateTailPairTwistedCoeffC_conjSymmetric
    {q R : ℕ} [NeZero q]
    (γ : ℝ)
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1))
    (a : LongCodePaperGaussianLabel q)
    (hne : a.1 ≠ -a.1) :
    LongCodePointConjSymmetric
      (longCodePaperCoordinateTailPairTwistedCoeffC (q := q) (R := R) γ k h a) := by
  intro α
  by_cases hpos : α k = a.1
  · have hneg' : (-α) k = -a.1 := by
      simpa using congrArg Neg.neg hpos
    have hnot : ¬ (-α) k = a.1 := by
      intro hEq
      exact hne (by simpa [hpos] using congrArg Neg.neg hEq)
    have hcoeff :
        longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a (-α)
          =
        Complex.conj
          (longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α) := by
      simpa using
        (longCodePaperCoordinateTailPairCoeffC_conjSymmetric
          (q := q) (R := R) γ k h a α)
    calc
      longCodePaperCoordinateTailPairTwistedCoeffC (q := q) (R := R) γ k h a (-α)
          =
      (-Complex.I) * longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a (-α) := by
            unfold longCodePaperCoordinateTailPairTwistedCoeffC
            rw [ite_eq_right hnot, ite_eq_left hneg']
      _ =
      (-Complex.I) *
        Complex.conj
          (longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α) := by
            rw [hcoeff]
      _ =
      Complex.conj
        (Complex.I * longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α) := by
            simp [Complex.conj_mul]
      _ =
      Complex.conj
        (longCodePaperCoordinateTailPairTwistedCoeffC (q := q) (R := R) γ k h a α) := by
            simp [longCodePaperCoordinateTailPairTwistedCoeffC, hpos]
  · by_cases hneg : α k = -a.1
    · have hpos' : (-α) k = a.1 := by
        simpa using congrArg Neg.neg hneg
      have hnot : ¬ (-α) k = -a.1 := by
        intro hEq
        have htmp : -a.1 = a.1 := by
          simpa [hneg] using congrArg Neg.neg hEq
        exact hne htmp.symm
      have hcoeff :
          longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a (-α)
            =
          Complex.conj
            (longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α) := by
        simpa using
          (longCodePaperCoordinateTailPairCoeffC_conjSymmetric
            (q := q) (R := R) γ k h a α)
      calc
        longCodePaperCoordinateTailPairTwistedCoeffC (q := q) (R := R) γ k h a (-α)
            =
        Complex.I * longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a (-α) := by
              simp [longCodePaperCoordinateTailPairTwistedCoeffC, hpos']
        _ =
        Complex.I *
          Complex.conj
            (longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α) := by
              rw [hcoeff]
        _ =
        Complex.conj
          ((-Complex.I) * longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α) := by
              simp [Complex.conj_mul]
        _ =
        Complex.conj
          (longCodePaperCoordinateTailPairTwistedCoeffC (q := q) (R := R) γ k h a α) := by
              have hne' : -a.1 ≠ a.1 := by
                simpa using hne.symm
              simp [longCodePaperCoordinateTailPairTwistedCoeffC, hneg, hne']
    · have hpos' : ¬ (-α) k = a.1 := by
        intro hEq
        exact hneg (by simpa using congrArg Neg.neg hEq)
      have hneg' : ¬ (-α) k = -a.1 := by
        intro hEq
        exact hpos (by simpa using congrArg Neg.neg hEq)
      have hleft :
          longCodePaperCoordinateTailPairTwistedCoeffC (q := q) (R := R) γ k h a (-α) = 0 := by
        unfold longCodePaperCoordinateTailPairTwistedCoeffC
        rw [ite_eq_right hpos', ite_eq_right hneg']
      have hright :
          longCodePaperCoordinateTailPairTwistedCoeffC (q := q) (R := R) γ k h a α = 0 := by
        unfold longCodePaperCoordinateTailPairTwistedCoeffC
        rw [ite_eq_right hpos, ite_eq_right hneg]
      rw [hleft, hright]
      simp

theorem longCodePaperCoordinateTailPairTwistedCoeffC_normSq_eq
    {q R : ℕ} [NeZero q]
    (γ : ℝ)
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1))
    (a : LongCodePaperGaussianLabel q)
    (α : LongCodePoint q (R + 1)) :
    Complex.normSq
      (longCodePaperCoordinateTailPairTwistedCoeffC (q := q) (R := R) γ k h a α)
      =
    Complex.normSq
      (longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α) := by
  unfold longCodePaperCoordinateTailPairTwistedCoeffC
  by_cases hpos : α k = a.1
  · rw [ite_eq_left hpos]
    rw [Complex.normSq_mul]
    simp
  · by_cases hneg : α k = -a.1
    · rw [ite_eq_right hpos, ite_eq_left hneg]
      rw [Complex.normSq_mul]
      simp
    · rw [ite_eq_right hpos, ite_eq_right hneg]
      unfold longCodePaperCoordinateTailPairCoeffC
      simp [hpos, hneg]

theorem longCodePaperCoordinateTailPairSupportMass_eq_single
    {q R : ℕ} [NeZero q]
    (γ : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1))
    (a : LongCodePaperGaussianLabel q)
    (hself : a.1 = -a.1) :
    ∑ α ∈ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a,
        Complex.normSq (longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α)
      =
    longCodePaperCoordinateTailCoeffMass (q := q) (R := R) γ d k h a := by
  unfold longCodePaperCoordinateTailCoeffMass
  have hsum :
      (∑ α ∈ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a,
          Complex.normSq (longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α))
        =
      ∑ α : LongCodePoint q (R + 1),
        if α ∈ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a then
          Complex.normSq (longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α)
        else
          0 := by
    simp
  rw [hsum]
  rw [sum_longCodePoint_eq_sum_split_active (q := q) (R := R) k]
  rw [Fintype.sum_prod_type]
  let F : LongCodeValue q → ℝ := fun b =>
    ∑ β : LongCodePoint q R,
      if longCodeDegree (q := q) β < d then
        Complex.normSq (longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h b β)
      else
        0
  have hterm :
      ∀ b : LongCodeValue q,
        (∑ β : LongCodePoint q R,
          if longCodePointInsertAt (q := q) k b β
                ∈ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a then
            Complex.normSq
              (longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a
                (longCodePointInsertAt (q := q) k b β))
          else
            0)
          =
        if b = a.1 ∨ b = -a.1 then F b else 0 := by
    intro b
    by_cases hbactive : b = a.1 ∨ b = -a.1
    · have hmem_iff :
          ∀ β : LongCodePoint q R,
            longCodePointInsertAt (q := q) k b β
                ∈ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a
              ↔
            longCodeDegree (q := q) β < d := by
        intro β
        simpa [hbactive] using
          (mem_longCodePaperCoordinateTailPairSupport_insertAt_iff
            (q := q) (R := R) d k a b β)
      rw [ite_eq_left hbactive]
      refine Finset.sum_congr rfl ?_
      intro β hβ
      by_cases hdeg : longCodeDegree (q := q) β < d
      · have hmem :
            longCodePointInsertAt (q := q) k b β
                ∈ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a :=
          (hmem_iff β).2 hdeg
        rw [ite_eq_left hmem, ite_eq_left hdeg]
        unfold longCodePaperCoordinateTailPairCoeffC
        simp [hbactive]
      · have hnot :
            longCodePointInsertAt (q := q) k b β
                ∉ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a := by
          intro hmem
          exact hdeg ((hmem_iff β).1 hmem)
        rw [ite_eq_right hnot, ite_eq_right hdeg]
    · rw [ite_eq_right hbactive]
      refine Finset.sum_eq_zero ?_
      intro β hβ
      have hnot :
          longCodePointInsertAt (q := q) k b β
              ∉ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a := by
        intro hmem
        exact hbactive
          ((mem_longCodePaperCoordinateTailPairSupport_insertAt_iff
            (q := q) (R := R) d k a b β).1 hmem).1
      simp [hnot]
  have hsplit :
      (∑ b : LongCodeValue q,
          ∑ β : LongCodePoint q R,
            if longCodePointInsertAt (q := q) k b β
                  ∈ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a then
              Complex.normSq
                (longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a
                  (longCodePointInsertAt (q := q) k b β))
            else
              0)
        =
      ∑ b : LongCodeValue q, if b = a.1 ∨ b = -a.1 then F b else 0 := by
    simp [hterm]
  rw [hsplit]
  calc
    _ = F a.1 := sum_longCodeValue_activePair_eq_single (q := q) a.1 hself F
    _ = longCodePaperCoordinateTailCoeffMass (q := q) (R := R) γ d k h a := by
        rfl

theorem longCodePaperCoordinateTailPairSupportMass_eq_double
    {q R : ℕ} [NeZero q]
    (γ : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1))
    (a : LongCodePaperGaussianLabel q)
    (hne : a.1 ≠ -a.1) :
    ∑ α ∈ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a,
        Complex.normSq (longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α)
      =
    2 * longCodePaperCoordinateTailCoeffMass (q := q) (R := R) γ d k h a := by
  unfold longCodePaperCoordinateTailCoeffMass
  have hsum :
      (∑ α ∈ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a,
          Complex.normSq (longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α))
        =
      ∑ α : LongCodePoint q (R + 1),
        if α ∈ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a then
          Complex.normSq (longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α)
        else
          0 := by
    simp
  rw [hsum]
  rw [sum_longCodePoint_eq_sum_split_active (q := q) (R := R) k]
  rw [Fintype.sum_prod_type]
  let F : LongCodeValue q → ℝ := fun b =>
    ∑ β : LongCodePoint q R,
      if longCodeDegree (q := q) β < d then
        Complex.normSq (longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h b β)
      else
        0
  have hterm :
      ∀ b : LongCodeValue q,
        (∑ β : LongCodePoint q R,
          if longCodePointInsertAt (q := q) k b β
                ∈ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a then
            Complex.normSq
              (longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a
                (longCodePointInsertAt (q := q) k b β))
          else
            0)
          =
        if b = a.1 ∨ b = -a.1 then F b else 0 := by
    intro b
    by_cases hbactive : b = a.1 ∨ b = -a.1
    · have hmem_iff :
          ∀ β : LongCodePoint q R,
            longCodePointInsertAt (q := q) k b β
                ∈ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a
              ↔
            longCodeDegree (q := q) β < d := by
        intro β
        simpa [hbactive] using
          (mem_longCodePaperCoordinateTailPairSupport_insertAt_iff
            (q := q) (R := R) d k a b β)
      rw [ite_eq_left hbactive]
      refine Finset.sum_congr rfl ?_
      intro β hβ
      by_cases hdeg : longCodeDegree (q := q) β < d
      · have hmem :
            longCodePointInsertAt (q := q) k b β
                ∈ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a :=
          (hmem_iff β).2 hdeg
        rw [ite_eq_left hmem, ite_eq_left hdeg]
        unfold longCodePaperCoordinateTailPairCoeffC
        simp [hbactive]
      · have hnot :
            longCodePointInsertAt (q := q) k b β
                ∉ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a := by
          intro hmem
          exact hdeg ((hmem_iff β).1 hmem)
        rw [ite_eq_right hnot, ite_eq_right hdeg]
    · rw [ite_eq_right hbactive]
      refine Finset.sum_eq_zero ?_
      intro β hβ
      have hnot :
          longCodePointInsertAt (q := q) k b β
              ∉ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a := by
        intro hmem
        exact hbactive
          ((mem_longCodePaperCoordinateTailPairSupport_insertAt_iff
            (q := q) (R := R) d k a b β).1 hmem).1
      simp [hnot]
  have hsplit :
      (∑ b : LongCodeValue q,
          ∑ β : LongCodePoint q R,
            if longCodePointInsertAt (q := q) k b β
                  ∈ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a then
              Complex.normSq
                (longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a
                  (longCodePointInsertAt (q := q) k b β))
            else
              0)
        =
      ∑ b : LongCodeValue q, if b = a.1 ∨ b = -a.1 then F b else 0 := by
    simp [hterm]
  rw [hsplit]
  calc
    _ = F a.1 + F (-a.1) := sum_longCodeValue_activePair_eq_add (q := q) a.1 hne F
    _ = 2 * longCodePaperCoordinateTailCoeffMass (q := q) (R := R) γ d k h a := by
        have hnegmass :
            F (-a.1) = longCodePaperCoordinateTailCoeffMass (q := q) (R := R) γ d k h a := by
          change
            longCodePaperCoordinateTailCoeffMassValue (q := q) (R := R) γ d k h (-a.1)
              =
            longCodePaperCoordinateTailCoeffMass (q := q) (R := R) γ d k h a
          exact
            (longCodePaperCoordinateTailCoeffMassValue_neg_eq
              (q := q) (R := R) γ d k h a.1 a.2).trans
              (longCodePaperCoordinateTailCoeffMassValue_eq_labelMass
                (q := q) (R := R) γ d k h a)
        rw [show F a.1 = longCodePaperCoordinateTailCoeffMass (q := q) (R := R) γ d k h a by
              rfl, hnegmass]
        ring

theorem integrable_abs_cube_longCodePaperCoordinateTailRealChainLabelSumC
    {q R : ℕ} [NeZero q]
    (γ : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1))
    (b : LongCodeValue q)
    (x : LongCodePoint q (R + 1)) :
    Integrable
      (fun y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ =>
        Complex.abs
          (longCodePaperCoordinateTailRealChainLabelSumC
            (q := q) (R := R) γ d k h b x y) ^ (3 : ℕ))
      (Gaussian.gaussianPi (longCodePaperRealGaussianDim q (R + 1))) := by
  let c : LongCodePoint q R → ℂ := fun β =>
    if longCodeDegree (q := q) β < d then
      longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h b β *
        longCodePaperDiscreteFactor (q := q) (R := R + 1)
          (longCodePointInsertAt (q := q) k b β) k x
    else
      0
  have htail :
      Integrable
        (fun y : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
          Complex.abs
            (longCodePaperRealChainBasisSumC (q := q) (R := R)
              (Finset.univ : Finset (LongCodePoint q R)) k.1 c
              (longCodePointTail (q := q) k x) y) ^ (3 : ℕ))
        (Gaussian.gaussianPi (longCodePaperRealGaussianDim q R)) := by
    exact integrable_abs_cube_longCodePaperRealChainBasisSumC
      (q := q) (R := R) (s := (Finset.univ : Finset (LongCodePoint q R))) k.1 c
      (longCodePointTail (q := q) k x)
  have hfull :=
    integrable_longCodePointTailGaussian_of_integrable
      (q := q) (R := R) k
      (fun z : Fin (longCodePaperRealGaussianDim q R) → ℝ =>
        Complex.abs
          (longCodePaperRealChainBasisSumC (q := q) (R := R)
            (Finset.univ : Finset (LongCodePoint q R)) k.1 c
            (longCodePointTail (q := q) k x) z) ^ (3 : ℕ))
      htail
  simpa [c, longCodePaperCoordinateTailRealChainLabelSumC,
    longCodePaperRealChainBasisSumC, mul_assoc, mul_left_comm, mul_comm] using hfull

theorem longCodePaperRealChainBasisSumC_tailPairCoeff_eq_label_self
    {q R : ℕ} [NeZero q]
    (γ : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1))
    (a : LongCodePaperGaussianLabel q)
    (hself : a.1 = -a.1)
    (x : LongCodePoint q (R + 1))
    (y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) :
    longCodePaperRealChainBasisSumC (q := q) (R := R + 1)
      (longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a)
      k.1
      (fun α =>
        longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α)
      x y
      =
    longCodePaperCoordinateTailRealChainLabelSumC
      (q := q) (R := R) γ d k h a.1 x y := by
  rw [longCodePaperRealChainBasisSumC_tailPairCoeff_eq_sum_activeValues
    (q := q) (R := R) γ d k h a x y]
  simpa using
    (sum_longCodeValue_activePair_eq_single
      (q := q) a.1 hself
      (fun b : LongCodeValue q =>
        longCodePaperCoordinateTailRealChainLabelSumC
          (q := q) (R := R) γ d k h b x y))

theorem longCodePaperRealChainBasisSumC_tailPairCoeff_eq_label_add_conj
    {q R : ℕ} [NeZero q]
    (γ : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1))
    (a : LongCodePaperGaussianLabel q)
    (hne : a.1 ≠ -a.1)
    (x : LongCodePoint q (R + 1))
    (y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) :
    longCodePaperRealChainBasisSumC (q := q) (R := R + 1)
      (longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a)
      k.1
      (fun α =>
        longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α)
      x y
      =
    longCodePaperCoordinateTailRealChainLabelSumC
      (q := q) (R := R) γ d k h a.1 x y
      +
    Complex.conj
      (longCodePaperCoordinateTailRealChainLabelSumC
        (q := q) (R := R) γ d k h a.1 x y) := by
  rw [longCodePaperRealChainBasisSumC_tailPairCoeff_eq_sum_activeValues
    (q := q) (R := R) γ d k h a x y]
  let G : LongCodeValue q → ℂ := fun b =>
    longCodePaperCoordinateTailRealChainLabelSumC
      (q := q) (R := R) γ d k h b x y
  have hsum :
      (∑ b : LongCodeValue q, if b = a.1 ∨ b = -a.1 then G b else (0 : ℂ))
        =
      G a.1 + G (-a.1) := by
    simpa using
      (sum_longCodeValue_activePair_eq_add
        (q := q) a.1 hne
        G)
  rw [hsum]
  dsimp [G]
  rw [longCodePaperCoordinateTailRealChainLabelSumC_neg_eq_conj
    (q := q) (R := R) γ d k h a.1 a.2 x y]

theorem longCodePaperRealChainBasisSumC_tailPairTwistedCoeff_eq_sum_activeValues
    {q R : ℕ} [NeZero q]
    (γ : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1))
    (a : LongCodePaperGaussianLabel q)
    (hne : a.1 ≠ -a.1)
    (x : LongCodePoint q (R + 1))
    (y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) :
    longCodePaperRealChainBasisSumC (q := q) (R := R + 1)
      (longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a)
      k.1
      (fun α =>
        longCodePaperCoordinateTailPairTwistedCoeffC (q := q) (R := R) γ k h a α)
      x y
      =
    ∑ b : LongCodeValue q,
      if b = a.1 ∨ b = -a.1 then
        (if b = a.1 then Complex.I else -Complex.I) *
          longCodePaperCoordinateTailRealChainLabelSumC
            (q := q) (R := R) γ d k h b x y
      else
        0 := by
  let G : LongCodeValue q → ℂ := fun b =>
    if b = a.1 ∨ b = -a.1 then
      (if b = a.1 then Complex.I else -Complex.I) *
        longCodePaperCoordinateTailRealChainLabelSumC
          (q := q) (R := R) γ d k h b x y
    else
      0
  rw [longCodePaperRealChainBasisSumC_split_active
    (q := q) (R := R) k
    (s := longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a)
    (c := fun α =>
      longCodePaperCoordinateTailPairTwistedCoeffC (q := q) (R := R) γ k h a α)
    x y]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro b hb
  by_cases hbactive : b = a.1 ∨ b = -a.1
  · change
      (∑ β : LongCodePoint q R,
        if longCodePointInsertAt (q := q) k b β
              ∈ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a then
          longCodePaperCoordinateTailPairTwistedCoeffC (q := q) (R := R) γ k h a
              (longCodePointInsertAt (q := q) k b β) *
            longCodePaperRealChainBasisC (q := q) (R := R) k.1 β
              (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y) *
            longCodePaperDiscreteFactor (q := q) (R := R + 1)
              (longCodePointInsertAt (q := q) k b β) k x
        else
          0)
        =
      G b
    dsimp [G]
    rw [ite_eq_left hbactive]
    change
      (∑ β : LongCodePoint q R,
        if longCodePointInsertAt (q := q) k b β
              ∈ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a then
          longCodePaperCoordinateTailPairTwistedCoeffC (q := q) (R := R) γ k h a
              (longCodePointInsertAt (q := q) k b β) *
            longCodePaperRealChainBasisC (q := q) (R := R) k.1 β
              (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y) *
            longCodePaperDiscreteFactor (q := q) (R := R + 1)
              (longCodePointInsertAt (q := q) k b β) k x
        else
          (0 : ℂ))
        =
      (if b = a.1 then Complex.I else -Complex.I) *
        ∑ β : LongCodePoint q R,
          if longCodeDegree (q := q) β < d then
            longCodePaperCoordinateTailCoeffC (q := q) (R := R) γ k h b β *
              longCodePaperRealChainBasisC (q := q) (R := R) k.1 β
                (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y) *
              longCodePaperDiscreteFactor (q := q) (R := R + 1)
                (longCodePointInsertAt (q := q) k b β) k x
          else
            (0 : ℂ)
    rw [Finset.mul_sum]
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
              ∈ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a := by
        exact hmem_iff.mpr hdeg
      rw [ite_eq_left hmem, ite_eq_left hdeg]
      unfold longCodePaperCoordinateTailPairTwistedCoeffC
      rcases hbactive with hba | hbneg
      · subst hba
        rw [ite_eq_left rfl]
        rw [longCodePaperCoordinateTailPairCoeffC_insertAt
          (q := q) (R := R) γ k h a β]
        simp [mul_assoc, mul_left_comm, mul_comm]
      · subst hbneg
        have hne' : -a.1 ≠ a.1 := by
          simpa using hne.symm
        simp [longCodePointInsertAt_apply_self, hne',
          longCodePaperCoordinateTailPairCoeffC_insertAt_neg,
          mul_assoc, mul_left_comm, mul_comm]
    · have hnotmem :
          longCodePointInsertAt (q := q) k b β
              ∉ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a := by
        intro hmem
        exact hdeg (hmem_iff.mp hmem)
      rw [ite_eq_right hnotmem, ite_eq_right hdeg]
      simp
  · change
      (∑ β : LongCodePoint q R,
        if longCodePointInsertAt (q := q) k b β
              ∈ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a then
          longCodePaperCoordinateTailPairTwistedCoeffC (q := q) (R := R) γ k h a
              (longCodePointInsertAt (q := q) k b β) *
            longCodePaperRealChainBasisC (q := q) (R := R) k.1 β
              (longCodePointTail (q := q) k x) (longCodePointTailGaussian (q := q) k y) *
            longCodePaperDiscreteFactor (q := q) (R := R + 1)
              (longCodePointInsertAt (q := q) k b β) k x
        else
          0)
        =
      G b
    dsimp [G]
    rw [ite_eq_right hbactive]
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

theorem longCodePaperRealChainBasisSumC_tailPairTwistedCoeff_eq_I_sub_conj
    {q R : ℕ} [NeZero q]
    (γ : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1))
    (a : LongCodePaperGaussianLabel q)
    (hne : a.1 ≠ -a.1)
    (x : LongCodePoint q (R + 1))
    (y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) :
    longCodePaperRealChainBasisSumC (q := q) (R := R + 1)
      (longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a)
      k.1
      (fun α =>
        longCodePaperCoordinateTailPairTwistedCoeffC (q := q) (R := R) γ k h a α)
      x y
      =
    Complex.I *
      longCodePaperCoordinateTailRealChainLabelSumC
        (q := q) (R := R) γ d k h a.1 x y
      +
    (-Complex.I) *
      Complex.conj
        (longCodePaperCoordinateTailRealChainLabelSumC
          (q := q) (R := R) γ d k h a.1 x y) := by
  rw [longCodePaperRealChainBasisSumC_tailPairTwistedCoeff_eq_sum_activeValues
    (q := q) (R := R) γ d k h a hne x y]
  let G : LongCodeValue q → ℂ := fun b =>
    (if b = a.1 then Complex.I else -Complex.I) *
      longCodePaperCoordinateTailRealChainLabelSumC
        (q := q) (R := R) γ d k h b x y
  have hsum :
      (∑ b : LongCodeValue q, if b = a.1 ∨ b = -a.1 then G b else (0 : ℂ))
        =
      G a.1 + G (-a.1) := by
    simpa using
      (sum_longCodeValue_activePair_eq_add
        (q := q) a.1 hne
        G)
  rw [hsum]
  dsimp [G]
  have hne' : -a.1 ≠ a.1 := by
    simpa using hne.symm
  rw [longCodePaperCoordinateTailRealChainLabelSumC_neg_eq_conj
    (q := q) (R := R) γ d k h a.1 a.2 x y]
  simp [hne']

theorem avg_gaussianMean_abs_longCodePaperRealChainBasisSumC_tailPairTwistedCoeff_le_wolff
    {q R : ℕ} [NeZero q]
    (γ : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1))
    (a : LongCodePaperGaussianLabel q)
    (hne : a.1 ≠ -a.1) :
    Probability.avg (fun x : LongCodePoint q (R + 1) =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
        (fun y =>
          Complex.abs
            (longCodePaperRealChainBasisSumC (q := q) (R := R + 1)
              (longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a)
              k.1
              (fun α =>
                longCodePaperCoordinateTailPairTwistedCoeffC
                  (q := q) (R := R) γ k h a α)
              x y) ^ (3 : ℕ)))
      ≤
    (8 * Real.sqrt q) ^ d *
      (2 * longCodePaperCoordinateTailCoeffMass (q := q) (R := R) γ d k h a)
        ^ (3 / 2 : ℝ) := by
  let s : Finset (LongCodePoint q (R + 1)) :=
    longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a
  let c : LongCodePoint q (R + 1) → ℂ := fun α =>
    longCodePaperCoordinateTailPairTwistedCoeffC (q := q) (R := R) γ k h a α
  have hs : LongCodePointNegClosed s :=
    longCodePaperCoordinateTailPairSupport_negClosed (q := q) (R := R) d k a
  have hsdeg : ∀ α ∈ s, longCodeDegree (q := q) α ≤ d := by
    intro α hα
    exact longCodePaperCoordinateTailPairSupport_degree_le (q := q) (R := R) d k a hα
  have hc : LongCodePointConjSymmetric c :=
    longCodePaperCoordinateTailPairTwistedCoeffC_conjSymmetric
      (q := q) (R := R) γ k h a hne
  have hmain :=
    avg_gaussianMean_abs_longCodePaperRealChainBasisSumC_le_wolff_of_symm
      (q := q) (R := R + 1) d k.1 (Nat.le_of_lt k.2) s hs hsdeg c hc
  have hmass :
      ∑ α ∈ s, Complex.normSq (c α)
        =
      2 * longCodePaperCoordinateTailCoeffMass (q := q) (R := R) γ d k h a := by
    calc
      ∑ α ∈ s, Complex.normSq (c α)
        =
      ∑ α ∈ s,
        Complex.normSq
          (longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α) := by
            refine Finset.sum_congr rfl ?_
            intro α hα
            simp [c, longCodePaperCoordinateTailPairTwistedCoeffC_normSq_eq]
      _ = 2 * longCodePaperCoordinateTailCoeffMass (q := q) (R := R) γ d k h a := by
            exact longCodePaperCoordinateTailPairSupportMass_eq_double
              (q := q) (R := R) γ d k h a hne
  simpa [s, c, hmass] using hmain

theorem avg_gaussianMean_abs_longCodePaperCoordinateTailRealChainLabelSumC_le_wolff
    {q R : ℕ} [NeZero q]
    (γ : ℝ)
    (d : ℕ)
    (k : Fin (R + 1))
    (h : LongCodeRealFunc q (R + 1))
    (a : LongCodePaperGaussianLabel q) :
    Probability.avg (fun x : LongCodePoint q (R + 1) =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
        (fun y =>
          Complex.abs
            (longCodePaperCoordinateTailRealChainLabelSumC
              (q := q) (R := R) γ d k h a.1 x y) ^ (3 : ℕ)))
      ≤
    (8 * Real.sqrt q) ^ d *
      (longCodePaperCoordinateTailCoeffMass (q := q) (R := R) γ d k h a) ^ (3 / 2 : ℝ) := by
  let C : ℝ := (8 * Real.sqrt q) ^ d
  let m : ℝ := longCodePaperCoordinateTailCoeffMass (q := q) (R := R) γ d k h a
  by_cases hself : a.1 = -a.1
  · have hpair :=
      avg_gaussianMean_abs_longCodePaperRealChainBasisSumC_tailPairCoeff_le_wolff
        (q := q) (R := R) γ d k h a
    have hmass :
        ∑ α ∈ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a,
          Complex.normSq
            (longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α)
          =
        m := by
      simpa [m] using
        (longCodePaperCoordinateTailPairSupportMass_eq_single
          (q := q) (R := R) γ d k h a hself)
    have hleft :
        Probability.avg (fun x : LongCodePoint q (R + 1) =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
            (fun y =>
              Complex.abs
                (longCodePaperRealChainBasisSumC (q := q) (R := R + 1)
                  (longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a)
                  k.1
                  (fun α =>
                    longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α)
                  x y) ^ (3 : ℕ)))
          =
        Probability.avg (fun x : LongCodePoint q (R + 1) =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
            (fun y =>
              Complex.abs
                (longCodePaperCoordinateTailRealChainLabelSumC
                  (q := q) (R := R) γ d k h a.1 x y) ^ (3 : ℕ))) := by
      refine Probability.avg_eq_of_const ?_
      intro x
      refine congrArg (Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))) ?_
      funext y
      rw [longCodePaperRealChainBasisSumC_tailPairCoeff_eq_label_self
        (q := q) (R := R) γ d k h a hself x y]
    calc
      Probability.avg (fun x : LongCodePoint q (R + 1) =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
          (fun y =>
            Complex.abs
              (longCodePaperCoordinateTailRealChainLabelSumC
                (q := q) (R := R) γ d k h a.1 x y) ^ (3 : ℕ)))
        =
      Probability.avg (fun x : LongCodePoint q (R + 1) =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
          (fun y =>
            Complex.abs
              (longCodePaperRealChainBasisSumC (q := q) (R := R + 1)
                (longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a)
                k.1
                (fun α =>
                  longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α)
                x y) ^ (3 : ℕ))) := by
          symm
          exact hleft
      _ ≤ C * (m ^ (3 / 2 : ℝ)) := by
          simpa [C, hmass] using hpair
  · have hne : a.1 ≠ -a.1 := hself
    let pairSum : LongCodePoint q (R + 1) → (Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) → ℂ :=
      fun x y =>
        longCodePaperRealChainBasisSumC (q := q) (R := R + 1)
          (longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a)
          k.1
          (fun α =>
            longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α)
          x y
    let twistSum : LongCodePoint q (R + 1) → (Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) → ℂ :=
      fun x y =>
        longCodePaperRealChainBasisSumC (q := q) (R := R + 1)
          (longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a)
          k.1
          (fun α =>
            longCodePaperCoordinateTailPairTwistedCoeffC (q := q) (R := R) γ k h a α)
          x y
    let oneSum : LongCodePoint q (R + 1) → (Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ) → ℂ :=
      fun x y =>
        longCodePaperCoordinateTailRealChainLabelSumC
          (q := q) (R := R) γ d k h a.1 x y
    have hm_nonneg : 0 ≤ m := by
      simpa [m] using
        (longCodePaperCoordinateTailCoeffMassValue_nonneg
          (q := q) (R := R) γ d k h a.1)
    have hpair :
        Probability.avg (fun x : LongCodePoint q (R + 1) =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
            (fun y => Complex.abs (pairSum x y) ^ (3 : ℕ)))
          ≤
        C * ((2 * m) ^ (3 / 2 : ℝ)) := by
      have hraw :=
        avg_gaussianMean_abs_longCodePaperRealChainBasisSumC_tailPairCoeff_le_wolff
          (q := q) (R := R) γ d k h a
      have hmass :
          ∑ α ∈ longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a,
            Complex.normSq
              (longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α)
            =
          2 * m := by
        simpa [m] using
          (longCodePaperCoordinateTailPairSupportMass_eq_double
            (q := q) (R := R) γ d k h a hne)
      simpa [pairSum, C, hmass] using hraw
    have htwist :
        Probability.avg (fun x : LongCodePoint q (R + 1) =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
            (fun y => Complex.abs (twistSum x y) ^ (3 : ℕ)))
          ≤
        C * ((2 * m) ^ (3 / 2 : ℝ)) := by
      simpa [twistSum, C, m] using
        (avg_gaussianMean_abs_longCodePaperRealChainBasisSumC_tailPairTwistedCoeff_le_wolff
          (q := q) (R := R) γ d k h a hne)
    have hpoint :
        ∀ x : LongCodePoint q (R + 1),
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
            (fun y => Complex.abs (oneSum x y) ^ (3 : ℕ))
            ≤
          (Real.sqrt 2 / 8) *
            (Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
              (fun y => Complex.abs (pairSum x y) ^ (3 : ℕ))
              +
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
              (fun y => Complex.abs (twistSum x y) ^ (3 : ℕ))) := by
      intro x
      have hP_int :
          Integrable
            (fun y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ =>
              Complex.abs (pairSum x y) ^ (3 : ℕ))
            (Gaussian.gaussianPi (longCodePaperRealGaussianDim q (R + 1))) := by
        exact integrable_abs_cube_longCodePaperRealChainBasisSumC
          (q := q) (R := R + 1)
          (s := longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a)
          k.1
          (fun α =>
            longCodePaperCoordinateTailPairCoeffC (q := q) (R := R) γ k h a α)
          x
      have hT_int :
          Integrable
            (fun y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ =>
              Complex.abs (twistSum x y) ^ (3 : ℕ))
            (Gaussian.gaussianPi (longCodePaperRealGaussianDim q (R + 1))) := by
        exact integrable_abs_cube_longCodePaperRealChainBasisSumC
          (q := q) (R := R + 1)
          (s := longCodePaperCoordinateTailPairSupport (q := q) (R := R) d k a)
          k.1
          (fun α =>
            longCodePaperCoordinateTailPairTwistedCoeffC (q := q) (R := R) γ k h a α)
          x
      have hF_int :
          Integrable
            (fun y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ =>
              Complex.abs (oneSum x y) ^ (3 : ℕ))
            (Gaussian.gaussianPi (longCodePaperRealGaussianDim q (R + 1))) := by
        simpa [oneSum] using
          (integrable_abs_cube_longCodePaperCoordinateTailRealChainLabelSumC
            (q := q) (R := R) γ d k h a.1 x)
      have hsum_int :
          Integrable
            (fun y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ =>
              Complex.abs (pairSum x y) ^ (3 : ℕ) + Complex.abs (twistSum x y) ^ (3 : ℕ))
            (Gaussian.gaussianPi (longCodePaperRealGaussianDim q (R + 1))) := by
        exact hP_int.add hT_int
      have hUpper_int :
          Integrable
            (fun y : Fin (longCodePaperRealGaussianDim q (R + 1)) → ℝ =>
              (Complex.abs (pairSum x y) ^ (3 : ℕ) + Complex.abs (twistSum x y) ^ (3 : ℕ)) *
                (Real.sqrt 2 / 8))
            (Gaussian.gaussianPi (longCodePaperRealGaussianDim q (R + 1))) := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          (hsum_int.const_mul (Real.sqrt 2 / 8))
      have hmono :
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
            (fun y => Complex.abs (oneSum x y) ^ (3 : ℕ))
            ≤
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
            (fun y =>
              (Complex.abs (pairSum x y) ^ (3 : ℕ) + Complex.abs (twistSum x y) ^ (3 : ℕ)) *
                (Real.sqrt 2 / 8)) := by
        refine gaussianMean_mono_of_integrable _ hF_int hUpper_int ?_
        intro y
        have hpair_eq : pairSum x y = oneSum x y + Complex.conj (oneSum x y) := by
          simpa [pairSum, oneSum] using
            (longCodePaperRealChainBasisSumC_tailPairCoeff_eq_label_add_conj
              (q := q) (R := R) γ d k h a hne x y)
        have htwist_eq :
            twistSum x y = Complex.I * oneSum x y + (-Complex.I) * Complex.conj (oneSum x y) := by
          simpa [twistSum, oneSum] using
            (longCodePaperRealChainBasisSumC_tailPairTwistedCoeff_eq_I_sub_conj
              (q := q) (R := R) γ d k h a hne x y)
        have hpair_cube :
            Complex.abs (pairSum x y) ^ (3 : ℕ)
              =
            8 * |Complex.re (oneSum x y)| ^ (3 : ℕ) := by
          rw [hpair_eq]
          have hreal :
              oneSum x y + Complex.conj (oneSum x y)
                =
              (((2 : ℝ) * Complex.re (oneSum x y) : ℝ) : ℂ) := by
            apply Complex.ext
            · simp
              ring
            · simp
          rw [hreal]
          simp
          ring
        have htwist_cube :
            Complex.abs (twistSum x y) ^ (3 : ℕ)
              =
            8 * |Complex.im (oneSum x y)| ^ (3 : ℕ) := by
          rw [htwist_eq]
          have himag :
              Complex.I * oneSum x y + (-Complex.I) * Complex.conj (oneSum x y)
                =
              (((-2 : ℝ) * Complex.im (oneSum x y) : ℝ) : ℂ) := by
            apply Complex.ext
            · simp
              ring
            · simp
          rw [himag]
          simp
          ring
        calc
          Complex.abs (oneSum x y) ^ (3 : ℕ)
              ≤
          Real.sqrt 2 * (|Complex.re (oneSum x y)| ^ (3 : ℕ) + |Complex.im (oneSum x y)| ^ (3 : ℕ)) := by
                exact complex_abs_cube_le_sqrt_two_mul_re_cube_add_im_cube (oneSum x y)
          _ =
          (Complex.abs (pairSum x y) ^ (3 : ℕ) + Complex.abs (twistSum x y) ^ (3 : ℕ)) *
            (Real.sqrt 2 / 8) := by
                rw [hpair_cube, htwist_cube]
                ring
      calc
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
          (fun y => Complex.abs (oneSum x y) ^ (3 : ℕ))
            ≤
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
          (fun y =>
            (Complex.abs (pairSum x y) ^ (3 : ℕ) + Complex.abs (twistSum x y) ^ (3 : ℕ)) *
              (Real.sqrt 2 / 8)) := hmono
        _ =
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
          (fun y => Complex.abs (pairSum x y) ^ (3 : ℕ) + Complex.abs (twistSum x y) ^ (3 : ℕ))
          * (Real.sqrt 2 / 8) := by
            rw [gaussianMean_mul_const]
        _ =
        (Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
          (fun y => Complex.abs (pairSum x y) ^ (3 : ℕ))
          +
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
          (fun y => Complex.abs (twistSum x y) ^ (3 : ℕ)))
          * (Real.sqrt 2 / 8) := by
            have hgauss_add :
                Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
                  (fun y =>
                    Complex.abs (pairSum x y) ^ (3 : ℕ) + Complex.abs (twistSum x y) ^ (3 : ℕ))
                  =
                Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
                  (fun y => Complex.abs (pairSum x y) ^ (3 : ℕ))
                  +
                Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
                  (fun y => Complex.abs (twistSum x y) ^ (3 : ℕ)) := by
              simpa [Gaussian.gaussianMean, gaussianMean] using
                (MeasureTheory.integral_add hP_int hT_int)
            rw [hgauss_add]
        _ =
        (Real.sqrt 2 / 8) *
          (Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
            (fun y => Complex.abs (pairSum x y) ^ (3 : ℕ))
            +
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
            (fun y => Complex.abs (twistSum x y) ^ (3 : ℕ))) := by
              ring
    have havg :
        Probability.avg (fun x : LongCodePoint q (R + 1) =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
            (fun y => Complex.abs (oneSum x y) ^ (3 : ℕ)))
          ≤
        Probability.avg (fun x : LongCodePoint q (R + 1) =>
          (Real.sqrt 2 / 8) *
            (Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
              (fun y => Complex.abs (pairSum x y) ^ (3 : ℕ))
              +
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
              (fun y => Complex.abs (twistSum x y) ^ (3 : ℕ)))) := by
      exact Slice.avg_le_avg_of_mono (fun x _ => hpoint x)
    have hconst :
        (Real.sqrt 2 / 8) *
            (((2 * m) ^ (3 / 2 : ℝ)) + ((2 * m) ^ (3 / 2 : ℝ)))
          =
        m ^ (3 / 2 : ℝ) := by
      have hsplit :
          ((2 * m) ^ (3 / 2 : ℝ)) + ((2 * m) ^ (3 / 2 : ℝ))
            =
          2 * ((2 * m) ^ (3 / 2 : ℝ)) := by
        ring
      rw [hsplit]
      have hmul :
          (2 * m) ^ (3 / 2 : ℝ) = (2 : ℝ) ^ (3 / 2 : ℝ) * m ^ (3 / 2 : ℝ) := by
        rw [Real.mul_rpow (show (0 : ℝ) ≤ 2 by positivity) hm_nonneg]
      rw [hmul]
      have htwo : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
        rw [show (3 / 2 : ℝ) = (3 : ℕ) * (1 / 2 : ℝ) by norm_num]
        rw [Real.rpow_natCast_mul (show (0 : ℝ) ≤ 2 by positivity)]
        norm_num
        rw [show (8 : ℝ) = 4 * 2 by norm_num]
        rw [Real.mul_rpow (by positivity) (by positivity)]
        norm_num [Real.sqrt_eq_rpow]
      rw [htwo]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by positivity)]
      calc
        (Real.sqrt 2 / 8) * (2 * (2 * Real.sqrt 2 * m ^ (3 / 2 : ℝ)))
            = ((Real.sqrt 2 * Real.sqrt 2) / 2) * m ^ (3 / 2 : ℝ) := by
                ring
        _ = m ^ (3 / 2 : ℝ) := by
              rw [hsq]
              ring
    calc
      Probability.avg (fun x : LongCodePoint q (R + 1) =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
          (fun y =>
            Complex.abs
              (longCodePaperCoordinateTailRealChainLabelSumC
                (q := q) (R := R) γ d k h a.1 x y) ^ (3 : ℕ)))
          =
      Probability.avg (fun x : LongCodePoint q (R + 1) =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
          (fun y => Complex.abs (oneSum x y) ^ (3 : ℕ))) := by
            rfl
      _ ≤ Probability.avg (fun x : LongCodePoint q (R + 1) =>
        (Real.sqrt 2 / 8) *
          (Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
            (fun y => Complex.abs (pairSum x y) ^ (3 : ℕ))
            +
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
            (fun y => Complex.abs (twistSum x y) ^ (3 : ℕ)))) := havg
      _ = (Real.sqrt 2 / 8) *
          (Probability.avg (fun x : LongCodePoint q (R + 1) =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
              (fun y => Complex.abs (pairSum x y) ^ (3 : ℕ)))
            +
          Probability.avg (fun x : LongCodePoint q (R + 1) =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q (R + 1))
              (fun y => Complex.abs (twistSum x y) ^ (3 : ℕ)))) := by
            rw [Probability.avg_mul_left, Probability.avg_add]
      _ ≤ (Real.sqrt 2 / 8) * (C * ((2 * m) ^ (3 / 2 : ℝ)) + C * ((2 * m) ^ (3 / 2 : ℝ))) := by
            gcongr
      _ = C * (m ^ (3 / 2 : ℝ)) := by
            calc
              (Real.sqrt 2 / 8) * (C * ((2 * m) ^ (3 / 2 : ℝ)) + C * ((2 * m) ^ (3 / 2 : ℝ)))
                  =
              C * ((Real.sqrt 2 / 8) *
                (((2 * m) ^ (3 / 2 : ℝ)) + ((2 * m) ^ (3 / 2 : ℝ))) ) := by
                    ring
              _ = C * (m ^ (3 / 2 : ℝ)) := by rw [hconst]

end

end UniqueGames.ConstantRegime
