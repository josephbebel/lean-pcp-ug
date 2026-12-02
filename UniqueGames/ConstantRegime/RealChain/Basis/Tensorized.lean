import Invariance.MOO.PropHyperconCoeff
import UniqueGames.ConstantRegime.RealChain.Basis.Parseval
import UniqueGames.LongCodeMOO.RealChain.Conjugation
import UniqueGames.ConstantRegime.RealChain.SymmetryData
import UniqueGames.ConstantRegime.RealChain.WeightedParseval
import UniqueGames.ConstantRegime.RealChain.Basis.StageReduction
import Gaussian.Measure.MeanComplex

/-!
# UniqueGames.ConstantRegime.RealChain.Basis.Tensorized

Generic tensorized `(2,3,η)` reduction for the corrected real-basis replacement chain.

This file does two things.

1. It packages the chain basis at stage `k` as a generic multilinear basis sum.
2. It instantiates the abstract degree-`d` theorem from
   `Invariance.MOO.PropHyperconCoeff` to reduce the stage bound to a noisy
   hypercontractive statement for this basis.
-/

namespace UniqueGames.ConstantRegime

open Gaussian
open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

theorem longCodePaperRealChainCoeff_conjSymmetric
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (g : LongCodeRealFunc q R) :
    LongCodePointConjSymmetric
      (fun β =>
        (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
          longCodeFourierCoeffReal (q := q) (R := R) g β)) := by
  intro β
  simp [longCodeDegree_neg,
    longCodeFourierCoeffReal_neg_eq_conj, Complex.conj_mul, Complex.conj_ofReal]

theorem conj_longCodePaperRealChainBasisSumC_local
    {q R : ℕ} [NeZero q]
    (s : Finset (LongCodePoint q R))
    (hs : LongCodePointNegClosed s)
    (c : LongCodePoint q R → ℂ)
    (hc : LongCodePointConjSymmetric c)
    (k : ℕ)
    (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    Complex.conj
      (longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y)
      =
    longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y := by
  unfold longCodePaperRealChainBasisSumC
  rw [Complex.conj_sum]
  refine Finset.sum_bij (fun β _ => -β) ?_ ?_ ?_ ?_
  · intro β hβ
    simpa [hs β] using hβ
  · intro β hβ β' hβ' hEq
    simpa using congrArg Neg.neg hEq
  · intro β hβ
    refine ⟨-β, ?_, by simp⟩
    simpa [hs β] using hβ
  · intro β hβ
    calc
      Complex.conj (c β * longCodePaperRealChainBasisC (q := q) (R := R) k β x y)
          = Complex.conj (c β) * Complex.conj
              (longCodePaperRealChainBasisC (q := q) (R := R) k β x y) := by
                rw [Complex.conj_mul]
      _ = c (-β) * Complex.conj
            (longCodePaperRealChainBasisC (q := q) (R := R) k β x y) := by
              rw [hc]
      _ = c (-β) * longCodePaperRealChainBasisC (q := q) (R := R) k (-β) x y := by
            rw [longCodePaperRealChainBasisC_neg_eq_conj]

theorem longCodePaperRealChainPolyC_eq_sum_basis
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (k : ℕ) (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainPolyC (q := q) (R := R) γ d h k x y
      =
    longCodePaperRealChainBasisSumC (q := q) (R := R)
      (Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β ≤ d))
      k
      (fun β =>
        (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
          longCodeFourierCoeffReal (q := q) (R := R) h β))
      x y := by
  unfold longCodePaperRealChainPolyC longCodePaperRealChainBasisSumC
  refine Finset.sum_congr rfl ?_
  intro β hβ
  simp [longCodePaperRealChainBasisC, mul_assoc, mul_left_comm, mul_comm]

theorem conj_longCodePaperRealChainPolyC
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (k : ℕ) (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    Complex.conj
        (longCodePaperRealChainPolyC (q := q) (R := R) γ d h k x y)
      =
    longCodePaperRealChainPolyC (q := q) (R := R) γ d h k x y := by
  rw [longCodePaperRealChainPolyC_eq_sum_basis (q := q) (R := R) γ d h k x y]
  let s : Finset (LongCodePoint q R) :=
    Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β ≤ d)
  let c : LongCodePoint q R → ℂ := fun β =>
    (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
      longCodeFourierCoeffReal (q := q) (R := R) h β)
  have hs : LongCodePointNegClosed s :=
    longCodePointNegClosed_lowDegreeFilter (q := q) (R := R) d
  have hc : LongCodePointConjSymmetric c :=
    longCodePaperRealChainCoeff_conjSymmetric (q := q) (R := R) γ h
  simpa [s, c] using
    conj_longCodePaperRealChainBasisSumC_local (q := q) (R := R) s hs c hc k x y

theorem longCodePaperRealChainPolyC_im_eq_zero
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (k : ℕ) (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    (longCodePaperRealChainPolyC (q := q) (R := R) γ d h k x y).im = 0 := by
  have him :=
    congrArg Complex.im
      (conj_longCodePaperRealChainPolyC (q := q) (R := R) γ d h k x y)
  have him' :
      -(longCodePaperRealChainPolyC (q := q) (R := R) γ d h k x y).im =
        (longCodePaperRealChainPolyC (q := q) (R := R) γ d h k x y).im := by
    simpa using him
  linarith

theorem longCodePaperRealChainPolyC_eq_ofReal
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (k : ℕ) (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    longCodePaperRealChainPolyC (q := q) (R := R) γ d h k x y
      =
    (longCodePaperRealChainPoly (q := q) (R := R) γ d h k x y : ℂ) := by
  apply Complex.ext
  · simp [longCodePaperRealChainPoly]
  · simpa [longCodePaperRealChainPoly] using
      (longCodePaperRealChainPolyC_im_eq_zero (q := q) (R := R) γ d h k x y)

theorem longCodePaperRealChainPoly_sq_eq_normSq
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (k : ℕ) (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    (longCodePaperRealChainPoly (q := q) (R := R) γ d h k x y) ^ (2 : ℕ)
      =
    Complex.normSq (longCodePaperRealChainPolyC (q := q) (R := R) γ d h k x y) := by
  rw [longCodePaperRealChainPolyC_eq_ofReal (q := q) (R := R) γ d h k x y]
  simp [pow_two]

theorem abs_longCodePaperRealChainPoly_eq_cabs
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (h : LongCodeRealFunc q R)
    (k : ℕ) (x : LongCodePoint q R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    |longCodePaperRealChainPoly (q := q) (R := R) γ d h k x y|
      =
    Complex.abs (longCodePaperRealChainPolyC (q := q) (R := R) γ d h k x y) := by
  rw [longCodePaperRealChainPolyC_eq_ofReal (q := q) (R := R) γ d h k x y]
  simp

/-- Noisy `(2,3,η)` hypercontractive input for the corrected chain basis. -/
def MooUniformQaryPaperRealChainBasisHypercontractiveAt
    (q : ℕ) [NeZero q] (η : ℝ) : Prop :=
  ∀ {R : ℕ} [NeZero R],
    ∀ d : ℕ, ∀ k : ℕ,
      ∀ s : Finset (LongCodePoint q R),
        (∀ β ∈ s, longCodeDegree (q := q) β ≤ d) →
      ∀ c : LongCodePoint q R → ℂ,
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              Complex.abs
                (longCodePaperRealChainBasisSumC (q := q) (R := R) s k
                  (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
                  x y) ^ (3 : ℕ)))
          ≤
        (Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              Complex.normSq
                (longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y))))
          ^ (3 / 2 : ℝ)

/-- Noisy `(2,3,η)` hypercontractive input for the corrected chain basis on the symmetric
coefficient class coming from real-valued data. -/
def MooUniformQaryPaperRealChainBasisHypercontractiveAtSymm
    (q : ℕ) [NeZero q] (η : ℝ) : Prop :=
  ∀ {R : ℕ} [NeZero R],
    ∀ d : ℕ, ∀ k : ℕ, k ≤ R →
      ∀ s : Finset (LongCodePoint q R),
        LongCodePointNegClosed s →
        (∀ β ∈ s, longCodeDegree (q := q) β ≤ d) →
      ∀ c : LongCodePoint q R → ℂ,
        LongCodePointConjSymmetric c →
        Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              Complex.abs
                (longCodePaperRealChainBasisSumC (q := q) (R := R) s k
                  (fun β => (((η ^ longCodeDegree (q := q) β : ℝ) : ℂ) * c β))
                  x y) ^ (3 : ℕ)))
          ≤
        (Probability.avg (fun x : LongCodePoint q R =>
          Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
            (fun y =>
              Complex.normSq
                (longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y))))
          ^ (3 / 2 : ℝ)

theorem mooUniformQaryPaperRealChainStageHypercontractive_of_basisHypercontractiveAt
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hηcube : (η⁻¹ : ℝ) ^ (3 : ℕ) = 8 * Real.sqrt q)
    (hHC : MooUniformQaryPaperRealChainBasisHypercontractiveAt q η) :
    MooUniformQaryPaperRealChainStageHypercontractive q := by
  intro γ d R _ g k hk
  let s : Finset (LongCodePoint q R) :=
    Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β ≤ d)
  let c : LongCodePoint q R → ℂ := fun β =>
    (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
      longCodeFourierCoeffReal (q := q) (R := R) g β)
  let moment3 : (LongCodePoint q R → ℂ) → ℝ := fun a =>
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          Complex.abs
            (longCodePaperRealChainBasisSumC (q := q) (R := R) s k a x y) ^ (3 : ℕ)))
  let moment2 : (LongCodePoint q R → ℂ) → ℝ := fun a =>
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          Complex.normSq
            (longCodePaperRealChainBasisSumC (q := q) (R := R) s k a x y)))
  have hsdeg : ∀ β ∈ s, longCodeDegree (q := q) β ≤ d := by
    intro β hβ
    exact (Finset.mem_filter.mp hβ).2
  have hnoise :
      ∀ a : LongCodePoint q R → ℂ,
        moment3 (fun i => (((η ^ longCodeDegree (q := q) i : ℝ) : ℂ) * a i))
          ≤ (moment2 a) ^ (3 / 2 : ℝ) := by
    intro a
    simpa [moment3, moment2, s, mul_assoc, mul_left_comm, mul_comm] using
      hHC d k s hsdeg a
  have hdiag :
      ∀ a : LongCodePoint q R → ℂ,
        moment2 a = Finset.sum s (fun i => Complex.normSq (a i)) := by
    intro a
    exact avg_gaussianMean_normSq_longCodePaperRealChainBasisSumC_eq_sum_normSq
      (q := q) (R := R) s k hk a
  have hmain :=
    Invariance.MOO.cubicMoment_le_of_noisy23 s (fun β => longCodeDegree (q := q) β) d
      moment3 moment2 η hη0 hη1 hnoise hdiag c hsdeg
  have hmoment3 :
      moment3 c
        =
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            |longCodePaperRealChainPoly (q := q) (R := R) γ d g k x y| ^ (3 : ℕ))) := by
    unfold moment3 c
    refine Probability.avg_eq_of_const ?_
    intro x
    refine congrArg (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)) ?_
    funext y
    have habs :
        Complex.abs (longCodePaperRealChainPolyC (q := q) (R := R) γ d g k x y)
          =
        Complex.abs
          (longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y) := by
      simpa [s, c] using congrArg Complex.abs
        (longCodePaperRealChainPolyC_eq_sum_basis (q := q) (R := R) γ d g k x y)
    rw [abs_longCodePaperRealChainPoly_eq_cabs (q := q) (R := R) γ d g k x y]
    rw [habs]
  have hmoment2 :
      moment2 c
        =
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            (longCodePaperRealChainPoly (q := q) (R := R) γ d g k x y) ^ (2 : ℕ))) := by
    unfold moment2 c
    calc
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            Complex.normSq
              (longCodePaperRealChainBasisSumC (q := q) (R := R) s k
                (fun β =>
                  (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
                    longCodeFourierCoeffReal (q := q) (R := R) g β)) x y)))
        =
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            Complex.normSq
              (longCodePaperRealChainPolyC (q := q) (R := R) γ d g k x y))) := by
        refine Probability.avg_eq_of_const ?_
        intro x
        refine congrArg (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)) ?_
        funext y
        rw [longCodePaperRealChainPolyC_eq_sum_basis (q := q) (R := R) γ d g k x y]
      _ =
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            (longCodePaperRealChainPoly (q := q) (R := R) γ d g k x y) ^ (2 : ℕ))) := by
        refine Probability.avg_eq_of_const ?_
        intro x
        refine congrArg (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)) ?_
        funext y
        exact (longCodePaperRealChainPoly_sq_eq_normSq
          (q := q) (R := R) γ d g k x y).symm
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          |longCodePaperRealChainPoly (q := q) (R := R) γ d g k x y| ^ (3 : ℕ)))
      = moment3 c := by symm; exact hmoment3
    _ ≤ ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) * (moment2 c) ^ (3 / 2 : ℝ) := hmain
    _ = ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) *
          (Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
              (fun y =>
                (longCodePaperRealChainPoly (q := q) (R := R) γ d g k x y) ^ (2 : ℕ))))
            ^ (3 / 2 : ℝ) := by rw [hmoment2]
    _ = (8 * Real.sqrt q) ^ d *
          (Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
              (fun y =>
                (longCodePaperRealChainPoly (q := q) (R := R) γ d g k x y) ^ (2 : ℕ))))
            ^ (3 / 2 : ℝ) := by
          congr 1
          calc
            (η⁻¹ : ℝ) ^ (3 * d : ℕ) = ((η⁻¹ : ℝ) ^ (3 : ℕ)) ^ d := by
              rw [pow_mul]
            _ = (8 * Real.sqrt q) ^ d := by rw [hηcube]

theorem mooUniformQaryPaperRealChainStageHypercontractive_of_basisHypercontractiveAtSymm
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hηcube : (η⁻¹ : ℝ) ^ (3 : ℕ) = 8 * Real.sqrt q)
    (hHC : MooUniformQaryPaperRealChainBasisHypercontractiveAtSymm q η) :
    MooUniformQaryPaperRealChainStageHypercontractive q := by
  intro γ d R _ g k hk
  let s : Finset (LongCodePoint q R) :=
    Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β ≤ d)
  let c : LongCodePoint q R → ℂ := fun β =>
    (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
      longCodeFourierCoeffReal (q := q) (R := R) g β)
  let moment3 : (LongCodePoint q R → ℂ) → ℝ := fun a =>
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          Complex.abs
            (longCodePaperRealChainBasisSumC (q := q) (R := R) s k a x y) ^ (3 : ℕ)))
  let moment2 : (LongCodePoint q R → ℂ) → ℝ := fun a =>
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          Complex.normSq
            (longCodePaperRealChainBasisSumC (q := q) (R := R) s k a x y)))
  have hs : LongCodePointNegClosed s :=
    longCodePointNegClosed_lowDegreeFilter (q := q) (R := R) d
  have hsdeg : ∀ β ∈ s, longCodeDegree (q := q) β ≤ d := by
    intro β hβ
    exact (Finset.mem_filter.mp hβ).2
  have hc : LongCodePointConjSymmetric c :=
    longCodePaperRealChainCoeff_conjSymmetric (q := q) (R := R) γ g
  have hmain :=
    by
      let a : LongCodePoint q R → ℂ := fun i =>
        ((((η ^ longCodeDegree (q := q) i)⁻¹ : ℝ) : ℂ) * c i)
      have ha_symm : LongCodePointConjSymmetric a := by
        intro β
        dsimp [a]
        rw [hc β, longCodeDegree_neg]
        simp [Complex.conj_mul, Complex.conj_ofReal]
      have hscale :
          (fun i =>
            (((η ^ longCodeDegree (q := q) i : ℝ) : ℂ) * a i)) = c := by
        funext i
        dsimp [a]
        have hpow_ne : (η ^ longCodeDegree (q := q) i : ℝ) ≠ 0 := by
          exact pow_ne_zero _ (ne_of_gt hη0)
        have hmulR :
            (η ^ longCodeDegree (q := q) i : ℝ) *
              (η ^ longCodeDegree (q := q) i)⁻¹ = 1 := by
          field_simp [hpow_ne]
        have hmulC :
            (((η ^ longCodeDegree (q := q) i : ℝ) : ℂ) *
              (((η ^ longCodeDegree (q := q) i)⁻¹ : ℝ) : ℂ)) = 1 := by
          exact_mod_cast hmulR
        calc
          (((η ^ longCodeDegree (q := q) i : ℝ) : ℂ) *
              ((((η ^ longCodeDegree (q := q) i)⁻¹ : ℝ) : ℂ) * c i))
              =
            ((((η ^ longCodeDegree (q := q) i : ℝ) : ℂ) *
              (((η ^ longCodeDegree (q := q) i)⁻¹ : ℝ) : ℂ)) * c i) := by ring
          _ = 1 * c i := by rw [hmulC]
          _ = c i := by simp
      have hnoise :
          moment3 (fun i => (((η ^ longCodeDegree (q := q) i : ℝ) : ℂ) * a i))
            ≤ (moment2 a) ^ (3 / 2 : ℝ) := by
        simpa [moment3, moment2, s, mul_assoc, mul_left_comm, mul_comm] using
          hHC d k hk s hs hsdeg a ha_symm
      have hdiag :
          ∀ b : LongCodePoint q R → ℂ,
            moment2 b = Finset.sum s (fun i => Complex.normSq (b i)) := by
        intro b
        exact avg_gaussianMean_normSq_longCodePaperRealChainBasisSumC_eq_sum_normSq
          (q := q) (R := R) s k hk b
      have hηinv_ge_one : 1 ≤ (η⁻¹ : ℝ) := by
        exact (one_le_inv₀ hη0).2 hη1
      have hterm_bound :
          ∀ i ∈ s,
            Complex.normSq (a i)
              ≤
            ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * Complex.normSq (c i) := by
        intro i hi
        have hdeg_le : longCodeDegree (q := q) i ≤ d := hsdeg i hi
        have hsquare_le :
            (((η ^ longCodeDegree (q := q) i)⁻¹ : ℝ) ^ (2 : ℕ))
              ≤
            ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) := by
          calc
            (((η ^ longCodeDegree (q := q) i)⁻¹ : ℝ) ^ (2 : ℕ))
                = ((η⁻¹ : ℝ) ^ (2 * longCodeDegree (q := q) i : ℕ)) := by
                    rw [inv_pow, ← pow_mul, Nat.mul_comm, ← inv_pow]
            _ ≤ ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) := by
                  exact pow_le_pow_right₀ hηinv_ge_one (Nat.mul_le_mul_left 2 hdeg_le)
        calc
          Complex.normSq (a i)
              = (((η ^ longCodeDegree (q := q) i)⁻¹ : ℝ) ^ (2 : ℕ)) *
                  Complex.normSq (c i) := by
                    dsimp [a]
                    rw [Complex.normSq_mul, Complex.normSq_ofReal]
                    ring
          _ ≤ ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * Complex.normSq (c i) := by
                exact mul_le_mul_of_nonneg_right hsquare_le (Complex.normSq_nonneg _)
      have hmoment2_nonneg : 0 ≤ moment2 c := by
        rw [hdiag c]
        exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
      have hmoment2_a_le :
          moment2 a
            ≤
          ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * moment2 c := by
        rw [hdiag a]
        calc
          Finset.sum s (fun i => Complex.normSq (a i))
              ≤
            Finset.sum s (fun i => ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * Complex.normSq (c i)) := by
                exact Finset.sum_le_sum fun i hi => hterm_bound i hi
          _ = ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * Finset.sum s (fun i => Complex.normSq (c i)) := by
                rw [Finset.mul_sum]
          _ = ((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * moment2 c := by rw [hdiag c]
      have hmoment2_a_nonneg : 0 ≤ moment2 a := by
        rw [hdiag a]
        exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
      have hpow_eval :
          ((((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * moment2 c) ^ (3 / 2 : ℝ))
            =
          ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) * (moment2 c) ^ (3 / 2 : ℝ) := by
        have hηinv_nonneg : 0 ≤ (η⁻¹ : ℝ) := inv_nonneg.2 (le_of_lt hη0)
        calc
          ((((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * moment2 c) ^ (3 / 2 : ℝ))
              =
            (((η⁻¹ : ℝ) ^ (2 * d : ℕ)) ^ (3 / 2 : ℝ)) * (moment2 c) ^ (3 / 2 : ℝ) := by
                  rw [Real.mul_rpow (pow_nonneg hηinv_nonneg _) hmoment2_nonneg]
          _ = ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) * (moment2 c) ^ (3 / 2 : ℝ) := by
                congr 1
                calc
                  (((η⁻¹ : ℝ) ^ (2 * d : ℕ)) ^ (3 / 2 : ℝ))
                      =
                    ((η⁻¹ : ℝ) ^ ((2 * d : ℕ) : ℝ)) ^ (3 / 2 : ℝ) := by
                        rw [← Real.rpow_natCast]
                  _ = (η⁻¹ : ℝ) ^ (((2 * d : ℕ) : ℝ) * (3 / 2 : ℝ)) := by
                        rw [← Real.rpow_mul hηinv_nonneg]
                  _ = (η⁻¹ : ℝ) ^ ((3 * d : ℕ) : ℝ) := by
                        congr 1
                        norm_num [Nat.cast_mul]
                        ring
                  _ = ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) := by
                        rw [Real.rpow_natCast]
      calc
        moment3 c
            = moment3 (fun i => (((η ^ longCodeDegree (q := q) i : ℝ) : ℂ) * a i)) := by
                rw [hscale]
        _ ≤ (moment2 a) ^ (3 / 2 : ℝ) := hnoise
        _ ≤ ((((η⁻¹ : ℝ) ^ (2 * d : ℕ)) * moment2 c) ^ (3 / 2 : ℝ)) := by
              exact Real.rpow_le_rpow hmoment2_a_nonneg hmoment2_a_le (by positivity)
        _ = ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) * (moment2 c) ^ (3 / 2 : ℝ) := hpow_eval
  have hmoment3 :
      moment3 c
        =
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            |longCodePaperRealChainPoly (q := q) (R := R) γ d g k x y| ^ (3 : ℕ))) := by
    unfold moment3 c
    refine Probability.avg_eq_of_const ?_
    intro x
    refine congrArg (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)) ?_
    funext y
    have habs :
        Complex.abs (longCodePaperRealChainPolyC (q := q) (R := R) γ d g k x y)
          =
        Complex.abs
          (longCodePaperRealChainBasisSumC (q := q) (R := R) s k c x y) := by
      simpa [s, c] using congrArg Complex.abs
        (longCodePaperRealChainPolyC_eq_sum_basis (q := q) (R := R) γ d g k x y)
    rw [abs_longCodePaperRealChainPoly_eq_cabs (q := q) (R := R) γ d g k x y]
    rw [habs]
  have hmoment2 :
      moment2 c
        =
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            (longCodePaperRealChainPoly (q := q) (R := R) γ d g k x y) ^ (2 : ℕ))) := by
    unfold moment2 c
    calc
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            Complex.normSq
              (longCodePaperRealChainBasisSumC (q := q) (R := R) s k
                (fun β =>
                  (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
                    longCodeFourierCoeffReal (q := q) (R := R) g β)) x y)))
        =
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            Complex.normSq
              (longCodePaperRealChainPolyC (q := q) (R := R) γ d g k x y))) := by
        refine Probability.avg_eq_of_const ?_
        intro x
        refine congrArg (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)) ?_
        funext y
        rw [longCodePaperRealChainPolyC_eq_sum_basis (q := q) (R := R) γ d g k x y]
      _ =
      Probability.avg (fun x : LongCodePoint q R =>
        Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
          (fun y =>
            (longCodePaperRealChainPoly (q := q) (R := R) γ d g k x y) ^ (2 : ℕ))) := by
        refine Probability.avg_eq_of_const ?_
        intro x
        refine congrArg (Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)) ?_
        funext y
        exact (longCodePaperRealChainPoly_sq_eq_normSq
          (q := q) (R := R) γ d g k x y).symm
  calc
    Probability.avg (fun x : LongCodePoint q R =>
      Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
        (fun y =>
          |longCodePaperRealChainPoly (q := q) (R := R) γ d g k x y| ^ (3 : ℕ)))
      = moment3 c := by
        symm
        exact hmoment3
    _ ≤ ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) * (moment2 c) ^ (3 / 2 : ℝ) := hmain
    _ = ((η⁻¹ : ℝ) ^ (3 * d : ℕ)) *
          (Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
              (fun y =>
                (longCodePaperRealChainPoly (q := q) (R := R) γ d g k x y) ^ (2 : ℕ))))
            ^ (3 / 2 : ℝ) := by rw [hmoment2]
    _ = (8 * Real.sqrt q) ^ d *
          (Probability.avg (fun x : LongCodePoint q R =>
            Gaussian.gaussianMean (longCodePaperRealGaussianDim q R)
              (fun y =>
                (longCodePaperRealChainPoly (q := q) (R := R) γ d g k x y) ^ (2 : ℕ))))
            ^ (3 / 2 : ℝ) := by
          congr 1
          calc
            (η⁻¹ : ℝ) ^ (3 * d : ℕ) = ((η⁻¹ : ℝ) ^ (3 : ℕ)) ^ d := by
              rw [pow_mul]
            _ = (8 * Real.sqrt q) ^ d := by rw [hηcube]

theorem mooUniformQaryPaperRealChainDiscreteHypercontractive_of_basisHypercontractiveAt
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hηcube : (η⁻¹ : ℝ) ^ (3 : ℕ) = 8 * Real.sqrt q)
    (hHC : MooUniformQaryPaperRealChainBasisHypercontractiveAt q η) :
    MooUniformQaryPaperRealChainDiscreteHypercontractive q := by
  exact
    mooUniformQaryPaperRealChainDiscreteHypercontractive_of_stage
      (q := q)
      (mooUniformQaryPaperRealChainStageHypercontractive_of_basisHypercontractiveAt
        (q := q) hη0 hη1 hηcube hHC)

theorem mooUniformQaryPaperRealChainGaussianHypercontractive_of_basisHypercontractiveAt
    {q : ℕ} [NeZero q]
    {η : ℝ}
    (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hηcube : (η⁻¹ : ℝ) ^ (3 : ℕ) = 8 * Real.sqrt q)
    (hHC : MooUniformQaryPaperRealChainBasisHypercontractiveAt q η) :
    MooUniformQaryPaperRealChainGaussianHypercontractive q := by
  exact
    mooUniformQaryPaperRealChainGaussianHypercontractive_of_stage
      (q := q)
      (mooUniformQaryPaperRealChainStageHypercontractive_of_basisHypercontractiveAt
        (q := q) hη0 hη1 hηcube hHC)

end

end UniqueGames.ConstantRegime
