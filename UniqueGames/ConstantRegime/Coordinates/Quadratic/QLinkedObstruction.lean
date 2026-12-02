import UniqueGames.ConstantRegime.Coordinates.Quadratic.QLinked
import UniqueGames.ConstantRegime.RealChain.SymmetricReconstruction
import UniqueGames.LongCodeMOO.RealChain.Ensemble.PairingAlgebra

/-!
# UniqueGames.ConstantRegime.Coordinates.Quadratic.QLinkedObstruction

Concrete obstruction to the current q-linked weighted base-deviation theorem.

The active counterexample is the binary (`q = 2`) function on two coordinates with Fourier support
`{0, β₀, β₁}`, where `β₀` is active and `β₁` is inactive.  For this example the left-hand side of
`MooUniformQaryPaperCoordinateExplicitZetaWeightedBaseDeviationInactiveBoundConcreteQLinkedLam`
scales like `Inf₀`, not `Inf₀^(3/2)`, so the current theorem shape is false.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

def qLinkedCounterexampleBeta0 : LongCodePoint 2 2 :=
  Function.update 0 (0 : Fin 2) 1

def qLinkedCounterexampleBeta1 : LongCodePoint 2 2 :=
  Function.update 0 (1 : Fin 2) 1

def qLinkedCounterexampleSupport : Finset (LongCodePoint 2 2) :=
  insert 0 (insert qLinkedCounterexampleBeta0 {qLinkedCounterexampleBeta1})

def qLinkedCounterexampleCoeff : LongCodePoint 2 2 → ℂ := fun β =>
  if β = 0 then
    (1 / 2 : ℂ)
  else if β = qLinkedCounterexampleBeta0 then
    (1 / 128 : ℂ)
  else if β = qLinkedCounterexampleBeta1 then
    (1 / 4 : ℂ)
  else
    0

lemma qLinkedCounterexampleBeta0_ne_zero :
    qLinkedCounterexampleBeta0 ≠ (0 : LongCodePoint 2 2) := by
  native_decide

lemma qLinkedCounterexampleBeta1_ne_zero :
    qLinkedCounterexampleBeta1 ≠ (0 : LongCodePoint 2 2) := by
  native_decide

lemma qLinkedCounterexampleBeta0_ne_beta1 :
    qLinkedCounterexampleBeta0 ≠ qLinkedCounterexampleBeta1 := by
  native_decide

lemma qLinkedCounterexampleBeta1_ne_beta0 :
    qLinkedCounterexampleBeta1 ≠ qLinkedCounterexampleBeta0 := by
  intro hEq
  exact qLinkedCounterexampleBeta0_ne_beta1 hEq.symm

lemma neg_eq_self_longCodePoint_two
    (β : LongCodePoint 2 2) :
    -β = β := by
  have h : ∀ β : LongCodePoint 2 2, -β = β := by
    native_decide
  exact h β

lemma qLinkedCounterexampleSupport_negClosed :
    LongCodePointNegClosed qLinkedCounterexampleSupport := by
  intro β
  exact Iff.of_eq (congrArg (fun γ => γ ∈ qLinkedCounterexampleSupport)
    (neg_eq_self_longCodePoint_two β).symm)

lemma qLinkedCounterexampleCoeff_conjSymmetric :
    LongCodePointConjSymmetric qLinkedCounterexampleCoeff := by
  intro β
  calc
    qLinkedCounterexampleCoeff (-β) = qLinkedCounterexampleCoeff β :=
      congrArg qLinkedCounterexampleCoeff (neg_eq_self_longCodePoint_two β)
    _ = Complex.conj (qLinkedCounterexampleCoeff β) := by
      unfold qLinkedCounterexampleCoeff
      split_ifs <;> apply Complex.ext <;> norm_num

def qLinkedCounterexample : LongCodeRealFunc 2 2 :=
  longCodeSparseBasisSumR
    qLinkedCounterexampleSupport
    qLinkedCounterexampleCoeff

lemma qLinkedCounterexampleCoeff_zero :
    qLinkedCounterexampleCoeff 0 = (1 / 2 : ℂ) := by
  unfold qLinkedCounterexampleCoeff
  simp

lemma qLinkedCounterexampleCoeff_beta0 :
    qLinkedCounterexampleCoeff qLinkedCounterexampleBeta0 = (1 / 128 : ℂ) := by
  unfold qLinkedCounterexampleCoeff
  simp [qLinkedCounterexampleBeta0_ne_zero]

lemma qLinkedCounterexampleCoeff_beta1 :
    qLinkedCounterexampleCoeff qLinkedCounterexampleBeta1 = (1 / 4 : ℂ) := by
  unfold qLinkedCounterexampleCoeff
  simp [qLinkedCounterexampleBeta1_ne_zero, qLinkedCounterexampleBeta1_ne_beta0]

lemma qLinkedCounterexampleFourierCoeff
    (β : LongCodePoint 2 2) :
    longCodeFourierCoeffReal (q := 2) (R := 2) qLinkedCounterexample β =
      if β ∈ qLinkedCounterexampleSupport then qLinkedCounterexampleCoeff β else 0 := by
  simpa [qLinkedCounterexample] using
    longCodeFourierCoeffReal_sparseBasisSumR
      (q := 2) (R := 2)
      qLinkedCounterexampleSupport
      qLinkedCounterexampleSupport_negClosed
      qLinkedCounterexampleCoeff
      qLinkedCounterexampleCoeff_conjSymmetric
      β

lemma longCodeChar_im_eq_zero_two
    (β x : LongCodePoint 2 2) :
    (longCodeChar (q := 2) β x).im = 0 := by
  have hβ : -β = β := neg_eq_self_longCodePoint_two β
  have hconj :
      longCodeChar (q := 2) β x =
        Complex.conj (longCodeChar (q := 2) β x) := by
    calc
      longCodeChar (q := 2) β x = longCodeChar (q := 2) (-β) x := by
        exact congrArg (fun γ => longCodeChar (q := 2) γ x) hβ.symm
      _ = Complex.conj (longCodeChar (q := 2) β x) := by
        exact longCodeChar_neg_eq_conj β x
  have him :
      (longCodeChar (q := 2) β x).im = -(longCodeChar (q := 2) β x).im := by
    simpa using congrArg Complex.im hconj
  linarith

lemma longCodeChar_normSq_eq_one_two
    (β x : LongCodePoint 2 2) :
    Complex.normSq (longCodeChar (q := 2) β x) = 1 := by
  have hmul :=
    longCodeChar_mul_conj_eq_subChar (q := 2) β β x
  have hchar0 : longCodeChar (q := 2) (β - β) x = 1 := by
    simp [longCodeChar]
  rw [hchar0] at hmul
  have hre := congrArg Complex.re hmul
  simpa [Complex.normSq, pow_two, mul_comm, mul_left_comm, mul_assoc] using hre

lemma longCodeChar_ne_zero_two
    (β x : LongCodePoint 2 2) :
    longCodeChar (q := 2) β x ≠ 0 := by
  intro hzero
  have hnorm := longCodeChar_normSq_eq_one_two β x
  rw [hzero] at hnorm
  norm_num at hnorm

lemma longCodeChar_re_sq_eq_one_two
    (β x : LongCodePoint 2 2) :
    ((longCodeChar (q := 2) β x).re) ^ (2 : ℕ) = 1 := by
  have hnorm : Complex.normSq (longCodeChar (q := 2) β x) = 1 :=
    longCodeChar_normSq_eq_one_two β x
  have him : (longCodeChar (q := 2) β x).im = 0 :=
    longCodeChar_im_eq_zero_two β x
  have hsq :
      (longCodeChar (q := 2) β x).re * (longCodeChar (q := 2) β x).re +
          (longCodeChar (q := 2) β x).im * (longCodeChar (q := 2) β x).im =
        1 := by
    simpa [Complex.normSq] using hnorm
  nlinarith [hsq, him]

lemma qLinkedCounterexample_formulaC
    (x : LongCodePoint 2 2) :
    ((qLinkedCounterexample x : ℝ) : ℂ) =
      (1 / 2 : ℂ) +
        (1 / 128 : ℂ) * longCodeChar (q := 2) qLinkedCounterexampleBeta0 x +
        (1 / 4 : ℂ) * longCodeChar (q := 2) qLinkedCounterexampleBeta1 x := by
  have hzero_not_mem :
      (0 : LongCodePoint 2 2) ∉
        ({qLinkedCounterexampleBeta0, qLinkedCounterexampleBeta1} :
          Finset (LongCodePoint 2 2)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · exact fun hEq => qLinkedCounterexampleBeta0_ne_zero hEq.symm
    · exact fun hEq => qLinkedCounterexampleBeta1_ne_zero hEq.symm
  calc
    ((qLinkedCounterexample x : ℝ) : ℂ) =
        longCodeSparseBasisSumC
          (q := 2) (R := 2)
          qLinkedCounterexampleSupport
          qLinkedCounterexampleCoeff
          x := by
      symm
      exact
        longCodeSparseBasisSumC_eq_ofReal
          (q := 2) (R := 2)
          qLinkedCounterexampleSupport
          qLinkedCounterexampleSupport_negClosed
          qLinkedCounterexampleCoeff
          qLinkedCounterexampleCoeff_conjSymmetric
          x
    _ =
        qLinkedCounterexampleCoeff 0 * longCodeChar (q := 2) 0 x +
          ∑ y ∈ ({qLinkedCounterexampleBeta0, qLinkedCounterexampleBeta1} :
              Finset (LongCodePoint 2 2)),
            qLinkedCounterexampleCoeff y * longCodeChar (q := 2) y x := by
      unfold longCodeSparseBasisSumC qLinkedCounterexampleSupport
      rw [Finset.sum_insert hzero_not_mem]
    _ =
        qLinkedCounterexampleCoeff 0 * longCodeChar (q := 2) 0 x +
          (qLinkedCounterexampleCoeff qLinkedCounterexampleBeta0 *
              longCodeChar (q := 2) qLinkedCounterexampleBeta0 x +
            qLinkedCounterexampleCoeff qLinkedCounterexampleBeta1 *
              longCodeChar (q := 2) qLinkedCounterexampleBeta1 x) := by
      rw [Finset.sum_pair qLinkedCounterexampleBeta0_ne_beta1]
    _ =
        (1 / 2 : ℂ) +
          (1 / 128 : ℂ) * longCodeChar (q := 2) qLinkedCounterexampleBeta0 x +
          (1 / 4 : ℂ) * longCodeChar (q := 2) qLinkedCounterexampleBeta1 x := by
      simp [qLinkedCounterexampleCoeff_zero, qLinkedCounterexampleCoeff_beta0,
        qLinkedCounterexampleCoeff_beta1, longCodeChar]
      ring_nf

lemma qLinkedCounterexample_formula
    (x : LongCodePoint 2 2) :
    qLinkedCounterexample x =
      (1 / 2 : ℝ) +
        (1 / 128 : ℝ) * (longCodeChar (q := 2) qLinkedCounterexampleBeta0 x).re +
        (1 / 4 : ℝ) * (longCodeChar (q := 2) qLinkedCounterexampleBeta1 x).re := by
  have hre := congrArg Complex.re (qLinkedCounterexample_formulaC x)
  simpa [Complex.add_re, mul_comm, mul_left_comm, mul_assoc] using hre

lemma qLinkedCounterexample_nonneg
    (x : LongCodePoint 2 2) :
    0 ≤ qLinkedCounterexample x := by
  rw [qLinkedCounterexample_formula]
  have h0 :
      -1 ≤ (longCodeChar (q := 2) qLinkedCounterexampleBeta0 x).re := by
    have hs := longCodeChar_re_sq_eq_one_two qLinkedCounterexampleBeta0 x
    nlinarith
  have h1 :
      -1 ≤ (longCodeChar (q := 2) qLinkedCounterexampleBeta1 x).re := by
    have hs := longCodeChar_re_sq_eq_one_two qLinkedCounterexampleBeta1 x
    nlinarith
  nlinarith

lemma qLinkedCounterexample_le_one
    (x : LongCodePoint 2 2) :
    qLinkedCounterexample x ≤ 1 := by
  rw [qLinkedCounterexample_formula]
  have h0 :
      (longCodeChar (q := 2) qLinkedCounterexampleBeta0 x).re ≤ 1 := by
    have hs := longCodeChar_re_sq_eq_one_two qLinkedCounterexampleBeta0 x
    nlinarith
  have h1 :
      (longCodeChar (q := 2) qLinkedCounterexampleBeta1 x).re ≤ 1 := by
    have hs := longCodeChar_re_sq_eq_one_two qLinkedCounterexampleBeta1 x
    nlinarith
  nlinarith

lemma qLinkedCounterexample_mean :
    longCodeMean qLinkedCounterexample = (1 / 2 : ℝ) := by
  have h0 : (longCodeMean qLinkedCounterexample : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
    have h0' := longCodeFourierCoeffReal_zero_eq_mean (q := 2) (R := 2) qLinkedCounterexample
    rw [qLinkedCounterexampleFourierCoeff] at h0'
    simpa [qLinkedCounterexampleSupport, qLinkedCounterexampleCoeff_zero] using h0'.symm
  exact Complex.ofReal_injective h0

lemma qLinkedCounterexample_influence_zero :
    longCodeLowDegreeInfluence (q := 2) (R := 2) 1 qLinkedCounterexample (0 : Fin 2) =
      (1 / 128 : ℝ) ^ (2 : ℕ) := by
  have hfilter :
      (Finset.univ.filter fun α : LongCodePoint 2 2 =>
        α (0 : Fin 2) ≠ 0 ∧ longCodeDegree (q := 2) α ≤ 1) =
      {qLinkedCounterexampleBeta0} := by
    native_decide
  unfold longCodeLowDegreeInfluence
  rw [hfilter, Finset.sum_singleton]
  simp [qLinkedCounterexampleFourierCoeff, qLinkedCounterexampleSupport,
    qLinkedCounterexampleCoeff_beta0, Complex.normSq,
    pow_two]

lemma qLinkedCounterexample_influence_one :
    longCodeLowDegreeInfluence (q := 2) (R := 2) 1 qLinkedCounterexample (1 : Fin 2) =
      (1 / 4 : ℝ) ^ (2 : ℕ) := by
  have hfilter :
      (Finset.univ.filter fun α : LongCodePoint 2 2 =>
        α (1 : Fin 2) ≠ 0 ∧ longCodeDegree (q := 2) α ≤ 1) =
      {qLinkedCounterexampleBeta1} := by
    native_decide
  unfold longCodeLowDegreeInfluence
  rw [hfilter, Finset.sum_singleton]
  rw [qLinkedCounterexampleFourierCoeff, ite_eq_left]
  · simp [qLinkedCounterexampleCoeff_beta1, Complex.normSq, pow_two]
  · simp [qLinkedCounterexampleSupport]

lemma qLinkedCounterexample_influence_le_quarter
    (i : Fin 2) :
    longCodeLowDegreeInfluence (q := 2) (R := 2) 1 qLinkedCounterexample i ≤
      (1 / 4 : ℝ) := by
  have h0 :
      longCodeLowDegreeInfluence (q := 2) (R := 2) 1 qLinkedCounterexample (0 : Fin 2) ≤
        (1 / 4 : ℝ) := by
    rw [qLinkedCounterexample_influence_zero]
    nlinarith
  have h1 :
      longCodeLowDegreeInfluence (q := 2) (R := 2) 1 qLinkedCounterexample (1 : Fin 2) ≤
        (1 / 4 : ℝ) := by
    rw [qLinkedCounterexample_influence_one]
    nlinarith
  fin_cases i
  · simpa using h0
  · simpa using h1

lemma qLinkedCounterexample_baseC
    (x : LongCodePoint 2 2)
    (yr : longCodePaperGaussianInactiveIndex 2 2 (0 : Fin 2) → ℝ) :
    longCodePaperCoordinateBaseC
        (q := 2) (R := 2) (1 / 2 : ℝ) 1 (0 : Fin 2) qLinkedCounterexample x
        (longCodePaperGaussianSplitAssemble
          (q := 2) (R := 2) (0 : Fin 2) (fun _ => 0) yr) =
      (1 / 2 : ℂ) + (1 / 8 : ℂ) * longCodeChar (q := 2) qLinkedCounterexampleBeta1 x := by
  have hfilter :
      (Finset.univ.filter
        (fun β : LongCodePoint 2 2 =>
          β (0 : Fin 2) = 0 ∧ longCodeDegree (q := 2) β ≤ 1)) =
      {0, qLinkedCounterexampleBeta1} := by
    native_decide
  have hdeg1 : longCodeDegree (q := 2) qLinkedCounterexampleBeta1 = 1 := by
    native_decide
  have hprod_lt_zero :
      Finset.prod
          (Finset.univ.filter (fun j : Fin 2 => j.1 < (0 : Fin 2).1))
          (fun j =>
            longCodePaperGaussianFactor
              (q := 2) (R := 2) qLinkedCounterexampleBeta1 j
              (longCodePaperGaussianSplitAssemble
                (q := 2) (R := 2) (0 : Fin 2) (fun _ => 0) yr)) =
        (1 : ℂ) := by
    simp
  have hprod_gt_zero :
      Finset.prod
          (Finset.univ.filter (fun j : Fin 2 => (0 : Fin 2).1 < j.1))
          (fun j =>
            longCodePaperDiscreteFactor
              (q := 2) (R := 2) qLinkedCounterexampleBeta1 j x) =
        longCodeChar (q := 2) qLinkedCounterexampleBeta1 x := by
    have hfilter_gt :
        (Finset.univ.filter (fun j : Fin 2 => (0 : Fin 2).1 < j.1)) = {(1 : Fin 2)} := by
      native_decide
    rw [hfilter_gt, Finset.prod_singleton]
    simp [longCodePaperDiscreteFactor, longCodeChar, qLinkedCounterexampleBeta1]
  have hdeg_zero : longCodeDegree (q := 2) (0 : LongCodePoint 2 2) = 0 := by
    native_decide
  have hprod_zero :
      Finset.prod
          (Finset.univ.filter (fun j : Fin 2 => (0 : Fin 2).1 < j.1))
          (fun j => longCodePaperDiscreteFactor (q := 2) (R := 2) 0 j x) =
        (1 : ℂ) := by
    have hfilter_gt :
        (Finset.univ.filter (fun j : Fin 2 => (0 : Fin 2).1 < j.1)) = {(1 : Fin 2)} := by
      native_decide
    rw [hfilter_gt, Finset.prod_singleton]
    simp [longCodePaperDiscreteFactor]
  unfold longCodePaperCoordinateBaseC
  rw [hfilter, Finset.sum_pair (show (0 : LongCodePoint 2 2) ≠ qLinkedCounterexampleBeta1 by
    intro hEq
    exact qLinkedCounterexampleBeta1_ne_zero hEq.symm)]
  rw [hdeg_zero, hdeg1, hprod_zero, hprod_gt_zero]
  have hmem0 : (0 : LongCodePoint 2 2) ∈ qLinkedCounterexampleSupport := by
    simp [qLinkedCounterexampleSupport]
  have hmem1 : qLinkedCounterexampleBeta1 ∈ qLinkedCounterexampleSupport := by
    simp [qLinkedCounterexampleSupport]
  have hchar1_ne_zero :
      longCodeChar (q := 2) qLinkedCounterexampleBeta1 x ≠ 0 :=
    longCodeChar_ne_zero_two qLinkedCounterexampleBeta1 x
  rw [qLinkedCounterexampleFourierCoeff, ite_eq_left hmem0]
  rw [qLinkedCounterexampleFourierCoeff, ite_eq_left hmem1]
  simp [qLinkedCounterexampleCoeff_zero, qLinkedCounterexampleCoeff_beta1, hchar1_ne_zero]
  ring_nf

lemma qLinkedCounterexample_base
    (x : LongCodePoint 2 2)
    (yr : longCodePaperGaussianInactiveIndex 2 2 (0 : Fin 2) → ℝ) :
    longCodePaperCoordinateBase
        (q := 2) (R := 2) (1 / 2 : ℝ) 1 (0 : Fin 2) qLinkedCounterexample x
        (longCodePaperGaussianSplitAssemble
          (q := 2) (R := 2) (0 : Fin 2) (fun _ => 0) yr) =
      (1 / 2 : ℝ) +
        (1 / 8 : ℝ) * (longCodeChar (q := 2) qLinkedCounterexampleBeta1 x).re := by
  have hre := congrArg Complex.re (qLinkedCounterexample_baseC x yr)
  simpa [longCodePaperCoordinateBase, Complex.add_re, mul_comm, mul_left_comm, mul_assoc] using hre

lemma qLinkedCounterexample_discreteBlockC
    (x : LongCodePoint 2 2)
    (yr : longCodePaperGaussianInactiveIndex 2 2 (0 : Fin 2) → ℝ)
    (a : LongCodeValue 2) :
    longCodePaperCoordinateDiscreteBlockC
        (q := 2) (R := 2) (1 / 2 : ℝ) 1 (0 : Fin 2) qLinkedCounterexample
        (Function.update x (0 : Fin 2) a)
        (longCodePaperGaussianSplitAssemble
          (q := 2) (R := 2) (0 : Fin 2) (fun _ => 0) yr) =
      (1 / 256 : ℂ) *
        longCodeChar (q := 2) qLinkedCounterexampleBeta0
          (Function.update x (0 : Fin 2) a) := by
  have hfilter :
      (Finset.univ.filter
        (fun β : LongCodePoint 2 2 =>
          β (0 : Fin 2) ≠ 0 ∧ longCodeDegree (q := 2) β ≤ 1)) =
      {qLinkedCounterexampleBeta0} := by
    native_decide
  have hdeg0 : longCodeDegree (q := 2) qLinkedCounterexampleBeta0 = 1 := by
    native_decide
  have hprod_gt_zero :
      Finset.prod
          (Finset.univ.filter (fun j : Fin 2 => (0 : Fin 2).1 < j.1))
          (fun j =>
            longCodePaperDiscreteFactor
              (q := 2) (R := 2) qLinkedCounterexampleBeta0 j
              (Function.update x (0 : Fin 2) a)) =
        (1 : ℂ) := by
    have hfilter_gt :
        (Finset.univ.filter (fun j : Fin 2 => (0 : Fin 2).1 < j.1)) = {(1 : Fin 2)} := by
      native_decide
    rw [hfilter_gt, Finset.prod_singleton]
    simp [longCodePaperDiscreteFactor, qLinkedCounterexampleBeta0]
  have hprod_lt_zero :
      Finset.prod
          (Finset.univ.filter (fun j : Fin 2 => j.1 < (0 : Fin 2).1))
          (fun j =>
            longCodePaperGaussianFactor
              (q := 2) (R := 2) qLinkedCounterexampleBeta0 j
              (longCodePaperGaussianSplitAssemble
                (q := 2) (R := 2) (0 : Fin 2) (fun _ => 0) yr)) =
        (1 : ℂ) := by
    simp
  unfold longCodePaperCoordinateDiscreteBlockC
  rw [hfilter, Finset.sum_singleton, hdeg0, hprod_lt_zero, hprod_gt_zero]
  have hmem0 : qLinkedCounterexampleBeta0 ∈ qLinkedCounterexampleSupport := by
    simp [qLinkedCounterexampleSupport]
  have hchar0_ne_zero : ZMod.stdAddChar (N := 2) a ≠ 0 := by
    have hchar :=
      longCodeChar_ne_zero_two
        qLinkedCounterexampleBeta0
        (Function.update x (0 : Fin 2) a)
    simpa [longCodeChar, qLinkedCounterexampleBeta0] using hchar
  rw [qLinkedCounterexampleFourierCoeff, ite_eq_left hmem0]
  rw [qLinkedCounterexampleCoeff_beta0]
  simp [longCodePaperDiscreteFactor, longCodeChar,
    qLinkedCounterexampleBeta0, hchar0_ne_zero]
  ring_nf

lemma qLinkedCounterexample_activeLabelNormSqMass
    (x : LongCodePoint 2 2)
    (yr : longCodePaperGaussianInactiveIndex 2 2 (0 : Fin 2) → ℝ) :
    longCodePaperCoordinateActiveLabelNormSqMass
        (q := 2) (R := 2) (1 / 2 : ℝ) 1 (0 : Fin 2) qLinkedCounterexample x
        (longCodePaperGaussianSplitAssemble
          (q := 2) (R := 2) (0 : Fin 2) (fun _ => 0) yr) =
      (1 / 256 : ℝ) ^ (2 : ℕ) := by
  calc
    longCodePaperCoordinateActiveLabelNormSqMass
        (q := 2) (R := 2) (1 / 2 : ℝ) 1 (0 : Fin 2) qLinkedCounterexample x
        (longCodePaperGaussianSplitAssemble
          (q := 2) (R := 2) (0 : Fin 2) (fun _ => 0) yr) =
      Probability.avg (fun a : LongCodeValue 2 =>
        Complex.normSq
          (longCodePaperCoordinateDiscreteBlockC
            (q := 2) (R := 2) (1 / 2 : ℝ) 1 (0 : Fin 2) qLinkedCounterexample
            (Function.update x (0 : Fin 2) a)
            (longCodePaperGaussianSplitAssemble
              (q := 2) (R := 2) (0 : Fin 2) (fun _ => 0) yr))) := by
          symm
          exact avg_normSq_longCodePaperCoordinateDiscreteBlockC_update_eq_activeLabelNormSqMass
            (q := 2) (R := 2) (1 / 2 : ℝ) 1 (0 : Fin 2) qLinkedCounterexample x
            (longCodePaperGaussianSplitAssemble
              (q := 2) (R := 2) (0 : Fin 2) (fun _ => 0) yr)
    _ =
      Probability.avg (fun _ : LongCodeValue 2 => (1 / 256 : ℝ) ^ (2 : ℕ)) := by
          refine Probability.avg_eq_of_const ?_
          intro a
          rw [qLinkedCounterexample_discreteBlockC]
          rw [Complex.normSq_mul, longCodeChar_normSq_eq_one_two]
          simp [Complex.normSq, pow_two]
    _ = (1 / 256 : ℝ) ^ (2 : ℕ) := by
          simpa using
            (avg_const (α := LongCodeValue 2) (c := ((1 / 256 : ℝ) ^ (2 : ℕ))))

lemma qLinkedCounterexample_inactiveBaseDeviationMassIntegrand
    (x : LongCodePoint 2 2)
    (yr : longCodePaperGaussianInactiveIndex 2 2 (0 : Fin 2) → ℝ) :
    longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
        (q := 2) (R := 2) (1 / 2 : ℝ) 1 (0 : Fin 2) qLinkedCounterexample x yr =
      (1 / 4194304 : ℝ) := by
  unfold longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
  dsimp
  rw [qLinkedCounterexample_base, qLinkedCounterexample_activeLabelNormSqMass]
  have hs :
      ((longCodeChar (q := 2) qLinkedCounterexampleBeta1 x).re) ^ (2 : ℕ) = 1 := by
    exact longCodeChar_re_sq_eq_one_two qLinkedCounterexampleBeta1 x
  nlinarith

lemma qLinkedCounterexample_avg_integral_baseDeviation :
    Probability.avg (fun x : LongCodePoint 2 2 =>
      ∫ yr : longCodePaperGaussianInactiveIndex 2 2 (0 : Fin 2) → ℝ,
        longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
          (q := 2) (R := 2) (1 / 2 : ℝ) 1 (0 : Fin 2) qLinkedCounterexample x yr
        ∂(Measure.pi
          (fun _ : longCodePaperGaussianInactiveIndex 2 2 (0 : Fin 2) =>
            gaussianReal 0 1))) =
      (1 / 4194304 : ℝ) := by
  let μr :=
    Measure.pi
      (fun _ : longCodePaperGaussianInactiveIndex 2 2 (0 : Fin 2) =>
        gaussianReal 0 1)
  have hinner :
      ∀ x : LongCodePoint 2 2,
        ∫ yr : longCodePaperGaussianInactiveIndex 2 2 (0 : Fin 2) → ℝ,
          longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
            (q := 2) (R := 2) (1 / 2 : ℝ) 1 (0 : Fin 2) qLinkedCounterexample x yr
          ∂μr =
        (1 / 4194304 : ℝ) := by
    intro x
    have hconst :
        (fun yr : longCodePaperGaussianInactiveIndex 2 2 (0 : Fin 2) → ℝ =>
          longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
            (q := 2) (R := 2) (1 / 2 : ℝ) 1 (0 : Fin 2) qLinkedCounterexample x yr) =
      fun _ : longCodePaperGaussianInactiveIndex 2 2 (0 : Fin 2) → ℝ =>
        (1 / 4194304 : ℝ) := by
      funext yr
      exact qLinkedCounterexample_inactiveBaseDeviationMassIntegrand x yr
    rw [hconst]
    simp [μr]
  calc
    Probability.avg (fun x : LongCodePoint 2 2 =>
      ∫ yr : longCodePaperGaussianInactiveIndex 2 2 (0 : Fin 2) → ℝ,
        longCodePaperCoordinateInactiveBaseDeviationMassIntegrand
          (q := 2) (R := 2) (1 / 2 : ℝ) 1 (0 : Fin 2) qLinkedCounterexample x yr
        ∂μr) =
      Probability.avg (fun _ : LongCodePoint 2 2 => (1 / 4194304 : ℝ)) := by
          refine Probability.avg_eq_of_const ?_
          intro x
          exact hinner x
    _ = (1 / 4194304 : ℝ) := by
          simpa using
            (avg_const (α := LongCodePoint 2 2) (c := (1 / 4194304 : ℝ)))

lemma one_quarter_div_sqrt_three_lt_one_half :
    ((1 / 4 : ℝ) / Real.sqrt 3) < (1 / 2 : ℝ) := by
  have hsqrt3pos : 0 < Real.sqrt 3 := by
    positivity
  exact (div_lt_iff₀ hsqrt3pos).2 (by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by positivity), Real.sqrt_nonneg 3])

lemma qLinkedCounterexample_rhs_lt :
    (1 / (2 : ℝ) - (1 / 4 : ℝ) / Real.sqrt 3) ^ (2 : ℕ) *
        (((1 : ℝ) / 6) *
          (8 * Real.sqrt 2) ^
            (1 : ℕ) *
          (longCodeLowDegreeInfluence
              (q := 2) (R := 2) 1 qLinkedCounterexample (0 : Fin 2) ^
            (3 / 2 : ℝ))) <
      (1 / 4194304 : ℝ) := by
  rw [qLinkedCounterexample_influence_zero]
  have hrpow :
      (((1 / 128 : ℝ) ^ (2 : ℕ)) ^ (3 / 2 : ℝ)) = (1 / 2097152 : ℝ) := by
    norm_num [Real.rpow_natCast]
  rw [hrpow]
  have hsqrt_two_lt : Real.sqrt 2 < 3 / 2 := by
    have hsq :
        (Real.sqrt 2) ^ (2 : ℕ) < (3 / 2 : ℝ) ^ (2 : ℕ) := by
      rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hgap_lt :
      (1 / 2 - (1 / 4 : ℝ) / Real.sqrt 3) ^ (2 : ℕ) <
        (1 / 2 : ℝ) ^ (2 : ℕ) := by
    have hsqrt3pos : 0 < Real.sqrt 3 := by
      positivity
    have hdiv_lt : (1 / 4 : ℝ) / Real.sqrt 3 < 1 / 4 := by
      have hsqrt_three_gt_one : 1 < Real.sqrt 3 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by positivity), Real.sqrt_nonneg 3]
      exact (div_lt_iff₀ hsqrt3pos).2 (by nlinarith)
    have hsub_nonneg : 0 ≤ 1 / 2 - (1 / 4 : ℝ) / Real.sqrt 3 := by
      nlinarith
    have hsub_lt : 1 / 2 - (1 / 4 : ℝ) / Real.sqrt 3 < 1 / 2 := by
      have hpos : 0 < (1 / 4 : ℝ) / Real.sqrt 3 := by
        positivity
      nlinarith
    nlinarith
  have hconst_lt : (((1 : ℝ) / 6) * (8 * Real.sqrt 2)) < 2 := by
    nlinarith
  nlinarith

theorem not_MooUniformQaryPaperCoordinateExplicitZetaWeightedBaseDeviationInactiveBoundConcreteQLinkedLam_two :
    ¬ MooUniformQaryPaperCoordinateExplicitZetaWeightedBaseDeviationInactiveBoundConcreteQLinkedLam 2 := by
  intro hbound
  rcases hbound with ⟨_, _, hbound⟩
  have hmain :=
    hbound
      (1 / 2 : ℝ) 1 (1 / 4 : ℝ)
      (by positivity)
      (by norm_num)
      (by positivity)
      (by norm_num)
      (R := 2)
      qLinkedCounterexample
      qLinkedCounterexample_nonneg
      qLinkedCounterexample_le_one
      qLinkedCounterexample_mean
      qLinkedCounterexample_influence_le_quarter
      (1 / 4 : ℝ)
      (by positivity)
      (by norm_num)
      one_quarter_div_sqrt_three_lt_one_half
      (0 : Fin 2)
  rw [qLinkedCounterexample_avg_integral_baseDeviation] at hmain
  exact not_le_of_gt qLinkedCounterexample_rhs_lt hmain

end

end UniqueGames.ConstantRegime
