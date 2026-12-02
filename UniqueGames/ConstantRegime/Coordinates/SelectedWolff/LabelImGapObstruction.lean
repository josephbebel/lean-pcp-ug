import UniqueGames.ConstantRegime.Coordinates.SelectedWolff.LabelImGap
import UniqueGames.ConstantRegime.Coordinates.Direct.AveragedCoeffCubicWolff
import UniqueGames.ConstantRegime.RealChain.SymmetricReconstruction
import UniqueGames.LongCodeMOO.RealChain.Ensemble.PairingAlgebra

/-!
# UniqueGames.ConstantRegime.Coordinates.SelectedWolff.LabelImGapObstruction

The current label-imaginary bridge below the selected-`lam`, fixed-`γ` quadratic route is false.

The counterexample is a two-coordinate `q = 3` sparse Fourier witness with:

* constant coefficient `1 / 3`,
* a purely imaginary active pair on coordinate `0`,
* a small real inactive pair on coordinate `1`.

At the inactive slice `i = 0`, `x = 0`, `yr = 0`, the centered increment only sees the real
active label coefficients, so the right-hand side vanishes.  The active label-imaginary mass is
strictly positive, and the inactive base deviates from `1 / 3`, so the left-hand side is
strictly positive.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators ComplexConjugate

noncomputable section

def labelImGapObstructionBetaAct : LongCodePoint 3 2 :=
  Function.update 0 (0 : Fin 2) 1

def labelImGapObstructionBetaIn : LongCodePoint 3 2 :=
  Function.update 0 (1 : Fin 2) 1

def labelImGapObstructionSupport : Finset (LongCodePoint 3 2) :=
  insert 0 <|
    insert labelImGapObstructionBetaAct <|
      insert (-labelImGapObstructionBetaAct) <|
        insert labelImGapObstructionBetaIn { -labelImGapObstructionBetaIn }

def labelImGapObstructionActCoeff : ℂ :=
  ((1 / 24 : ℝ) : ℂ) * Complex.I

def labelImGapObstructionInCoeff : ℂ :=
  (1 / 24 : ℂ)

def labelImGapObstructionCoeff : LongCodePoint 3 2 → ℂ := fun β =>
  if β = 0 then
    (1 / 3 : ℂ)
  else if β = labelImGapObstructionBetaAct then
    labelImGapObstructionActCoeff
  else if β = -labelImGapObstructionBetaAct then
    -labelImGapObstructionActCoeff
  else if β = labelImGapObstructionBetaIn then
    labelImGapObstructionInCoeff
  else if β = -labelImGapObstructionBetaIn then
    labelImGapObstructionInCoeff
  else
    0

lemma labelImGapObstructionBetaAct_ne_zero :
    labelImGapObstructionBetaAct ≠ (0 : LongCodePoint 3 2) := by
  native_decide

lemma labelImGapObstructionBetaIn_ne_zero :
    labelImGapObstructionBetaIn ≠ (0 : LongCodePoint 3 2) := by
  native_decide

lemma labelImGapObstructionBetaAct_ne_neg :
    labelImGapObstructionBetaAct ≠ -labelImGapObstructionBetaAct := by
  native_decide

lemma labelImGapObstructionBetaIn_ne_neg :
    labelImGapObstructionBetaIn ≠ -labelImGapObstructionBetaIn := by
  native_decide

lemma labelImGapObstructionBetaAct_ne_betaIn :
    labelImGapObstructionBetaAct ≠ labelImGapObstructionBetaIn := by
  native_decide

lemma labelImGapObstructionBetaAct_ne_negBetaIn :
    labelImGapObstructionBetaAct ≠ -labelImGapObstructionBetaIn := by
  native_decide

lemma labelImGapObstructionNegBetaAct_ne_betaIn :
    -labelImGapObstructionBetaAct ≠ labelImGapObstructionBetaIn := by
  native_decide

lemma labelImGapObstructionNegBetaAct_ne_negBetaIn :
    -labelImGapObstructionBetaAct ≠ -labelImGapObstructionBetaIn := by
  native_decide

lemma labelImGapObstructionBetaIn_ne_betaAct :
    labelImGapObstructionBetaIn ≠ labelImGapObstructionBetaAct := by
  intro h
  exact labelImGapObstructionBetaAct_ne_betaIn h.symm

lemma labelImGapObstructionBetaIn_ne_negBetaAct :
    labelImGapObstructionBetaIn ≠ -labelImGapObstructionBetaAct := by
  intro h
  exact labelImGapObstructionNegBetaAct_ne_betaIn h.symm

lemma labelImGapObstructionNegBetaIn_ne_betaAct :
    -labelImGapObstructionBetaIn ≠ labelImGapObstructionBetaAct := by
  intro h
  exact labelImGapObstructionBetaAct_ne_negBetaIn h.symm

lemma labelImGapObstructionNegBetaIn_ne_negBetaAct :
    -labelImGapObstructionBetaIn ≠ -labelImGapObstructionBetaAct := by
  intro h
  exact labelImGapObstructionNegBetaAct_ne_negBetaIn h.symm

@[simp]
lemma labelImGapObstruction_negZero :
    -(0 : LongCodePoint 3 2) = 0 := by
  ext i
  exact neg_zero

@[simp]
lemma labelImGapObstruction_negNeg (β : LongCodePoint 3 2) :
    -(-β) = β := by
  ext i
  exact neg_neg (β i)

lemma labelImGapObstruction_eq_neg_of_neg_eq
    {β γ : LongCodePoint 3 2} (h : -β = γ) :
    β = -γ := by
  calc
    β = -(-β) := (neg_neg β).symm
    _ = -γ := congrArg Neg.neg h

lemma labelImGapObstructionNegBetaAct_ne_zero :
    -labelImGapObstructionBetaAct ≠ (0 : LongCodePoint 3 2) := by
  intro h
  apply labelImGapObstructionBetaAct_ne_zero
  calc
    labelImGapObstructionBetaAct = -0 :=
      labelImGapObstruction_eq_neg_of_neg_eq h
    _ = 0 := neg_zero

lemma labelImGapObstructionNegBetaIn_ne_zero :
    -labelImGapObstructionBetaIn ≠ (0 : LongCodePoint 3 2) := by
  intro h
  apply labelImGapObstructionBetaIn_ne_zero
  calc
    labelImGapObstructionBetaIn = -0 :=
      labelImGapObstruction_eq_neg_of_neg_eq h
    _ = 0 := neg_zero

lemma labelImGapObstructionSupport_negClosed :
    LongCodePointNegClosed labelImGapObstructionSupport := by
  intro β
  simp only [labelImGapObstructionSupport, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h0 | hAct | hNegAct | hIn | hNegIn)
    · left
      calc
        -β = -0 := congrArg Neg.neg h0
        _ = 0 := neg_zero
    · right
      right
      left
      exact congrArg Neg.neg hAct
    · right
      left
      calc
        -β = -(-labelImGapObstructionBetaAct) := congrArg Neg.neg hNegAct
        _ = labelImGapObstructionBetaAct := neg_neg _
    · right
      right
      right
      right
      exact congrArg Neg.neg hIn
    · right
      right
      right
      left
      calc
        -β = -(-labelImGapObstructionBetaIn) := congrArg Neg.neg hNegIn
        _ = labelImGapObstructionBetaIn := neg_neg _
  · rintro (h0 | hAct | hNegAct | hIn | hNegIn)
    · left
      calc
        β = -(-β) := (neg_neg β).symm
        _ = -0 := congrArg Neg.neg h0
        _ = 0 := neg_zero
    · right
      right
      left
      exact labelImGapObstruction_eq_neg_of_neg_eq hAct
    · right
      left
      calc
        β = -(-labelImGapObstructionBetaAct) :=
          labelImGapObstruction_eq_neg_of_neg_eq hNegAct
        _ = labelImGapObstructionBetaAct := neg_neg _
    · right
      right
      right
      right
      exact labelImGapObstruction_eq_neg_of_neg_eq hIn
    · right
      right
      right
      left
      calc
        β = -(-labelImGapObstructionBetaIn) :=
          labelImGapObstruction_eq_neg_of_neg_eq hNegIn
        _ = labelImGapObstructionBetaIn := neg_neg _

lemma labelImGapObstructionActCoeff_conj :
    Complex.conj labelImGapObstructionActCoeff = -labelImGapObstructionActCoeff := by
  apply Complex.ext <;> norm_num [labelImGapObstructionActCoeff]

lemma labelImGapObstructionInCoeff_conj :
    Complex.conj labelImGapObstructionInCoeff = labelImGapObstructionInCoeff := by
  apply Complex.ext <;> norm_num [labelImGapObstructionInCoeff]

lemma labelImGapObstructionCoeff_zero :
    labelImGapObstructionCoeff 0 = (1 / 3 : ℂ) := by
  unfold labelImGapObstructionCoeff
  simp

lemma labelImGapObstructionCoeff_betaAct :
    labelImGapObstructionCoeff labelImGapObstructionBetaAct =
      labelImGapObstructionActCoeff := by
  unfold labelImGapObstructionCoeff
  simp [labelImGapObstructionBetaAct_ne_zero]

lemma labelImGapObstructionCoeff_negBetaAct :
    labelImGapObstructionCoeff (-labelImGapObstructionBetaAct) =
      -labelImGapObstructionActCoeff := by
  have hneq : -labelImGapObstructionBetaAct ≠ labelImGapObstructionBetaAct := by
    intro h
    exact labelImGapObstructionBetaAct_ne_neg h.symm
  unfold labelImGapObstructionCoeff
  simp [labelImGapObstructionBetaAct_ne_zero, hneq]

lemma labelImGapObstructionCoeff_betaIn :
    labelImGapObstructionCoeff labelImGapObstructionBetaIn =
      labelImGapObstructionInCoeff := by
  unfold labelImGapObstructionCoeff
  simp [labelImGapObstructionBetaIn_ne_zero, labelImGapObstructionBetaIn_ne_betaAct,
    labelImGapObstructionBetaIn_ne_negBetaAct]

lemma labelImGapObstructionCoeff_negBetaIn :
    labelImGapObstructionCoeff (-labelImGapObstructionBetaIn) =
      labelImGapObstructionInCoeff := by
  have hneq : -labelImGapObstructionBetaIn ≠ labelImGapObstructionBetaIn := by
    intro h
    exact labelImGapObstructionBetaIn_ne_neg h.symm
  unfold labelImGapObstructionCoeff
  simp [labelImGapObstructionBetaIn_ne_zero,
    labelImGapObstructionNegBetaIn_ne_betaAct,
    labelImGapObstructionBetaIn_ne_betaAct,
    hneq]

lemma labelImGapObstructionCoeff_conjSymmetric :
    LongCodePointConjSymmetric labelImGapObstructionCoeff := by
  intro β
  by_cases h0 : β = 0
  · subst h0
    calc
      labelImGapObstructionCoeff (-0) =
          labelImGapObstructionCoeff 0 :=
        congrArg labelImGapObstructionCoeff labelImGapObstruction_negZero
      _ = (1 / 3 : ℂ) := labelImGapObstructionCoeff_zero
      _ = Complex.conj (1 / 3 : ℂ) := by
        rw [map_div₀, map_one, Complex.conj_ofNat]
      _ = Complex.conj (labelImGapObstructionCoeff 0) :=
        congrArg Complex.conj labelImGapObstructionCoeff_zero.symm
  by_cases hAct : β = labelImGapObstructionBetaAct
  · have hNeg : -β = -labelImGapObstructionBetaAct := congrArg Neg.neg hAct
    calc
      labelImGapObstructionCoeff (-β) =
          labelImGapObstructionCoeff (-labelImGapObstructionBetaAct) :=
        congrArg labelImGapObstructionCoeff hNeg
      _ = -labelImGapObstructionActCoeff := labelImGapObstructionCoeff_negBetaAct
      _ = Complex.conj labelImGapObstructionActCoeff :=
        labelImGapObstructionActCoeff_conj.symm
      _ = Complex.conj (labelImGapObstructionCoeff β) := by
        rw [hAct, labelImGapObstructionCoeff_betaAct]
  by_cases hNegAct : β = -labelImGapObstructionBetaAct
  · have hNeg : -β = labelImGapObstructionBetaAct := by
      calc
        -β = -(-labelImGapObstructionBetaAct) := congrArg Neg.neg hNegAct
        _ = labelImGapObstructionBetaAct := neg_neg _
    calc
      labelImGapObstructionCoeff (-β) =
          labelImGapObstructionCoeff labelImGapObstructionBetaAct :=
        congrArg labelImGapObstructionCoeff hNeg
      _ = labelImGapObstructionActCoeff := labelImGapObstructionCoeff_betaAct
      _ = Complex.conj (-labelImGapObstructionActCoeff) := by
        simp [labelImGapObstructionActCoeff_conj]
      _ = Complex.conj (labelImGapObstructionCoeff β) := by
        rw [hNegAct, labelImGapObstructionCoeff_negBetaAct]
  by_cases hIn : β = labelImGapObstructionBetaIn
  · have hNeg : -β = -labelImGapObstructionBetaIn := congrArg Neg.neg hIn
    calc
      labelImGapObstructionCoeff (-β) =
          labelImGapObstructionCoeff (-labelImGapObstructionBetaIn) :=
        congrArg labelImGapObstructionCoeff hNeg
      _ = labelImGapObstructionInCoeff := labelImGapObstructionCoeff_negBetaIn
      _ = Complex.conj labelImGapObstructionInCoeff :=
        labelImGapObstructionInCoeff_conj.symm
      _ = Complex.conj (labelImGapObstructionCoeff β) := by
        rw [hIn, labelImGapObstructionCoeff_betaIn]
  by_cases hNegIn : β = -labelImGapObstructionBetaIn
  · have hNeg : -β = labelImGapObstructionBetaIn := by
      calc
        -β = -(-labelImGapObstructionBetaIn) := congrArg Neg.neg hNegIn
        _ = labelImGapObstructionBetaIn := neg_neg _
    calc
      labelImGapObstructionCoeff (-β) =
          labelImGapObstructionCoeff labelImGapObstructionBetaIn :=
        congrArg labelImGapObstructionCoeff hNeg
      _ = labelImGapObstructionInCoeff := labelImGapObstructionCoeff_betaIn
      _ = Complex.conj labelImGapObstructionInCoeff :=
        labelImGapObstructionInCoeff_conj.symm
      _ = Complex.conj (labelImGapObstructionCoeff β) := by
        rw [hNegIn, labelImGapObstructionCoeff_negBetaIn]
  have hneg0 : -β ≠ (0 : LongCodePoint 3 2) := by
    intro h
    apply h0
    calc
      β = -0 := labelImGapObstruction_eq_neg_of_neg_eq h
      _ = 0 := neg_zero
  have hnegAct : -β ≠ labelImGapObstructionBetaAct := by
    intro h
    apply hNegAct
    exact labelImGapObstruction_eq_neg_of_neg_eq h
  have hnegNegAct : -β ≠ -labelImGapObstructionBetaAct := by
    intro h
    apply hAct
    calc
      β = -(-labelImGapObstructionBetaAct) :=
        labelImGapObstruction_eq_neg_of_neg_eq h
      _ = labelImGapObstructionBetaAct := neg_neg _
  have hnegIn : -β ≠ labelImGapObstructionBetaIn := by
    intro h
    apply hNegIn
    exact labelImGapObstruction_eq_neg_of_neg_eq h
  have hnegNegIn : -β ≠ -labelImGapObstructionBetaIn := by
    intro h
    apply hIn
    calc
      β = -(-labelImGapObstructionBetaIn) :=
        labelImGapObstruction_eq_neg_of_neg_eq h
      _ = labelImGapObstructionBetaIn := neg_neg _
  have hcoeff : labelImGapObstructionCoeff β = 0 := by
    unfold labelImGapObstructionCoeff
    simp [h0, hAct, hNegAct, hIn, hNegIn]
  have hnegCoeff : labelImGapObstructionCoeff (-β) = 0 := by
    unfold labelImGapObstructionCoeff
    simp [hneg0, hnegAct, hnegNegAct, hnegIn, hnegNegIn]
  calc
    labelImGapObstructionCoeff (-β) = 0 := hnegCoeff
    _ = Complex.conj 0 := by simp
    _ = Complex.conj (labelImGapObstructionCoeff β) := by rw [hcoeff]

def labelImGapObstruction : LongCodeRealFunc 3 2 :=
  longCodeSparseBasisSumR
    labelImGapObstructionSupport
    labelImGapObstructionCoeff

lemma labelImGapObstructionFourierCoeff
    (β : LongCodePoint 3 2) :
    longCodeFourierCoeffReal (q := 3) (R := 2) labelImGapObstruction β =
      if β ∈ labelImGapObstructionSupport then labelImGapObstructionCoeff β else 0 := by
  simpa [labelImGapObstruction] using
    longCodeFourierCoeffReal_sparseBasisSumR
      (q := 3) (R := 2)
      labelImGapObstructionSupport
      labelImGapObstructionSupport_negClosed
      labelImGapObstructionCoeff
      labelImGapObstructionCoeff_conjSymmetric
      β

lemma longCodeChar_normSq_eq_one
    {q R : ℕ} [NeZero q]
    (β x : LongCodePoint q R) :
    Complex.normSq (longCodeChar (q := q) β x) = 1 := by
  have hmul :=
    longCodeChar_mul_conj_eq_subChar (q := q) β β x
  have hchar0 : longCodeChar (q := q) (β - β) x = 1 := by
    simp [longCodeChar]
  rw [hchar0] at hmul
  have hre := congrArg Complex.re hmul
  simpa [Complex.normSq, pow_two, mul_comm, mul_left_comm, mul_assoc] using hre

lemma longCodeChar_abs_eq_one
    {q R : ℕ} [NeZero q]
    (β x : LongCodePoint q R) :
    Complex.abs (longCodeChar (q := q) β x) = 1 := by
  have hsq : Complex.abs (longCodeChar (q := q) β x) ^ (2 : ℕ) = 1 := by
    rw [Complex.sq_abs]
    simpa [Complex.normSq, pow_two] using longCodeChar_normSq_eq_one (q := q) β x
  have hnonneg : 0 ≤ Complex.abs (longCodeChar (q := q) β x) := Complex.abs.nonneg _
  nlinarith

lemma abs_re_le_complexAbs (z : ℂ) :
    |z.re| ≤ Complex.abs z := by
  have hsq :
      |z.re| ^ (2 : ℕ) ≤ Complex.abs z ^ (2 : ℕ) := by
    rw [sq_abs, Complex.sq_abs]
    have hz : z.re ^ (2 : ℕ) ≤ z.re ^ (2 : ℕ) + z.im ^ (2 : ℕ) := by
      nlinarith [sq_nonneg z.im]
    exact hz
  nlinarith [abs_nonneg z.re, Complex.abs.nonneg z, hsq]

def labelImGapObstructionLabel1 : LongCodePaperGaussianLabel 3 :=
  ⟨(1 : LongCodeValue 3), by native_decide⟩

def labelImGapObstructionLabelNeg : LongCodePaperGaussianLabel 3 :=
  ⟨(-(1 : LongCodeValue 3)), by native_decide⟩

lemma labelImGapObstructionLabel1_ne_labelNeg :
    labelImGapObstructionLabel1 ≠ labelImGapObstructionLabelNeg := by
  native_decide

lemma labelImGapObstructionLabel_cases
    (a : LongCodePaperGaussianLabel 3) :
    a = labelImGapObstructionLabel1 ∨ a = labelImGapObstructionLabelNeg := by
  have ha : a ∈ (Finset.univ : Finset (LongCodePaperGaussianLabel 3)) := by
    simp
  have huniv :
      (Finset.univ : Finset (LongCodePaperGaussianLabel 3)) =
        {labelImGapObstructionLabel1, labelImGapObstructionLabelNeg} := by
    native_decide
  rw [huniv] at ha
  simpa [labelImGapObstructionLabel1_ne_labelNeg] using ha

lemma labelImGapObstructionActCoeff_abs :
    Complex.abs labelImGapObstructionActCoeff = 1 / 24 := by
  have hsq : Complex.abs labelImGapObstructionActCoeff ^ (2 : ℕ) = (1 / 24 : ℝ) ^ (2 : ℕ) := by
    rw [Complex.sq_abs]
    simp [labelImGapObstructionActCoeff, Complex.normSq, pow_two]
  have hnonneg : 0 ≤ Complex.abs labelImGapObstructionActCoeff := Complex.abs.nonneg _
  nlinarith

lemma labelImGapObstructionInCoeff_abs :
    Complex.abs labelImGapObstructionInCoeff = 1 / 24 := by
  have hsq : Complex.abs labelImGapObstructionInCoeff ^ (2 : ℕ) = (1 / 24 : ℝ) ^ (2 : ℕ) := by
    rw [Complex.sq_abs]
    simp [labelImGapObstructionInCoeff, Complex.normSq, pow_two]
  have hnonneg : 0 ≤ Complex.abs labelImGapObstructionInCoeff := Complex.abs.nonneg _
  nlinarith

def labelImGapObstructionError (x : LongCodePoint 3 2) : ℂ :=
  labelImGapObstructionActCoeff * longCodeChar (q := 3) labelImGapObstructionBetaAct x +
    (-labelImGapObstructionActCoeff) * longCodeChar (q := 3) (-labelImGapObstructionBetaAct) x +
    labelImGapObstructionInCoeff * longCodeChar (q := 3) labelImGapObstructionBetaIn x +
    labelImGapObstructionInCoeff * longCodeChar (q := 3) (-labelImGapObstructionBetaIn) x

lemma labelImGapObstruction_formulaC
    (x : LongCodePoint 3 2) :
    ((labelImGapObstruction x : ℝ) : ℂ) =
      (1 / 3 : ℂ) + labelImGapObstructionError x := by
  have h0_not_mem :
      (0 : LongCodePoint 3 2) ∉
        insert labelImGapObstructionBetaAct
          (insert (-labelImGapObstructionBetaAct)
            (insert labelImGapObstructionBetaIn
              ({ -labelImGapObstructionBetaIn } : Finset (LongCodePoint 3 2)))) := by
    native_decide
  have hAct_not_mem :
      labelImGapObstructionBetaAct ∉
        insert (-labelImGapObstructionBetaAct)
          (insert labelImGapObstructionBetaIn
            ({ -labelImGapObstructionBetaIn } : Finset (LongCodePoint 3 2))) := by
    native_decide
  have hNegAct_not_mem :
      -labelImGapObstructionBetaAct ∉
        insert labelImGapObstructionBetaIn
          ({ -labelImGapObstructionBetaIn } : Finset (LongCodePoint 3 2)) := by
    native_decide
  have hIn_not_mem :
      labelImGapObstructionBetaIn ∉ ({ -labelImGapObstructionBetaIn } :
        Finset (LongCodePoint 3 2)) := by
    native_decide
  calc
    ((labelImGapObstruction x : ℝ) : ℂ) =
      longCodeSparseBasisSumC
        (q := 3) (R := 2)
        labelImGapObstructionSupport
        labelImGapObstructionCoeff
        x := by
          symm
          exact longCodeSparseBasisSumC_eq_ofReal
            (q := 3) (R := 2)
            labelImGapObstructionSupport
            labelImGapObstructionSupport_negClosed
            labelImGapObstructionCoeff
            labelImGapObstructionCoeff_conjSymmetric
            x
    _ =
      labelImGapObstructionCoeff 0 * longCodeChar (q := 3) 0 x +
        Finset.sum
          (insert labelImGapObstructionBetaAct
            (insert (-labelImGapObstructionBetaAct)
              (insert labelImGapObstructionBetaIn { -labelImGapObstructionBetaIn })))
          (fun β => labelImGapObstructionCoeff β * longCodeChar (q := 3) β x) := by
            unfold longCodeSparseBasisSumC labelImGapObstructionSupport
            rw [Finset.sum_insert h0_not_mem]
    _ =
      labelImGapObstructionCoeff 0 * longCodeChar (q := 3) 0 x +
        (labelImGapObstructionCoeff labelImGapObstructionBetaAct *
            longCodeChar (q := 3) labelImGapObstructionBetaAct x +
          Finset.sum
            (insert (-labelImGapObstructionBetaAct)
              (insert labelImGapObstructionBetaIn { -labelImGapObstructionBetaIn }))
            (fun β => labelImGapObstructionCoeff β * longCodeChar (q := 3) β x)) := by
          rw [Finset.sum_insert hAct_not_mem]
    _ =
      labelImGapObstructionCoeff 0 * longCodeChar (q := 3) 0 x +
          (labelImGapObstructionCoeff labelImGapObstructionBetaAct *
              longCodeChar (q := 3) labelImGapObstructionBetaAct x +
          (labelImGapObstructionCoeff (-labelImGapObstructionBetaAct) *
              longCodeChar (q := 3) (-labelImGapObstructionBetaAct) x +
            Finset.sum
              (insert labelImGapObstructionBetaIn { -labelImGapObstructionBetaIn })
              (fun β => labelImGapObstructionCoeff β * longCodeChar (q := 3) β x))) := by
          rw [Finset.sum_insert hNegAct_not_mem]
    _ =
      labelImGapObstructionCoeff 0 * longCodeChar (q := 3) 0 x +
        (labelImGapObstructionCoeff labelImGapObstructionBetaAct *
            longCodeChar (q := 3) labelImGapObstructionBetaAct x +
            (labelImGapObstructionCoeff (-labelImGapObstructionBetaAct) *
                longCodeChar (q := 3) (-labelImGapObstructionBetaAct) x +
            (labelImGapObstructionCoeff labelImGapObstructionBetaIn *
                longCodeChar (q := 3) labelImGapObstructionBetaIn x +
              Finset.sum
                ({ -labelImGapObstructionBetaIn } : Finset (LongCodePoint 3 2))
                (fun β => labelImGapObstructionCoeff β * longCodeChar (q := 3) β x)))) := by
          rw [Finset.sum_insert hIn_not_mem]
    _ =
      (1 / 3 : ℂ) + labelImGapObstructionError x := by
          rw [Finset.sum_singleton]
          simp [labelImGapObstructionError, labelImGapObstructionCoeff_zero,
            labelImGapObstructionCoeff_betaAct, labelImGapObstructionCoeff_negBetaAct,
            labelImGapObstructionCoeff_betaIn, labelImGapObstructionCoeff_negBetaIn,
            longCodeChar]
          ring

lemma labelImGapObstruction_formula
    (x : LongCodePoint 3 2) :
    labelImGapObstruction x =
      (1 / 3 : ℝ) + (labelImGapObstructionError x).re := by
  have hre := congrArg Complex.re (labelImGapObstruction_formulaC x)
  simpa [labelImGapObstructionError, Complex.add_re] using hre

lemma labelImGapObstructionError_abs_le
    (x : LongCodePoint 3 2) :
    Complex.abs (labelImGapObstructionError x) ≤ 1 / 6 := by
  let z1 := labelImGapObstructionActCoeff *
    longCodeChar (q := 3) labelImGapObstructionBetaAct x
  let z2 := (-labelImGapObstructionActCoeff) *
    longCodeChar (q := 3) (-labelImGapObstructionBetaAct) x
  let z3 := labelImGapObstructionInCoeff *
    longCodeChar (q := 3) labelImGapObstructionBetaIn x
  let z4 := labelImGapObstructionInCoeff *
    longCodeChar (q := 3) (-labelImGapObstructionBetaIn) x
  have h12 : Complex.abs (z1 + z2) ≤ Complex.abs z1 + Complex.abs z2 := by
    simpa using norm_add_le z1 z2
  have h123 : Complex.abs (z1 + z2 + z3) ≤ Complex.abs z1 + Complex.abs z2 + Complex.abs z3 := by
    calc
      Complex.abs (z1 + z2 + z3) ≤ Complex.abs (z1 + z2) + Complex.abs z3 := by
        simpa [add_assoc] using norm_add_le (z1 + z2) z3
      _ ≤ Complex.abs z1 + Complex.abs z2 + Complex.abs z3 := by
        linarith
  have h1234 :
      Complex.abs (z1 + z2 + z3 + z4) ≤
        Complex.abs z1 + Complex.abs z2 + Complex.abs z3 + Complex.abs z4 := by
    calc
      Complex.abs (z1 + z2 + z3 + z4) ≤ Complex.abs (z1 + z2 + z3) + Complex.abs z4 := by
        simpa [add_assoc] using norm_add_le (z1 + z2 + z3) z4
      _ ≤ Complex.abs z1 + Complex.abs z2 + Complex.abs z3 + Complex.abs z4 := by
        linarith
  have hz1 : Complex.abs z1 = 1 / 24 := by
    calc
      Complex.abs z1 =
              Complex.abs labelImGapObstructionActCoeff *
            Complex.abs (longCodeChar (q := 3) labelImGapObstructionBetaAct x) := by
              simp [z1]
      _ = 1 / 24 := by
              rw [labelImGapObstructionActCoeff_abs, longCodeChar_abs_eq_one]
              norm_num
  have hz2 : Complex.abs z2 = 1 / 24 := by
    calc
      Complex.abs z2 =
              Complex.abs (-labelImGapObstructionActCoeff) *
            Complex.abs (longCodeChar (q := 3) (-labelImGapObstructionBetaAct) x) := by
              simp [z2]
      _ = 1 / 24 := by
              have hnegabs : Complex.abs (-labelImGapObstructionActCoeff) = 1 / 24 := by
                simpa using labelImGapObstructionActCoeff_abs
              rw [hnegabs, longCodeChar_abs_eq_one (q := 3) (-labelImGapObstructionBetaAct) x]
              norm_num
  have hz3 : Complex.abs z3 = 1 / 24 := by
    calc
      Complex.abs z3 =
              Complex.abs labelImGapObstructionInCoeff *
            Complex.abs (longCodeChar (q := 3) labelImGapObstructionBetaIn x) := by
              simp [z3]
      _ = 1 / 24 := by
              rw [labelImGapObstructionInCoeff_abs, longCodeChar_abs_eq_one]
              norm_num
  have hz4 : Complex.abs z4 = 1 / 24 := by
    calc
      Complex.abs z4 =
              Complex.abs labelImGapObstructionInCoeff *
            Complex.abs (longCodeChar (q := 3) (-labelImGapObstructionBetaIn) x) := by
              simp [z4]
      _ = 1 / 24 := by
              rw [labelImGapObstructionInCoeff_abs,
                longCodeChar_abs_eq_one (q := 3) (-labelImGapObstructionBetaIn) x]
              norm_num
  have hsum : Complex.abs (z1 + z2 + z3 + z4) ≤ 4 * (1 / 24 : ℝ) := by
    rw [hz1, hz2, hz3, hz4] at h1234
    linarith
  have hEq :
      labelImGapObstructionError x = z1 + z2 + z3 + z4 := by
    simp [labelImGapObstructionError, z1, z2, z3, z4, add_assoc]
  rw [hEq]
  have : (4 : ℝ) * (1 / 24 : ℝ) = 1 / 6 := by norm_num
  rw [this] at hsum
  exact hsum

lemma labelImGapObstruction_nonneg
    (x : LongCodePoint 3 2) :
    0 ≤ labelImGapObstruction x := by
  have hformula := labelImGapObstruction_formula x
  have hbound :
      |(labelImGapObstructionError x).re| ≤ 1 / 6 := by
    exact (abs_re_le_complexAbs _).trans (labelImGapObstructionError_abs_le x)
  have hlow : -(1 / 6 : ℝ) ≤ (labelImGapObstructionError x).re := (abs_le.mp hbound).1
  rw [hformula]
  linarith

lemma labelImGapObstruction_le_one
    (x : LongCodePoint 3 2) :
    labelImGapObstruction x ≤ 1 := by
  have hformula := labelImGapObstruction_formula x
  have hbound :
      |(labelImGapObstructionError x).re| ≤ 1 / 6 := by
    exact (abs_re_le_complexAbs _).trans (labelImGapObstructionError_abs_le x)
  have hhigh : (labelImGapObstructionError x).re ≤ 1 / 6 := (abs_le.mp hbound).2
  rw [hformula]
  linarith

lemma labelImGapObstruction_mean :
    longCodeMean labelImGapObstruction = (1 / 3 : ℝ) := by
  have h0 :
      (longCodeMean labelImGapObstruction : ℂ) = (1 / 3 : ℂ) := by
    have hmean := longCodeFourierCoeffReal_zero_eq_mean (q := 3) (R := 2) labelImGapObstruction
    rw [labelImGapObstructionFourierCoeff] at hmean
    simpa [labelImGapObstructionSupport, labelImGapObstructionCoeff_zero] using hmean.symm
  exact Complex.ofReal_injective (by simpa using h0)

lemma labelImGapObstruction_influence_zero :
    longCodeLowDegreeInfluence (q := 3) (R := 2) 1 labelImGapObstruction (0 : Fin 2) =
      2 * (1 / 24 : ℝ) ^ (2 : ℕ) := by
  have hfilter :
      (Finset.univ.filter fun α : LongCodePoint 3 2 =>
        α (0 : Fin 2) ≠ 0 ∧ longCodeDegree (q := 3) α ≤ 1) =
      {labelImGapObstructionBetaAct, -labelImGapObstructionBetaAct} := by
    native_decide
  unfold longCodeLowDegreeInfluence
  rw [hfilter, Finset.sum_pair labelImGapObstructionBetaAct_ne_neg]
  rw [labelImGapObstructionFourierCoeff, ite_eq_left]
  rw [labelImGapObstructionFourierCoeff, ite_eq_left]
  · simp [labelImGapObstructionCoeff_betaAct,
      labelImGapObstructionCoeff_negBetaAct, labelImGapObstructionActCoeff, Complex.normSq, pow_two]
    norm_num
  · simp [labelImGapObstructionSupport]
  · simp [labelImGapObstructionSupport]

lemma labelImGapObstruction_influence_one :
    longCodeLowDegreeInfluence (q := 3) (R := 2) 1 labelImGapObstruction (1 : Fin 2) =
      2 * (1 / 24 : ℝ) ^ (2 : ℕ) := by
  have hfilter :
      (Finset.univ.filter fun α : LongCodePoint 3 2 =>
        α (1 : Fin 2) ≠ 0 ∧ longCodeDegree (q := 3) α ≤ 1) =
      {labelImGapObstructionBetaIn, -labelImGapObstructionBetaIn} := by
    native_decide
  unfold longCodeLowDegreeInfluence
  rw [hfilter, Finset.sum_pair labelImGapObstructionBetaIn_ne_neg]
  rw [labelImGapObstructionFourierCoeff, ite_eq_left]
  rw [labelImGapObstructionFourierCoeff, ite_eq_left]
  · simp [labelImGapObstructionCoeff_betaIn,
      labelImGapObstructionCoeff_negBetaIn, labelImGapObstructionInCoeff, Complex.normSq, pow_two]
    norm_num
  · simp [labelImGapObstructionSupport]
  · simp [labelImGapObstructionSupport]

lemma labelImGapObstruction_influence_le_quarter
    (j : Fin 2) :
    longCodeLowDegreeInfluence (q := 3) (R := 2) 1 labelImGapObstruction j ≤ (1 / 4 : ℝ) := by
  fin_cases j
  · have h := labelImGapObstruction_influence_zero
    simpa using h.le.trans (by norm_num : 2 * (1 / 24 : ℝ) ^ (2 : ℕ) ≤ 1 / 4)
  · have h := labelImGapObstruction_influence_one
    simpa using h.le.trans (by norm_num : 2 * (1 / 24 : ℝ) ^ (2 : ℕ) ≤ 1 / 4)

def labelImGapObstructionI : Fin 2 := 0

def labelImGapObstructionX : LongCodePoint 3 2 := 0

def labelImGapObstructionYr :
    longCodePaperGaussianInactiveIndex 3 2 labelImGapObstructionI → ℝ := fun _ => 0

def labelImGapObstructionZ :
    Fin (longCodePaperGaussianDim 3 2) → ℝ :=
  longCodePaperGaussianSplitAssemble
    (q := 3) (R := 2) labelImGapObstructionI (fun _ => 0) labelImGapObstructionYr

lemma labelImGapObstruction_base :
    longCodePaperCoordinateBase
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 labelImGapObstructionI
        labelImGapObstruction labelImGapObstructionX labelImGapObstructionZ
      =
    (1 / 3 : ℝ) + 2 * (mooPaperWolffEta 3) * (1 / 24 : ℝ) := by
  have hfilter :
      (Finset.univ.filter
        (fun β : LongCodePoint 3 2 =>
          β labelImGapObstructionI = 0 ∧ longCodeDegree (q := 3) β ≤ 1)) =
      {0, labelImGapObstructionBetaIn, -labelImGapObstructionBetaIn} := by
    native_decide
  have hdegIn : longCodeDegree (q := 3) labelImGapObstructionBetaIn = 1 := by
    native_decide
  have hdegNegIn : longCodeDegree (q := 3) (-labelImGapObstructionBetaIn) = 1 := by
    native_decide
  have hprod_zero :
      Finset.prod
          (Finset.univ.filter (fun j : Fin 2 => labelImGapObstructionI.1 < j.1))
          (fun j => longCodePaperDiscreteFactor (q := 3) (R := 2) (0 : LongCodePoint 3 2) j
            labelImGapObstructionX) =
        (1 : ℂ) := by
    simp [labelImGapObstructionI, longCodePaperDiscreteFactor]
  have hprod_betaIn :
      Finset.prod
          (Finset.univ.filter (fun j : Fin 2 => labelImGapObstructionI.1 < j.1))
          (fun j => longCodePaperDiscreteFactor (q := 3) (R := 2)
            labelImGapObstructionBetaIn j labelImGapObstructionX) =
        (1 : ℂ) := by
    simp [labelImGapObstructionI, labelImGapObstructionX, longCodePaperDiscreteFactor,
      labelImGapObstructionBetaIn]
  have hprod_negBetaIn :
      Finset.prod
          (Finset.univ.filter (fun j : Fin 2 => labelImGapObstructionI.1 < j.1))
          (fun j => longCodePaperDiscreteFactor (q := 3) (R := 2)
            (-labelImGapObstructionBetaIn) j labelImGapObstructionX) =
        (1 : ℂ) := by
    simp [labelImGapObstructionI, labelImGapObstructionX, longCodePaperDiscreteFactor,
      labelImGapObstructionBetaIn]
  have hmem0 : (0 : LongCodePoint 3 2) ∈ labelImGapObstructionSupport := by
    simp [labelImGapObstructionSupport]
  have hmemIn : labelImGapObstructionBetaIn ∈ labelImGapObstructionSupport := by
    simp [labelImGapObstructionSupport]
  have hmemNegIn : -labelImGapObstructionBetaIn ∈ labelImGapObstructionSupport := by
    simp [labelImGapObstructionSupport]
  have hdeg0 : longCodeDegree (q := 3) (0 : LongCodePoint 3 2) = 0 := by
    native_decide
  unfold longCodePaperCoordinateBase
  unfold longCodePaperCoordinateBaseC
  rw [hfilter]
  rw [Finset.sum_insert (by native_decide :
    (0 : LongCodePoint 3 2) ∉
      insert labelImGapObstructionBetaIn ({-labelImGapObstructionBetaIn} :
        Finset (LongCodePoint 3 2)))]
  rw [Finset.sum_insert (by native_decide :
    labelImGapObstructionBetaIn ∉ ({-labelImGapObstructionBetaIn} :
      Finset (LongCodePoint 3 2)))]
  rw [Finset.sum_singleton]
  rw [labelImGapObstructionFourierCoeff, ite_eq_left hmem0]
  rw [labelImGapObstructionFourierCoeff, ite_eq_left hmemIn]
  rw [labelImGapObstructionFourierCoeff, ite_eq_left hmemNegIn]
  rw [hprod_zero, hprod_betaIn, hprod_negBetaIn]
  simp [labelImGapObstructionCoeff_zero, labelImGapObstructionCoeff_betaIn,
    labelImGapObstructionCoeff_negBetaIn, labelImGapObstructionInCoeff, labelImGapObstructionI,
    hdeg0, hdegIn, hdegNegIn, one_sub_mooPaperWolffGamma]
  ring_nf

lemma labelImGapObstruction_baseAbsDeviation :
    longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 labelImGapObstructionI
        labelImGapObstruction labelImGapObstructionX labelImGapObstructionYr
      =
    2 * (mooPaperWolffEta 3) * (1 / 24 : ℝ) := by
  unfold longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
  have hbase :
      longCodePaperCoordinateBase
          (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 labelImGapObstructionI
          labelImGapObstruction labelImGapObstructionX
          (longCodePaperGaussianSplitAssemble
            (q := 3) (R := 2) labelImGapObstructionI (fun _ => 0) labelImGapObstructionYr)
        =
      (1 / 3 : ℝ) + 2 * (mooPaperWolffEta 3) * (1 / 24 : ℝ) := by
    simpa [labelImGapObstructionZ] using labelImGapObstruction_base
  rw [hbase]
  have hnonneg : 0 ≤ 2 * (mooPaperWolffEta 3) * (1 / 24 : ℝ) := by
    positivity [mooPaperWolffEta_pos 3]
  have heta_nonneg : 0 ≤ mooPaperWolffEta 3 := le_of_lt (mooPaperWolffEta_pos 3)
  simp [heta_nonneg]

lemma labelImGapObstructionGaussianLabelCoeffC_label1 :
    longCodePaperCoordinateGaussianLabelCoeffC
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 labelImGapObstructionI
        labelImGapObstruction labelImGapObstructionLabel1
        labelImGapObstructionX labelImGapObstructionZ
      =
    ((mooPaperWolffEta 3 * (1 / 24 : ℝ) : ℝ) : ℂ) * Complex.I := by
  have hgamma_eta : ((1 : ℂ) - (mooPaperWolffGamma 3 : ℂ)) = (mooPaperWolffEta 3 : ℂ) := by
    exact_mod_cast one_sub_mooPaperWolffGamma 3
  have hfilter :
      (Finset.univ.filter
        (fun β : LongCodePoint 3 2 =>
          β labelImGapObstructionI = labelImGapObstructionLabel1.1 ∧
            longCodeDegree (q := 3) β ≤ 1)) =
      {labelImGapObstructionBetaAct} := by
    native_decide
  have hdeg : longCodeDegree (q := 3) labelImGapObstructionBetaAct = 1 := by
    native_decide
  have hmem : labelImGapObstructionBetaAct ∈ labelImGapObstructionSupport := by
    simp [labelImGapObstructionSupport]
  have hprod_left :
      ∏ j with ↑j < ↑labelImGapObstructionI,
          longCodePaperGaussianFactor (q := 3) (R := 2)
            labelImGapObstructionBetaAct j labelImGapObstructionZ = 1 := by
    simp [labelImGapObstructionI]
  have hprod_right :
      ∏ j with ↑labelImGapObstructionI < ↑j,
          longCodePaperDiscreteFactor (q := 3) (R := 2)
            labelImGapObstructionBetaAct j labelImGapObstructionX = 1 := by
    simp [labelImGapObstructionI, labelImGapObstructionX, labelImGapObstructionBetaAct,
      longCodePaperDiscreteFactor]
  unfold longCodePaperCoordinateGaussianLabelCoeffC
  rw [hfilter, Finset.sum_singleton]
  unfold longCodePaperCoordinateRestCoeffC
  rw [labelImGapObstructionFourierCoeff, ite_eq_left hmem]
  have hcoeff :
      labelImGapObstructionCoeff labelImGapObstructionBetaAct = labelImGapObstructionActCoeff := by
    simpa using labelImGapObstructionCoeff_betaAct
  rw [hdeg, hcoeff]
  simp [hprod_left, hprod_right]
  rw [hgamma_eta]
  simp [labelImGapObstructionActCoeff]
  ring

lemma labelImGapObstructionGaussianLabelCoeffC_labelNeg :
    longCodePaperCoordinateGaussianLabelCoeffC
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 labelImGapObstructionI
        labelImGapObstruction labelImGapObstructionLabelNeg
        labelImGapObstructionX labelImGapObstructionZ
      =
    -(((mooPaperWolffEta 3 * (1 / 24 : ℝ) : ℝ) : ℂ) * Complex.I) := by
  have hgamma_eta : ((1 : ℂ) - (mooPaperWolffGamma 3 : ℂ)) = (mooPaperWolffEta 3 : ℂ) := by
    exact_mod_cast one_sub_mooPaperWolffGamma 3
  have hfilter :
      (Finset.univ.filter
        (fun β : LongCodePoint 3 2 =>
          β labelImGapObstructionI = labelImGapObstructionLabelNeg.1 ∧
            longCodeDegree (q := 3) β ≤ 1)) =
      {-labelImGapObstructionBetaAct} := by
    native_decide
  have hdeg : longCodeDegree (q := 3) (-labelImGapObstructionBetaAct) = 1 := by
    native_decide
  have hmem : -labelImGapObstructionBetaAct ∈ labelImGapObstructionSupport := by
    simp [labelImGapObstructionSupport]
  have hprod_left :
      ∏ j with ↑j < ↑labelImGapObstructionI,
          longCodePaperGaussianFactor (q := 3) (R := 2)
            (-labelImGapObstructionBetaAct) j labelImGapObstructionZ = 1 := by
    simp [labelImGapObstructionI]
  have hprod_right :
      ∏ j with ↑labelImGapObstructionI < ↑j,
          longCodePaperDiscreteFactor (q := 3) (R := 2)
            (-labelImGapObstructionBetaAct) j labelImGapObstructionX = 1 := by
    simp [labelImGapObstructionI, labelImGapObstructionX, labelImGapObstructionBetaAct,
      longCodePaperDiscreteFactor]
  unfold longCodePaperCoordinateGaussianLabelCoeffC
  rw [hfilter, Finset.sum_singleton]
  unfold longCodePaperCoordinateRestCoeffC
  rw [labelImGapObstructionFourierCoeff, ite_eq_left hmem]
  have hcoeff :
      labelImGapObstructionCoeff (-labelImGapObstructionBetaAct) =
        -labelImGapObstructionActCoeff := by
    simpa using labelImGapObstructionCoeff_negBetaAct
  rw [hdeg, hcoeff]
  simp [hprod_left, hprod_right]
  rw [hgamma_eta]
  simp [labelImGapObstructionActCoeff]
  ring

lemma labelImGapObstructionGaussianLabelCoeff_eq_zero
    (a : LongCodePaperGaussianLabel 3) :
    longCodePaperCoordinateGaussianLabelCoeff
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 labelImGapObstructionI
        labelImGapObstruction a labelImGapObstructionX labelImGapObstructionZ
      =
    0 := by
  rcases labelImGapObstructionLabel_cases a with rfl | rfl
  · have hC :
        longCodePaperCoordinateGaussianLabelCoeffC
            (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 labelImGapObstructionI
            labelImGapObstruction labelImGapObstructionLabel1 labelImGapObstructionX
            labelImGapObstructionZ
          =
        ((mooPaperWolffEta 3 * (1 / 24 : ℝ) : ℝ) : ℂ) * Complex.I := by
      simpa [labelImGapObstructionZ] using labelImGapObstructionGaussianLabelCoeffC_label1
    simp [longCodePaperCoordinateGaussianLabelCoeff, hC]
  · have hC :
        longCodePaperCoordinateGaussianLabelCoeffC
            (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 labelImGapObstructionI
            labelImGapObstruction labelImGapObstructionLabelNeg labelImGapObstructionX
            labelImGapObstructionZ
          =
        -(((mooPaperWolffEta 3 * (1 / 24 : ℝ) : ℝ) : ℂ) * Complex.I) := by
      simpa [labelImGapObstructionZ] using labelImGapObstructionGaussianLabelCoeffC_labelNeg
    simp [longCodePaperCoordinateGaussianLabelCoeff, hC]

lemma labelImGapObstruction_activeLabelImSqMass :
    longCodePaperCoordinateActiveLabelImSqMass
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 labelImGapObstructionI
        labelImGapObstruction labelImGapObstructionX labelImGapObstructionZ
      =
    2 * (mooPaperWolffEta 3 * (1 / 24 : ℝ)) ^ (2 : ℕ) := by
  have huniv :
      (Finset.univ : Finset (LongCodePaperGaussianLabel 3)) =
      {labelImGapObstructionLabel1, labelImGapObstructionLabelNeg} := by
    native_decide
  unfold longCodePaperCoordinateActiveLabelImSqMass
  rw [huniv, Finset.sum_pair labelImGapObstructionLabel1_ne_labelNeg]
  rw [labelImGapObstructionGaussianLabelCoeffC_label1,
    labelImGapObstructionGaussianLabelCoeffC_labelNeg]
  simp [pow_two]
  ring

lemma labelImGapObstruction_labelImWeightedIntegrand_pos :
    0 <
      longCodePaperCoordinateInactiveBaseAbsDeviationLabelImWeightedIntegrand
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 labelImGapObstructionI
        labelImGapObstruction labelImGapObstructionX labelImGapObstructionYr := by
  have hmain :
      longCodePaperCoordinateInactiveBaseAbsDeviationLabelImWeightedIntegrand
          (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 labelImGapObstructionI
          labelImGapObstruction labelImGapObstructionX labelImGapObstructionYr
        =
      2 * mooPaperWolffEta 3 * (1 / 24 : ℝ) *
        (2 * (mooPaperWolffEta 3 * (1 / 24 : ℝ)) ^ (2 : ℕ)) := by
    unfold longCodePaperCoordinateInactiveBaseAbsDeviationLabelImWeightedIntegrand
    have hmass :
        longCodePaperCoordinateActiveLabelImSqMass
            (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 labelImGapObstructionI
            labelImGapObstruction labelImGapObstructionX
            (longCodePaperGaussianSplitAssemble
              (q := 3) (R := 2) labelImGapObstructionI (fun _ => 0) labelImGapObstructionYr)
          =
        2 * (mooPaperWolffEta 3 * (1 / 24 : ℝ)) ^ (2 : ℕ) := by
      simpa [labelImGapObstructionZ] using labelImGapObstruction_activeLabelImSqMass
    change
      longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
          (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 labelImGapObstructionI
          labelImGapObstruction labelImGapObstructionX labelImGapObstructionYr *
        longCodePaperCoordinateActiveLabelImSqMass
          (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 labelImGapObstructionI
          labelImGapObstruction labelImGapObstructionX
          (longCodePaperGaussianSplitAssemble
            (q := 3) (R := 2) labelImGapObstructionI (fun _ => 0) labelImGapObstructionYr)
      =
      2 * mooPaperWolffEta 3 * (1 / 24 : ℝ) *
        (2 * (mooPaperWolffEta 3 * (1 / 24 : ℝ)) ^ (2 : ℕ))
    rw [labelImGapObstruction_baseAbsDeviation, hmass]
  rw [hmain]
  positivity [mooPaperWolffEta_pos 3]

lemma labelImGapObstruction_labelRealWeightedIntegrand_eq_zero :
    longCodePaperCoordinateInactiveBaseAbsDeviationLabelRealWeightedIntegrand
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 labelImGapObstructionI
        labelImGapObstruction labelImGapObstructionX labelImGapObstructionYr
      =
    0 := by
  unfold longCodePaperCoordinateInactiveBaseAbsDeviationLabelRealWeightedIntegrand
  have hsum :
      ∑ a : LongCodePaperGaussianLabel 3,
        (longCodePaperCoordinateGaussianLabelCoeff
          (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 labelImGapObstructionI
          labelImGapObstruction a labelImGapObstructionX labelImGapObstructionZ) ^ (2 : ℕ)
        =
      0 := by
    refine Finset.sum_eq_zero ?_
    intro a ha
    rw [labelImGapObstructionGaussianLabelCoeff_eq_zero]
    simp
  have hsum' :
      ∑ a : LongCodePaperGaussianLabel 3,
        (longCodePaperCoordinateGaussianLabelCoeff
          (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 labelImGapObstructionI
          labelImGapObstruction a labelImGapObstructionX
          (longCodePaperGaussianSplitAssemble
            (q := 3) (R := 2) labelImGapObstructionI (fun _ => 0) labelImGapObstructionYr)) ^ (2 : ℕ)
        =
      0 := by
    simpa [labelImGapObstructionZ] using hsum
  change
    longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 labelImGapObstructionI
        labelImGapObstruction labelImGapObstructionX labelImGapObstructionYr *
      (∑ a : LongCodePaperGaussianLabel 3,
        (longCodePaperCoordinateGaussianLabelCoeff
          (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 labelImGapObstructionI
          labelImGapObstruction a labelImGapObstructionX
          (longCodePaperGaussianSplitAssemble
            (q := 3) (R := 2) labelImGapObstructionI (fun _ => 0) labelImGapObstructionYr)) ^ (2 : ℕ))
      = 0
  rw [hsum']
  ring

lemma labelImGapObstruction_gaussianPolyAbsDeviationCubeIntegrand_eq_const
    (ya : LongCodePaperGaussianLabel 3 → ℝ) :
    longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 labelImGapObstructionI
        labelImGapObstruction labelImGapObstructionX
        (longCodePaperGaussianSplitAssemble
          (q := 3) (R := 2) labelImGapObstructionI ya labelImGapObstructionYr)
      =
    longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 labelImGapObstructionI
        labelImGapObstruction labelImGapObstructionX labelImGapObstructionYr := by
  have hsum :
      ∑ a : LongCodePaperGaussianLabel 3,
        longCodePaperCoordinateGaussianLabelCoeff
          (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 labelImGapObstructionI
          labelImGapObstruction a labelImGapObstructionX labelImGapObstructionZ * ya a
        =
      0 := by
    refine Finset.sum_eq_zero ?_
    intro a ha
    rw [labelImGapObstructionGaussianLabelCoeff_eq_zero]
    simp
  have hpoint :=
    longCodePaperCoordinateGaussianPointwise_splitAssemble_eq
      (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 labelImGapObstructionI labelImGapObstruction
      (fun t => |t - 1 / (3 : ℝ)| ^ (3 : ℕ))
      labelImGapObstructionX ya labelImGapObstructionYr
  have hsum' :
      ∑ a : LongCodePaperGaussianLabel 3,
        longCodePaperCoordinateGaussianLabelCoeff
          (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 labelImGapObstructionI
          labelImGapObstruction a labelImGapObstructionX
          (longCodePaperGaussianSplitAssemble
            (q := 3) (R := 2) labelImGapObstructionI (fun _ => 0) labelImGapObstructionYr) * ya a
        =
      0 := by
    simpa [labelImGapObstructionZ] using hsum
  rw [hsum'] at hpoint
  simpa [longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand,
    longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand,
    longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand] using hpoint

lemma labelImGapObstruction_centeredIncrement_eq_zero :
    longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 labelImGapObstructionI
        labelImGapObstruction labelImGapObstructionX labelImGapObstructionYr
      =
    0 := by
  unfold longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
  have hconst :
      (fun ya : LongCodePaperGaussianLabel 3 → ℝ =>
        longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
          (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 labelImGapObstructionI
          labelImGapObstruction labelImGapObstructionX
          (longCodePaperGaussianSplitAssemble
            (q := 3) (R := 2) labelImGapObstructionI ya labelImGapObstructionYr))
        =
      fun _ : LongCodePaperGaussianLabel 3 → ℝ =>
        longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
          (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 labelImGapObstructionI
          labelImGapObstruction labelImGapObstructionX labelImGapObstructionYr := by
    funext ya
    exact labelImGapObstruction_gaussianPolyAbsDeviationCubeIntegrand_eq_const ya
  rw [hconst]
  simp

lemma labelImGapObstruction_labelImGapIntegrand_eq_zero :
    longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLabelImGapIntegrand
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 labelImGapObstructionI
        labelImGapObstruction labelImGapObstructionX labelImGapObstructionYr
      =
    0 := by
  unfold longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLabelImGapIntegrand
  rw [labelImGapObstruction_centeredIncrement_eq_zero,
    labelImGapObstruction_labelRealWeightedIntegrand_eq_zero]
  ring

theorem
    not_MooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLabelImGapBridgeAtWolffGamma_three :
    ¬
      MooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementLabelImGapBridgeAtWolffGamma
        3 := by
  intro hbridge
  have hlocal :=
    hbridge 1 (1 / 4 : ℝ)
      (by positivity)
      (by norm_num)
      (R := 2)
      labelImGapObstruction
      labelImGapObstruction_nonneg
      labelImGapObstruction_le_one
      labelImGapObstruction_mean
      labelImGapObstruction_influence_le_quarter
      labelImGapObstructionI
      labelImGapObstructionX
      labelImGapObstructionYr
  have hleft_pos :
      0 <
        3 *
          longCodePaperCoordinateInactiveBaseAbsDeviationLabelImWeightedIntegrand
            (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 labelImGapObstructionI
            labelImGapObstruction labelImGapObstructionX labelImGapObstructionYr := by
    have hpos := labelImGapObstruction_labelImWeightedIntegrand_pos
    nlinarith
  rw [labelImGapObstruction_labelImGapIntegrand_eq_zero] at hlocal
  exact (not_lt_of_ge hlocal) hleft_pos
