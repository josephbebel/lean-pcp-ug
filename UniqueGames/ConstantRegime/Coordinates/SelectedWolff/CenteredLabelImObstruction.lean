import UniqueGames.ConstantRegime.Coordinates.SelectedWolff.CenteredLabelIm
import UniqueGames.ConstantRegime.Coordinates.Direct.AveragedCoeffCubicWolff
import UniqueGames.ConstantRegime.RealChain.SymmetricReconstruction
import UniqueGames.LongCodeMOO.RealChain.Ensemble.PairingAlgebra

/-!
# UniqueGames.ConstantRegime.Coordinates.SelectedWolff.CenteredLabelImObstruction

Counterexample at `q = 3` to the selected-`lam`, fixed-`γ` centered-plus-imaginary quadratic
bound.

The counterexample is a two-coordinate `q = 3` sparse Fourier witness with:

* constant coefficient `1 / 3`,
* a purely imaginary active pair on coordinate `0`,
* a real inactive pair on coordinate `1`.

The active pair has magnitude `t = 1 / 10000`, much smaller than the inactive magnitude
`s = 1 / 24`. The selected-`lam`, fixed-`γ` centered-plus-imaginary average has a contribution
of order `s * t^2`, whereas the proposed bound has order `t^3`. The final theorem uses this
witness to refute the combined averaged bound.
-/

namespace UniqueGames.ConstantRegime
open ForMathlib

open MeasureTheory ProbabilityTheory Gaussian
open scoped BigOperators ComplexConjugate

noncomputable section

def centeredSelectedObstructionBetaAct : LongCodePoint 3 2 :=
  Function.update 0 (0 : Fin 2) 1

def centeredSelectedObstructionBetaIn : LongCodePoint 3 2 :=
  Function.update 0 (1 : Fin 2) 1

def centeredSelectedObstructionSupport : Finset (LongCodePoint 3 2) :=
  insert 0 <|
    insert centeredSelectedObstructionBetaAct <|
      insert (-centeredSelectedObstructionBetaAct) <|
        insert centeredSelectedObstructionBetaIn { -centeredSelectedObstructionBetaIn }

def centeredSelectedObstructionActCoeff : ℂ :=
  ((1 / 10000 : ℝ) : ℂ) * Complex.I

def centeredSelectedObstructionInCoeff : ℂ :=
  (1 / 24 : ℂ)

def centeredSelectedObstructionCoeff : LongCodePoint 3 2 → ℂ := fun β =>
  if β = 0 then
    (1 / 3 : ℂ)
  else if β = centeredSelectedObstructionBetaAct then
    centeredSelectedObstructionActCoeff
  else if β = -centeredSelectedObstructionBetaAct then
    -centeredSelectedObstructionActCoeff
  else if β = centeredSelectedObstructionBetaIn then
    centeredSelectedObstructionInCoeff
  else if β = -centeredSelectedObstructionBetaIn then
    centeredSelectedObstructionInCoeff
  else
    0

lemma centeredSelectedObstructionBetaAct_ne_zero :
    centeredSelectedObstructionBetaAct ≠ (0 : LongCodePoint 3 2) := by
  native_decide

lemma centeredSelectedObstructionBetaIn_ne_zero :
    centeredSelectedObstructionBetaIn ≠ (0 : LongCodePoint 3 2) := by
  native_decide

lemma centeredSelectedObstructionBetaAct_ne_neg :
    centeredSelectedObstructionBetaAct ≠ -centeredSelectedObstructionBetaAct := by
  native_decide

lemma centeredSelectedObstructionBetaIn_ne_neg :
    centeredSelectedObstructionBetaIn ≠ -centeredSelectedObstructionBetaIn := by
  native_decide

lemma centeredSelectedObstructionBetaAct_ne_betaIn :
    centeredSelectedObstructionBetaAct ≠ centeredSelectedObstructionBetaIn := by
  native_decide

lemma centeredSelectedObstructionBetaAct_ne_negBetaIn :
    centeredSelectedObstructionBetaAct ≠ -centeredSelectedObstructionBetaIn := by
  native_decide

lemma centeredSelectedObstructionNegBetaAct_ne_betaIn :
    -centeredSelectedObstructionBetaAct ≠ centeredSelectedObstructionBetaIn := by
  native_decide

lemma centeredSelectedObstructionNegBetaAct_ne_negBetaIn :
    -centeredSelectedObstructionBetaAct ≠ -centeredSelectedObstructionBetaIn := by
  native_decide

lemma centeredSelectedObstructionBetaIn_ne_betaAct :
    centeredSelectedObstructionBetaIn ≠ centeredSelectedObstructionBetaAct := by
  intro h
  exact centeredSelectedObstructionBetaAct_ne_betaIn h.symm

lemma centeredSelectedObstructionBetaIn_ne_negBetaAct :
    centeredSelectedObstructionBetaIn ≠ -centeredSelectedObstructionBetaAct := by
  intro h
  exact centeredSelectedObstructionNegBetaAct_ne_betaIn h.symm

lemma centeredSelectedObstructionNegBetaIn_ne_betaAct :
    -centeredSelectedObstructionBetaIn ≠ centeredSelectedObstructionBetaAct := by
  intro h
  exact centeredSelectedObstructionBetaAct_ne_negBetaIn h.symm

lemma centeredSelectedObstructionNegBetaIn_ne_negBetaAct :
    -centeredSelectedObstructionBetaIn ≠ -centeredSelectedObstructionBetaAct := by
  intro h
  exact centeredSelectedObstructionNegBetaAct_ne_negBetaIn h.symm

@[simp]
lemma centeredSelectedObstruction_negZero :
    -(0 : LongCodePoint 3 2) = 0 := by
  ext i
  exact neg_zero

@[simp]
lemma centeredSelectedObstruction_negNeg (β : LongCodePoint 3 2) :
    -(-β) = β := by
  ext i
  exact neg_neg (β i)

lemma centeredSelectedObstruction_eq_neg_of_neg_eq
    {β γ : LongCodePoint 3 2} (h : -β = γ) :
    β = -γ := by
  calc
    β = -(-β) := (neg_neg β).symm
    _ = -γ := congrArg Neg.neg h

lemma centeredSelectedObstructionNegBetaAct_ne_zero :
    -centeredSelectedObstructionBetaAct ≠ (0 : LongCodePoint 3 2) := by
  intro h
  apply centeredSelectedObstructionBetaAct_ne_zero
  calc
    centeredSelectedObstructionBetaAct = -0 :=
      centeredSelectedObstruction_eq_neg_of_neg_eq h
    _ = 0 := neg_zero

lemma centeredSelectedObstructionNegBetaIn_ne_zero :
    -centeredSelectedObstructionBetaIn ≠ (0 : LongCodePoint 3 2) := by
  intro h
  apply centeredSelectedObstructionBetaIn_ne_zero
  calc
    centeredSelectedObstructionBetaIn = -0 :=
      centeredSelectedObstruction_eq_neg_of_neg_eq h
    _ = 0 := neg_zero

lemma centeredSelectedObstructionSupport_negClosed :
    LongCodePointNegClosed centeredSelectedObstructionSupport := by
  intro β
  simp only [centeredSelectedObstructionSupport, Finset.mem_insert, Finset.mem_singleton]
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
        -β = -(-centeredSelectedObstructionBetaAct) := congrArg Neg.neg hNegAct
        _ = centeredSelectedObstructionBetaAct := neg_neg _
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
        -β = -(-centeredSelectedObstructionBetaIn) := congrArg Neg.neg hNegIn
        _ = centeredSelectedObstructionBetaIn := neg_neg _
  · rintro (h0 | hAct | hNegAct | hIn | hNegIn)
    · left
      calc
        β = -(-β) := (neg_neg β).symm
        _ = -0 := congrArg Neg.neg h0
        _ = 0 := neg_zero
    · right
      right
      left
      exact centeredSelectedObstruction_eq_neg_of_neg_eq hAct
    · right
      left
      calc
        β = -(-centeredSelectedObstructionBetaAct) :=
          centeredSelectedObstruction_eq_neg_of_neg_eq hNegAct
        _ = centeredSelectedObstructionBetaAct := neg_neg _
    · right
      right
      right
      right
      exact centeredSelectedObstruction_eq_neg_of_neg_eq hIn
    · right
      right
      right
      left
      calc
        β = -(-centeredSelectedObstructionBetaIn) :=
          centeredSelectedObstruction_eq_neg_of_neg_eq hNegIn
        _ = centeredSelectedObstructionBetaIn := neg_neg _

lemma centeredSelectedObstructionActCoeff_conj :
    Complex.conj centeredSelectedObstructionActCoeff = -centeredSelectedObstructionActCoeff := by
  apply Complex.ext <;> norm_num [centeredSelectedObstructionActCoeff]

lemma centeredSelectedObstructionInCoeff_conj :
    Complex.conj centeredSelectedObstructionInCoeff = centeredSelectedObstructionInCoeff := by
  apply Complex.ext <;> norm_num [centeredSelectedObstructionInCoeff]

lemma centeredSelectedObstructionCoeff_zero :
    centeredSelectedObstructionCoeff 0 = (1 / 3 : ℂ) := by
  unfold centeredSelectedObstructionCoeff
  simp

lemma centeredSelectedObstructionCoeff_betaAct :
    centeredSelectedObstructionCoeff centeredSelectedObstructionBetaAct =
      centeredSelectedObstructionActCoeff := by
  unfold centeredSelectedObstructionCoeff
  simp [centeredSelectedObstructionBetaAct_ne_zero]

lemma centeredSelectedObstructionCoeff_negBetaAct :
    centeredSelectedObstructionCoeff (-centeredSelectedObstructionBetaAct) =
      -centeredSelectedObstructionActCoeff := by
  have hneq : -centeredSelectedObstructionBetaAct ≠ centeredSelectedObstructionBetaAct := by
    intro h
    exact centeredSelectedObstructionBetaAct_ne_neg h.symm
  unfold centeredSelectedObstructionCoeff
  simp [centeredSelectedObstructionBetaAct_ne_zero, hneq]

lemma centeredSelectedObstructionCoeff_betaIn :
    centeredSelectedObstructionCoeff centeredSelectedObstructionBetaIn =
      centeredSelectedObstructionInCoeff := by
  unfold centeredSelectedObstructionCoeff
  simp [centeredSelectedObstructionBetaIn_ne_zero,
    centeredSelectedObstructionBetaIn_ne_betaAct,
    centeredSelectedObstructionBetaIn_ne_negBetaAct]

lemma centeredSelectedObstructionCoeff_negBetaIn :
    centeredSelectedObstructionCoeff (-centeredSelectedObstructionBetaIn) =
      centeredSelectedObstructionInCoeff := by
  have hneq : -centeredSelectedObstructionBetaIn ≠ centeredSelectedObstructionBetaIn := by
    intro h
    exact centeredSelectedObstructionBetaIn_ne_neg h.symm
  unfold centeredSelectedObstructionCoeff
  simp [centeredSelectedObstructionBetaIn_ne_zero,
    centeredSelectedObstructionNegBetaIn_ne_betaAct,
    centeredSelectedObstructionBetaIn_ne_betaAct, hneq]

lemma centeredSelectedObstructionCoeff_conjSymmetric :
    LongCodePointConjSymmetric centeredSelectedObstructionCoeff := by
  intro β
  by_cases h0 : β = 0
  · subst h0
    calc
      centeredSelectedObstructionCoeff (-0) =
          centeredSelectedObstructionCoeff 0 :=
        congrArg centeredSelectedObstructionCoeff centeredSelectedObstruction_negZero
      _ = (1 / 3 : ℂ) := centeredSelectedObstructionCoeff_zero
      _ = Complex.conj (1 / 3 : ℂ) := by
        rw [map_div₀, map_one, Complex.conj_ofNat]
      _ = Complex.conj (centeredSelectedObstructionCoeff 0) :=
        congrArg Complex.conj centeredSelectedObstructionCoeff_zero.symm
  by_cases hAct : β = centeredSelectedObstructionBetaAct
  · have hNeg : -β = -centeredSelectedObstructionBetaAct := congrArg Neg.neg hAct
    calc
      centeredSelectedObstructionCoeff (-β) =
          centeredSelectedObstructionCoeff (-centeredSelectedObstructionBetaAct) :=
        congrArg centeredSelectedObstructionCoeff hNeg
      _ = -centeredSelectedObstructionActCoeff :=
        centeredSelectedObstructionCoeff_negBetaAct
      _ = Complex.conj centeredSelectedObstructionActCoeff :=
        centeredSelectedObstructionActCoeff_conj.symm
      _ = Complex.conj (centeredSelectedObstructionCoeff β) := by
        rw [hAct, centeredSelectedObstructionCoeff_betaAct]
  by_cases hNegAct : β = -centeredSelectedObstructionBetaAct
  · have hNeg : -β = centeredSelectedObstructionBetaAct := by
      calc
        -β = -(-centeredSelectedObstructionBetaAct) := congrArg Neg.neg hNegAct
        _ = centeredSelectedObstructionBetaAct := neg_neg _
    calc
      centeredSelectedObstructionCoeff (-β) =
          centeredSelectedObstructionCoeff centeredSelectedObstructionBetaAct :=
        congrArg centeredSelectedObstructionCoeff hNeg
      _ = centeredSelectedObstructionActCoeff := centeredSelectedObstructionCoeff_betaAct
      _ = Complex.conj (-centeredSelectedObstructionActCoeff) := by
        simp [centeredSelectedObstructionActCoeff_conj]
      _ = Complex.conj (centeredSelectedObstructionCoeff β) := by
        rw [hNegAct, centeredSelectedObstructionCoeff_negBetaAct]
  by_cases hIn : β = centeredSelectedObstructionBetaIn
  · have hNeg : -β = -centeredSelectedObstructionBetaIn := congrArg Neg.neg hIn
    calc
      centeredSelectedObstructionCoeff (-β) =
          centeredSelectedObstructionCoeff (-centeredSelectedObstructionBetaIn) :=
        congrArg centeredSelectedObstructionCoeff hNeg
      _ = centeredSelectedObstructionInCoeff :=
        centeredSelectedObstructionCoeff_negBetaIn
      _ = Complex.conj centeredSelectedObstructionInCoeff :=
        centeredSelectedObstructionInCoeff_conj.symm
      _ = Complex.conj (centeredSelectedObstructionCoeff β) := by
        rw [hIn, centeredSelectedObstructionCoeff_betaIn]
  by_cases hNegIn : β = -centeredSelectedObstructionBetaIn
  · have hNeg : -β = centeredSelectedObstructionBetaIn := by
      calc
        -β = -(-centeredSelectedObstructionBetaIn) := congrArg Neg.neg hNegIn
        _ = centeredSelectedObstructionBetaIn := neg_neg _
    calc
      centeredSelectedObstructionCoeff (-β) =
          centeredSelectedObstructionCoeff centeredSelectedObstructionBetaIn :=
        congrArg centeredSelectedObstructionCoeff hNeg
      _ = centeredSelectedObstructionInCoeff := centeredSelectedObstructionCoeff_betaIn
      _ = Complex.conj centeredSelectedObstructionInCoeff :=
        centeredSelectedObstructionInCoeff_conj.symm
      _ = Complex.conj (centeredSelectedObstructionCoeff β) := by
        rw [hNegIn, centeredSelectedObstructionCoeff_negBetaIn]
  have hneg0 : -β ≠ (0 : LongCodePoint 3 2) := by
    intro h
    apply h0
    calc
      β = -0 := centeredSelectedObstruction_eq_neg_of_neg_eq h
      _ = 0 := neg_zero
  have hnegAct : -β ≠ centeredSelectedObstructionBetaAct := by
    intro h
    apply hNegAct
    exact centeredSelectedObstruction_eq_neg_of_neg_eq h
  have hnegNegAct : -β ≠ -centeredSelectedObstructionBetaAct := by
    intro h
    apply hAct
    calc
      β = -(-centeredSelectedObstructionBetaAct) :=
        centeredSelectedObstruction_eq_neg_of_neg_eq h
      _ = centeredSelectedObstructionBetaAct := neg_neg _
  have hnegIn : -β ≠ centeredSelectedObstructionBetaIn := by
    intro h
    apply hNegIn
    exact centeredSelectedObstruction_eq_neg_of_neg_eq h
  have hnegNegIn : -β ≠ -centeredSelectedObstructionBetaIn := by
    intro h
    apply hIn
    calc
      β = -(-centeredSelectedObstructionBetaIn) :=
        centeredSelectedObstruction_eq_neg_of_neg_eq h
      _ = centeredSelectedObstructionBetaIn := neg_neg _
  have hcoeff : centeredSelectedObstructionCoeff β = 0 := by
    unfold centeredSelectedObstructionCoeff
    simp [h0, hAct, hNegAct, hIn, hNegIn]
  have hnegCoeff : centeredSelectedObstructionCoeff (-β) = 0 := by
    unfold centeredSelectedObstructionCoeff
    simp [hneg0, hnegAct, hnegNegAct, hnegIn, hnegNegIn]
  calc
    centeredSelectedObstructionCoeff (-β) = 0 := hnegCoeff
    _ = Complex.conj 0 := by simp
    _ = Complex.conj (centeredSelectedObstructionCoeff β) := by rw [hcoeff]

def centeredSelectedObstruction : LongCodeRealFunc 3 2 :=
  longCodeSparseBasisSumR
    centeredSelectedObstructionSupport
    centeredSelectedObstructionCoeff

lemma centeredSelectedObstructionFourierCoeff
    (β : LongCodePoint 3 2) :
    longCodeFourierCoeffReal (q := 3) (R := 2) centeredSelectedObstruction β =
      if β ∈ centeredSelectedObstructionSupport then centeredSelectedObstructionCoeff β else 0 := by
  simpa [centeredSelectedObstruction] using
    longCodeFourierCoeffReal_sparseBasisSumR
      (q := 3) (R := 2)
      centeredSelectedObstructionSupport
      centeredSelectedObstructionSupport_negClosed
      centeredSelectedObstructionCoeff
      centeredSelectedObstructionCoeff_conjSymmetric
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

def centeredSelectedObstructionLabel1 : LongCodePaperGaussianLabel 3 :=
  ⟨(1 : LongCodeValue 3), by native_decide⟩

def centeredSelectedObstructionLabelNeg : LongCodePaperGaussianLabel 3 :=
  ⟨(-(1 : LongCodeValue 3)), by native_decide⟩

lemma centeredSelectedObstructionLabel1_ne_labelNeg :
    centeredSelectedObstructionLabel1 ≠ centeredSelectedObstructionLabelNeg := by
  native_decide

lemma centeredSelectedObstructionLabel_cases
    (a : LongCodePaperGaussianLabel 3) :
    a = centeredSelectedObstructionLabel1 ∨ a = centeredSelectedObstructionLabelNeg := by
  have ha : a ∈ (Finset.univ : Finset (LongCodePaperGaussianLabel 3)) := by
    simp
  have huniv :
      (Finset.univ : Finset (LongCodePaperGaussianLabel 3)) =
        {centeredSelectedObstructionLabel1, centeredSelectedObstructionLabelNeg} := by
    native_decide
  rw [huniv] at ha
  simpa [centeredSelectedObstructionLabel1_ne_labelNeg] using ha

lemma centeredSelectedObstructionActCoeff_abs :
    Complex.abs centeredSelectedObstructionActCoeff = 1 / 10000 := by
  have hsq : Complex.abs centeredSelectedObstructionActCoeff ^ (2 : ℕ) = (1 / 10000 : ℝ) ^ (2 : ℕ) := by
    rw [Complex.sq_abs]
    simp [centeredSelectedObstructionActCoeff, Complex.normSq, pow_two]
  have hnonneg : 0 ≤ Complex.abs centeredSelectedObstructionActCoeff := Complex.abs.nonneg _
  nlinarith

lemma centeredSelectedObstructionInCoeff_abs :
    Complex.abs centeredSelectedObstructionInCoeff = 1 / 24 := by
  have hsq : Complex.abs centeredSelectedObstructionInCoeff ^ (2 : ℕ) = (1 / 24 : ℝ) ^ (2 : ℕ) := by
    rw [Complex.sq_abs]
    simp [centeredSelectedObstructionInCoeff, Complex.normSq, pow_two]
  have hnonneg : 0 ≤ Complex.abs centeredSelectedObstructionInCoeff := Complex.abs.nonneg _
  nlinarith

def centeredSelectedObstructionError (x : LongCodePoint 3 2) : ℂ :=
  centeredSelectedObstructionActCoeff * longCodeChar (q := 3) centeredSelectedObstructionBetaAct x +
    (-centeredSelectedObstructionActCoeff) * longCodeChar (q := 3) (-centeredSelectedObstructionBetaAct) x +
    centeredSelectedObstructionInCoeff * longCodeChar (q := 3) centeredSelectedObstructionBetaIn x +
    centeredSelectedObstructionInCoeff * longCodeChar (q := 3) (-centeredSelectedObstructionBetaIn) x

lemma centeredSelectedObstruction_formulaC
    (x : LongCodePoint 3 2) :
    ((centeredSelectedObstruction x : ℝ) : ℂ) =
      (1 / 3 : ℂ) + centeredSelectedObstructionError x := by
  have h0_not_mem :
      (0 : LongCodePoint 3 2) ∉
        insert centeredSelectedObstructionBetaAct
          (insert (-centeredSelectedObstructionBetaAct)
            (insert centeredSelectedObstructionBetaIn
              ({ -centeredSelectedObstructionBetaIn } : Finset (LongCodePoint 3 2)))) := by
    native_decide
  have hAct_not_mem :
      centeredSelectedObstructionBetaAct ∉
        insert (-centeredSelectedObstructionBetaAct)
          (insert centeredSelectedObstructionBetaIn
            ({ -centeredSelectedObstructionBetaIn } : Finset (LongCodePoint 3 2))) := by
    native_decide
  have hNegAct_not_mem :
      -centeredSelectedObstructionBetaAct ∉
        insert centeredSelectedObstructionBetaIn
          ({ -centeredSelectedObstructionBetaIn } : Finset (LongCodePoint 3 2)) := by
    native_decide
  have hIn_not_mem :
      centeredSelectedObstructionBetaIn ∉ ({ -centeredSelectedObstructionBetaIn } :
        Finset (LongCodePoint 3 2)) := by
    native_decide
  calc
    ((centeredSelectedObstruction x : ℝ) : ℂ) =
      longCodeSparseBasisSumC
        (q := 3) (R := 2)
        centeredSelectedObstructionSupport
        centeredSelectedObstructionCoeff
        x := by
          symm
          exact longCodeSparseBasisSumC_eq_ofReal
            (q := 3) (R := 2)
            centeredSelectedObstructionSupport
            centeredSelectedObstructionSupport_negClosed
            centeredSelectedObstructionCoeff
            centeredSelectedObstructionCoeff_conjSymmetric
            x
    _ =
      centeredSelectedObstructionCoeff 0 * longCodeChar (q := 3) 0 x +
        Finset.sum
          (insert centeredSelectedObstructionBetaAct
            (insert (-centeredSelectedObstructionBetaAct)
              (insert centeredSelectedObstructionBetaIn { -centeredSelectedObstructionBetaIn })))
          (fun β => centeredSelectedObstructionCoeff β * longCodeChar (q := 3) β x) := by
            unfold longCodeSparseBasisSumC centeredSelectedObstructionSupport
            rw [Finset.sum_insert h0_not_mem]
    _ =
      centeredSelectedObstructionCoeff 0 * longCodeChar (q := 3) 0 x +
        (centeredSelectedObstructionCoeff centeredSelectedObstructionBetaAct *
            longCodeChar (q := 3) centeredSelectedObstructionBetaAct x +
          Finset.sum
            (insert (-centeredSelectedObstructionBetaAct)
              (insert centeredSelectedObstructionBetaIn { -centeredSelectedObstructionBetaIn }))
            (fun β => centeredSelectedObstructionCoeff β * longCodeChar (q := 3) β x)) := by
          rw [Finset.sum_insert hAct_not_mem]
    _ =
      centeredSelectedObstructionCoeff 0 * longCodeChar (q := 3) 0 x +
          (centeredSelectedObstructionCoeff centeredSelectedObstructionBetaAct *
              longCodeChar (q := 3) centeredSelectedObstructionBetaAct x +
          (centeredSelectedObstructionCoeff (-centeredSelectedObstructionBetaAct) *
              longCodeChar (q := 3) (-centeredSelectedObstructionBetaAct) x +
            Finset.sum
              (insert centeredSelectedObstructionBetaIn { -centeredSelectedObstructionBetaIn })
              (fun β => centeredSelectedObstructionCoeff β * longCodeChar (q := 3) β x))) := by
          rw [Finset.sum_insert hNegAct_not_mem]
    _ =
      centeredSelectedObstructionCoeff 0 * longCodeChar (q := 3) 0 x +
        (centeredSelectedObstructionCoeff centeredSelectedObstructionBetaAct *
            longCodeChar (q := 3) centeredSelectedObstructionBetaAct x +
            (centeredSelectedObstructionCoeff (-centeredSelectedObstructionBetaAct) *
                longCodeChar (q := 3) (-centeredSelectedObstructionBetaAct) x +
            (centeredSelectedObstructionCoeff centeredSelectedObstructionBetaIn *
                longCodeChar (q := 3) centeredSelectedObstructionBetaIn x +
              Finset.sum
                ({ -centeredSelectedObstructionBetaIn } : Finset (LongCodePoint 3 2))
                (fun β => centeredSelectedObstructionCoeff β * longCodeChar (q := 3) β x)))) := by
          rw [Finset.sum_insert hIn_not_mem]
    _ =
      (1 / 3 : ℂ) + centeredSelectedObstructionError x := by
          rw [Finset.sum_singleton]
          simp [centeredSelectedObstructionError, centeredSelectedObstructionCoeff_zero,
            centeredSelectedObstructionCoeff_betaAct, centeredSelectedObstructionCoeff_negBetaAct,
            centeredSelectedObstructionCoeff_betaIn, centeredSelectedObstructionCoeff_negBetaIn,
            longCodeChar]
          ring

lemma centeredSelectedObstruction_formula
    (x : LongCodePoint 3 2) :
    centeredSelectedObstruction x =
      (1 / 3 : ℝ) + (centeredSelectedObstructionError x).re := by
  have hre := congrArg Complex.re (centeredSelectedObstruction_formulaC x)
  simpa [centeredSelectedObstructionError, Complex.add_re] using hre

lemma centeredSelectedObstructionError_abs_le
    (x : LongCodePoint 3 2) :
    Complex.abs (centeredSelectedObstructionError x) ≤ 1 / 6 := by
  let z1 := centeredSelectedObstructionActCoeff *
    longCodeChar (q := 3) centeredSelectedObstructionBetaAct x
  let z2 := (-centeredSelectedObstructionActCoeff) *
    longCodeChar (q := 3) (-centeredSelectedObstructionBetaAct) x
  let z3 := centeredSelectedObstructionInCoeff *
    longCodeChar (q := 3) centeredSelectedObstructionBetaIn x
  let z4 := centeredSelectedObstructionInCoeff *
    longCodeChar (q := 3) (-centeredSelectedObstructionBetaIn) x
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
  have hz1 : Complex.abs z1 = 1 / 10000 := by
    calc
      Complex.abs z1 =
          Complex.abs centeredSelectedObstructionActCoeff *
            Complex.abs (longCodeChar (q := 3) centeredSelectedObstructionBetaAct x) := by
              simp [z1]
      _ = 1 / 10000 := by
              rw [centeredSelectedObstructionActCoeff_abs, longCodeChar_abs_eq_one]
              norm_num
  have hz2 : Complex.abs z2 = 1 / 10000 := by
    calc
      Complex.abs z2 =
          Complex.abs (-centeredSelectedObstructionActCoeff) *
            Complex.abs (longCodeChar (q := 3) (-centeredSelectedObstructionBetaAct) x) := by
              simp [z2]
      _ = 1 / 10000 := by
              have hnegabs : Complex.abs (-centeredSelectedObstructionActCoeff) = 1 / 10000 := by
                simpa using centeredSelectedObstructionActCoeff_abs
              rw [hnegabs, longCodeChar_abs_eq_one (q := 3) (-centeredSelectedObstructionBetaAct) x]
              norm_num
  have hz3 : Complex.abs z3 = 1 / 24 := by
    calc
      Complex.abs z3 =
          Complex.abs centeredSelectedObstructionInCoeff *
            Complex.abs (longCodeChar (q := 3) centeredSelectedObstructionBetaIn x) := by
              simp [z3]
      _ = 1 / 24 := by
              rw [centeredSelectedObstructionInCoeff_abs, longCodeChar_abs_eq_one]
              norm_num
  have hz4 : Complex.abs z4 = 1 / 24 := by
    calc
      Complex.abs z4 =
          Complex.abs centeredSelectedObstructionInCoeff *
            Complex.abs (longCodeChar (q := 3) (-centeredSelectedObstructionBetaIn) x) := by
              simp [z4]
      _ = 1 / 24 := by
              rw [centeredSelectedObstructionInCoeff_abs,
                longCodeChar_abs_eq_one (q := 3) (-centeredSelectedObstructionBetaIn) x]
              norm_num
  have hsum :
      Complex.abs (z1 + z2 + z3 + z4) ≤
        2 * (1 / 10000 : ℝ) + 2 * (1 / 24 : ℝ) := by
    rw [hz1, hz2, hz3, hz4] at h1234
    linarith
  have hEq :
      centeredSelectedObstructionError x = z1 + z2 + z3 + z4 := by
    simp [centeredSelectedObstructionError, z1, z2, z3, z4, add_assoc]
  rw [hEq]
  have hbound :
      2 * (1 / 10000 : ℝ) + 2 * (1 / 24 : ℝ) ≤ 1 / 6 := by
    norm_num
  exact hsum.trans hbound

lemma centeredSelectedObstruction_nonneg
    (x : LongCodePoint 3 2) :
    0 ≤ centeredSelectedObstruction x := by
  have hformula := centeredSelectedObstruction_formula x
  have hbound :
      |(centeredSelectedObstructionError x).re| ≤ 1 / 6 := by
    exact (abs_re_le_complexAbs _).trans (centeredSelectedObstructionError_abs_le x)
  have hlow : -(1 / 6 : ℝ) ≤ (centeredSelectedObstructionError x).re := (abs_le.mp hbound).1
  rw [hformula]
  linarith

lemma centeredSelectedObstruction_le_one
    (x : LongCodePoint 3 2) :
    centeredSelectedObstruction x ≤ 1 := by
  have hformula := centeredSelectedObstruction_formula x
  have hbound :
      |(centeredSelectedObstructionError x).re| ≤ 1 / 6 := by
    exact (abs_re_le_complexAbs _).trans (centeredSelectedObstructionError_abs_le x)
  have hhigh : (centeredSelectedObstructionError x).re ≤ 1 / 6 := (abs_le.mp hbound).2
  rw [hformula]
  linarith

lemma centeredSelectedObstruction_mean :
    longCodeMean centeredSelectedObstruction = (1 / 3 : ℝ) := by
  have h0 :
      (longCodeMean centeredSelectedObstruction : ℂ) = (1 / 3 : ℂ) := by
    have hmean := longCodeFourierCoeffReal_zero_eq_mean (q := 3) (R := 2) centeredSelectedObstruction
    rw [centeredSelectedObstructionFourierCoeff] at hmean
    simpa [centeredSelectedObstructionSupport, centeredSelectedObstructionCoeff_zero] using hmean.symm
  exact Complex.ofReal_injective (by simpa using h0)

lemma centeredSelectedObstruction_influence_zero :
    longCodeLowDegreeInfluence (q := 3) (R := 2) 1 centeredSelectedObstruction (0 : Fin 2) =
      2 * (1 / 10000 : ℝ) ^ (2 : ℕ) := by
  have hfilter :
      (Finset.univ.filter fun α : LongCodePoint 3 2 =>
        α (0 : Fin 2) ≠ 0 ∧ longCodeDegree (q := 3) α ≤ 1) =
      {centeredSelectedObstructionBetaAct, -centeredSelectedObstructionBetaAct} := by
    native_decide
  unfold longCodeLowDegreeInfluence
  rw [hfilter, Finset.sum_pair centeredSelectedObstructionBetaAct_ne_neg]
  rw [centeredSelectedObstructionFourierCoeff, ite_eq_left]
  rw [centeredSelectedObstructionFourierCoeff, ite_eq_left]
  · simp [centeredSelectedObstructionCoeff_betaAct,
      centeredSelectedObstructionCoeff_negBetaAct, centeredSelectedObstructionActCoeff, Complex.normSq, pow_two]
    norm_num
  · simp [centeredSelectedObstructionSupport]
  · simp [centeredSelectedObstructionSupport]

lemma centeredSelectedObstruction_influence_one :
    longCodeLowDegreeInfluence (q := 3) (R := 2) 1 centeredSelectedObstruction (1 : Fin 2) =
      2 * (1 / 24 : ℝ) ^ (2 : ℕ) := by
  have hfilter :
      (Finset.univ.filter fun α : LongCodePoint 3 2 =>
        α (1 : Fin 2) ≠ 0 ∧ longCodeDegree (q := 3) α ≤ 1) =
      {centeredSelectedObstructionBetaIn, -centeredSelectedObstructionBetaIn} := by
    native_decide
  unfold longCodeLowDegreeInfluence
  rw [hfilter, Finset.sum_pair centeredSelectedObstructionBetaIn_ne_neg]
  rw [centeredSelectedObstructionFourierCoeff, ite_eq_left]
  rw [centeredSelectedObstructionFourierCoeff, ite_eq_left]
  · simp [centeredSelectedObstructionCoeff_betaIn,
      centeredSelectedObstructionCoeff_negBetaIn, centeredSelectedObstructionInCoeff, Complex.normSq, pow_two]
    norm_num
  · simp [centeredSelectedObstructionSupport]
  · simp [centeredSelectedObstructionSupport]

lemma centeredSelectedObstruction_influence_le_quarter
    (j : Fin 2) :
    longCodeLowDegreeInfluence (q := 3) (R := 2) 1 centeredSelectedObstruction j ≤ (1 / 4 : ℝ) := by
  fin_cases j
  · have h := centeredSelectedObstruction_influence_zero
    exact h.le.trans (by norm_num : 2 * (1 / 10000 : ℝ) ^ (2 : ℕ) ≤ 1 / 4)
  · have h := centeredSelectedObstruction_influence_one
    exact h.le.trans (by norm_num : 2 * (1 / 24 : ℝ) ^ (2 : ℕ) ≤ 1 / 4)

def centeredSelectedObstructionI : Fin 2 := 0

def centeredSelectedObstructionX : LongCodePoint 3 2 := 0

def centeredSelectedObstructionYr :
    longCodePaperGaussianInactiveIndex 3 2 centeredSelectedObstructionI → ℝ := fun _ => 0

def centeredSelectedObstructionZ :
    Fin (longCodePaperGaussianDim 3 2) → ℝ :=
  longCodePaperGaussianSplitAssemble
    (q := 3) (R := 2) centeredSelectedObstructionI (fun _ => 0) centeredSelectedObstructionYr

lemma centeredSelectedObstruction_base :
    longCodePaperCoordinateBase
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
        centeredSelectedObstruction centeredSelectedObstructionX centeredSelectedObstructionZ
      =
    (1 / 3 : ℝ) + 2 * (mooPaperWolffEta 3) * (1 / 24 : ℝ) := by
  have hfilter :
      (Finset.univ.filter
        (fun β : LongCodePoint 3 2 =>
          β centeredSelectedObstructionI = 0 ∧ longCodeDegree (q := 3) β ≤ 1)) =
      {0, centeredSelectedObstructionBetaIn, -centeredSelectedObstructionBetaIn} := by
    native_decide
  have hdegIn : longCodeDegree (q := 3) centeredSelectedObstructionBetaIn = 1 := by
    native_decide
  have hdegNegIn : longCodeDegree (q := 3) (-centeredSelectedObstructionBetaIn) = 1 := by
    native_decide
  have hprod_zero :
      Finset.prod
          (Finset.univ.filter (fun j : Fin 2 => centeredSelectedObstructionI.1 < j.1))
          (fun j => longCodePaperDiscreteFactor (q := 3) (R := 2) (0 : LongCodePoint 3 2) j
            centeredSelectedObstructionX) =
        (1 : ℂ) := by
    simp [centeredSelectedObstructionI, longCodePaperDiscreteFactor]
  have hprod_betaIn :
      Finset.prod
          (Finset.univ.filter (fun j : Fin 2 => centeredSelectedObstructionI.1 < j.1))
          (fun j => longCodePaperDiscreteFactor (q := 3) (R := 2)
            centeredSelectedObstructionBetaIn j centeredSelectedObstructionX) =
        (1 : ℂ) := by
    simp [centeredSelectedObstructionI, centeredSelectedObstructionX, longCodePaperDiscreteFactor,
      centeredSelectedObstructionBetaIn]
  have hprod_negBetaIn :
      Finset.prod
          (Finset.univ.filter (fun j : Fin 2 => centeredSelectedObstructionI.1 < j.1))
          (fun j => longCodePaperDiscreteFactor (q := 3) (R := 2)
            (-centeredSelectedObstructionBetaIn) j centeredSelectedObstructionX) =
        (1 : ℂ) := by
    simp [centeredSelectedObstructionI, centeredSelectedObstructionX, longCodePaperDiscreteFactor,
      centeredSelectedObstructionBetaIn]
  have hmem0 : (0 : LongCodePoint 3 2) ∈ centeredSelectedObstructionSupport := by
    simp [centeredSelectedObstructionSupport]
  have hmemIn : centeredSelectedObstructionBetaIn ∈ centeredSelectedObstructionSupport := by
    simp [centeredSelectedObstructionSupport]
  have hmemNegIn : -centeredSelectedObstructionBetaIn ∈ centeredSelectedObstructionSupport := by
    simp [centeredSelectedObstructionSupport]
  have hdeg0 : longCodeDegree (q := 3) (0 : LongCodePoint 3 2) = 0 := by
    native_decide
  unfold longCodePaperCoordinateBase
  unfold longCodePaperCoordinateBaseC
  rw [hfilter]
  rw [Finset.sum_insert (by native_decide :
    (0 : LongCodePoint 3 2) ∉
      insert centeredSelectedObstructionBetaIn ({-centeredSelectedObstructionBetaIn} :
        Finset (LongCodePoint 3 2)))]
  rw [Finset.sum_insert (by native_decide :
    centeredSelectedObstructionBetaIn ∉ ({-centeredSelectedObstructionBetaIn} :
      Finset (LongCodePoint 3 2)))]
  rw [Finset.sum_singleton]
  rw [centeredSelectedObstructionFourierCoeff, ite_eq_left hmem0]
  rw [centeredSelectedObstructionFourierCoeff, ite_eq_left hmemIn]
  rw [centeredSelectedObstructionFourierCoeff, ite_eq_left hmemNegIn]
  rw [hprod_zero, hprod_betaIn, hprod_negBetaIn]
  simp [centeredSelectedObstructionCoeff_zero, centeredSelectedObstructionCoeff_betaIn,
    centeredSelectedObstructionCoeff_negBetaIn, centeredSelectedObstructionInCoeff, centeredSelectedObstructionI,
    hdeg0, hdegIn, hdegNegIn, one_sub_mooPaperWolffGamma]
  ring_nf

lemma centeredSelectedObstruction_baseAbsDeviation :
    longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
        centeredSelectedObstruction centeredSelectedObstructionX centeredSelectedObstructionYr
      =
    2 * (mooPaperWolffEta 3) * (1 / 24 : ℝ) := by
  unfold longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
  have hbase :
      longCodePaperCoordinateBase
          (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
          centeredSelectedObstruction centeredSelectedObstructionX
          (longCodePaperGaussianSplitAssemble
            (q := 3) (R := 2) centeredSelectedObstructionI (fun _ => 0) centeredSelectedObstructionYr)
        =
      (1 / 3 : ℝ) + 2 * (mooPaperWolffEta 3) * (1 / 24 : ℝ) := by
    simpa [centeredSelectedObstructionZ] using centeredSelectedObstruction_base
  rw [hbase]
  have heta_nonneg : 0 ≤ mooPaperWolffEta 3 := le_of_lt (mooPaperWolffEta_pos 3)
  simp [heta_nonneg]

lemma centeredSelectedObstructionGaussianLabelCoeffC_label1 :
    longCodePaperCoordinateGaussianLabelCoeffC
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
        centeredSelectedObstruction centeredSelectedObstructionLabel1
        centeredSelectedObstructionX centeredSelectedObstructionZ
      =
    ((mooPaperWolffEta 3 * (1 / 10000 : ℝ) : ℝ) : ℂ) * Complex.I := by
  have hgamma_eta : ((1 : ℂ) - (mooPaperWolffGamma 3 : ℂ)) = (mooPaperWolffEta 3 : ℂ) := by
    exact_mod_cast one_sub_mooPaperWolffGamma 3
  have hfilter :
      (Finset.univ.filter
        (fun β : LongCodePoint 3 2 =>
          β centeredSelectedObstructionI = centeredSelectedObstructionLabel1.1 ∧
            longCodeDegree (q := 3) β ≤ 1)) =
      {centeredSelectedObstructionBetaAct} := by
    native_decide
  have hdeg : longCodeDegree (q := 3) centeredSelectedObstructionBetaAct = 1 := by
    native_decide
  have hmem : centeredSelectedObstructionBetaAct ∈ centeredSelectedObstructionSupport := by
    simp [centeredSelectedObstructionSupport]
  have hprod_left :
      ∏ j with ↑j < ↑centeredSelectedObstructionI,
          longCodePaperGaussianFactor (q := 3) (R := 2)
            centeredSelectedObstructionBetaAct j centeredSelectedObstructionZ = 1 := by
    simp [centeredSelectedObstructionI]
  have hprod_right :
      ∏ j with ↑centeredSelectedObstructionI < ↑j,
          longCodePaperDiscreteFactor (q := 3) (R := 2)
            centeredSelectedObstructionBetaAct j centeredSelectedObstructionX = 1 := by
    simp [centeredSelectedObstructionI, centeredSelectedObstructionX, centeredSelectedObstructionBetaAct,
      longCodePaperDiscreteFactor]
  unfold longCodePaperCoordinateGaussianLabelCoeffC
  rw [hfilter, Finset.sum_singleton]
  unfold longCodePaperCoordinateRestCoeffC
  rw [centeredSelectedObstructionFourierCoeff, ite_eq_left hmem]
  have hcoeff :
      centeredSelectedObstructionCoeff centeredSelectedObstructionBetaAct = centeredSelectedObstructionActCoeff := by
    simpa using centeredSelectedObstructionCoeff_betaAct
  rw [hdeg, hcoeff]
  simp [hprod_left, hprod_right]
  rw [hgamma_eta]
  simp [centeredSelectedObstructionActCoeff]
  ring

lemma centeredSelectedObstructionGaussianLabelCoeffC_labelNeg :
    longCodePaperCoordinateGaussianLabelCoeffC
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
        centeredSelectedObstruction centeredSelectedObstructionLabelNeg
        centeredSelectedObstructionX centeredSelectedObstructionZ
      =
    -(((mooPaperWolffEta 3 * (1 / 10000 : ℝ) : ℝ) : ℂ) * Complex.I) := by
  have hgamma_eta : ((1 : ℂ) - (mooPaperWolffGamma 3 : ℂ)) = (mooPaperWolffEta 3 : ℂ) := by
    exact_mod_cast one_sub_mooPaperWolffGamma 3
  have hfilter :
      (Finset.univ.filter
        (fun β : LongCodePoint 3 2 =>
          β centeredSelectedObstructionI = centeredSelectedObstructionLabelNeg.1 ∧
            longCodeDegree (q := 3) β ≤ 1)) =
      {-centeredSelectedObstructionBetaAct} := by
    native_decide
  have hdeg : longCodeDegree (q := 3) (-centeredSelectedObstructionBetaAct) = 1 := by
    native_decide
  have hmem : -centeredSelectedObstructionBetaAct ∈ centeredSelectedObstructionSupport := by
    simp [centeredSelectedObstructionSupport]
  have hprod_left :
      ∏ j with ↑j < ↑centeredSelectedObstructionI,
          longCodePaperGaussianFactor (q := 3) (R := 2)
            (-centeredSelectedObstructionBetaAct) j centeredSelectedObstructionZ = 1 := by
    simp [centeredSelectedObstructionI]
  have hprod_right :
      ∏ j with ↑centeredSelectedObstructionI < ↑j,
          longCodePaperDiscreteFactor (q := 3) (R := 2)
            (-centeredSelectedObstructionBetaAct) j centeredSelectedObstructionX = 1 := by
    simp [centeredSelectedObstructionI, centeredSelectedObstructionX, centeredSelectedObstructionBetaAct,
      longCodePaperDiscreteFactor]
  unfold longCodePaperCoordinateGaussianLabelCoeffC
  rw [hfilter, Finset.sum_singleton]
  unfold longCodePaperCoordinateRestCoeffC
  rw [centeredSelectedObstructionFourierCoeff, ite_eq_left hmem]
  have hcoeff :
      centeredSelectedObstructionCoeff (-centeredSelectedObstructionBetaAct) =
        -centeredSelectedObstructionActCoeff := by
    simpa using centeredSelectedObstructionCoeff_negBetaAct
  rw [hdeg, hcoeff]
  simp [hprod_left, hprod_right]
  rw [hgamma_eta]
  simp [centeredSelectedObstructionActCoeff]
  ring

lemma centeredSelectedObstructionGaussianLabelCoeff_eq_zero
    (a : LongCodePaperGaussianLabel 3) :
    longCodePaperCoordinateGaussianLabelCoeff
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
        centeredSelectedObstruction a centeredSelectedObstructionX centeredSelectedObstructionZ
      =
    0 := by
  rcases centeredSelectedObstructionLabel_cases a with rfl | rfl
  · have hC :
        longCodePaperCoordinateGaussianLabelCoeffC
            (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
            centeredSelectedObstruction centeredSelectedObstructionLabel1 centeredSelectedObstructionX
            centeredSelectedObstructionZ
          =
        ((mooPaperWolffEta 3 * (1 / 10000 : ℝ) : ℝ) : ℂ) * Complex.I := by
      simpa [centeredSelectedObstructionZ] using centeredSelectedObstructionGaussianLabelCoeffC_label1
    simp [longCodePaperCoordinateGaussianLabelCoeff, hC]
  · have hC :
        longCodePaperCoordinateGaussianLabelCoeffC
            (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
            centeredSelectedObstruction centeredSelectedObstructionLabelNeg centeredSelectedObstructionX
            centeredSelectedObstructionZ
          =
        -(((mooPaperWolffEta 3 * (1 / 10000 : ℝ) : ℝ) : ℂ) * Complex.I) := by
      simpa [centeredSelectedObstructionZ] using centeredSelectedObstructionGaussianLabelCoeffC_labelNeg
    simp [longCodePaperCoordinateGaussianLabelCoeff, hC]

lemma centeredSelectedObstruction_activeLabelImSqMass :
    longCodePaperCoordinateActiveLabelImSqMass
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
        centeredSelectedObstruction centeredSelectedObstructionX centeredSelectedObstructionZ
      =
    2 * (mooPaperWolffEta 3 * (1 / 10000 : ℝ)) ^ (2 : ℕ) := by
  have huniv :
      (Finset.univ : Finset (LongCodePaperGaussianLabel 3)) =
      {centeredSelectedObstructionLabel1, centeredSelectedObstructionLabelNeg} := by
    native_decide
  unfold longCodePaperCoordinateActiveLabelImSqMass
  rw [huniv, Finset.sum_pair centeredSelectedObstructionLabel1_ne_labelNeg]
  rw [centeredSelectedObstructionGaussianLabelCoeffC_label1,
    centeredSelectedObstructionGaussianLabelCoeffC_labelNeg]
  simp [pow_two]
  ring

lemma centeredSelectedObstruction_labelImWeightedIntegrand_pos :
    0 <
      longCodePaperCoordinateInactiveBaseAbsDeviationLabelImWeightedIntegrand
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
        centeredSelectedObstruction centeredSelectedObstructionX centeredSelectedObstructionYr := by
  have hmain :
      longCodePaperCoordinateInactiveBaseAbsDeviationLabelImWeightedIntegrand
          (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
          centeredSelectedObstruction centeredSelectedObstructionX centeredSelectedObstructionYr
        =
      2 * mooPaperWolffEta 3 * (1 / 24 : ℝ) *
        (2 * (mooPaperWolffEta 3 * (1 / 10000 : ℝ)) ^ (2 : ℕ)) := by
    unfold longCodePaperCoordinateInactiveBaseAbsDeviationLabelImWeightedIntegrand
    have hmass :
        longCodePaperCoordinateActiveLabelImSqMass
            (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
            centeredSelectedObstruction centeredSelectedObstructionX
            (longCodePaperGaussianSplitAssemble
              (q := 3) (R := 2) centeredSelectedObstructionI (fun _ => 0) centeredSelectedObstructionYr)
          =
        2 * (mooPaperWolffEta 3 * (1 / 10000 : ℝ)) ^ (2 : ℕ) := by
      simpa [centeredSelectedObstructionZ] using centeredSelectedObstruction_activeLabelImSqMass
    change
      longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
          (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
          centeredSelectedObstruction centeredSelectedObstructionX centeredSelectedObstructionYr *
        longCodePaperCoordinateActiveLabelImSqMass
          (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
          centeredSelectedObstruction centeredSelectedObstructionX
          (longCodePaperGaussianSplitAssemble
            (q := 3) (R := 2) centeredSelectedObstructionI (fun _ => 0) centeredSelectedObstructionYr)
      =
      2 * mooPaperWolffEta 3 * (1 / 24 : ℝ) *
        (2 * (mooPaperWolffEta 3 * (1 / 10000 : ℝ)) ^ (2 : ℕ))
    rw [centeredSelectedObstruction_baseAbsDeviation, hmass]
  rw [hmain]
  positivity [mooPaperWolffEta_pos 3]

lemma centeredSelectedObstruction_labelRealWeightedIntegrand_eq_zero :
    longCodePaperCoordinateInactiveBaseAbsDeviationLabelRealWeightedIntegrand
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
        centeredSelectedObstruction centeredSelectedObstructionX centeredSelectedObstructionYr
      =
    0 := by
  unfold longCodePaperCoordinateInactiveBaseAbsDeviationLabelRealWeightedIntegrand
  have hsum :
      ∑ a : LongCodePaperGaussianLabel 3,
        (longCodePaperCoordinateGaussianLabelCoeff
          (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
          centeredSelectedObstruction a centeredSelectedObstructionX centeredSelectedObstructionZ) ^ (2 : ℕ)
        =
      0 := by
    refine Finset.sum_eq_zero ?_
    intro a ha
    rw [centeredSelectedObstructionGaussianLabelCoeff_eq_zero]
    simp
  have hsum' :
      ∑ a : LongCodePaperGaussianLabel 3,
        (longCodePaperCoordinateGaussianLabelCoeff
          (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
          centeredSelectedObstruction a centeredSelectedObstructionX
          (longCodePaperGaussianSplitAssemble
            (q := 3) (R := 2) centeredSelectedObstructionI (fun _ => 0) centeredSelectedObstructionYr)) ^ (2 : ℕ)
        =
      0 := by
    simpa [centeredSelectedObstructionZ] using hsum
  change
    longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
        centeredSelectedObstruction centeredSelectedObstructionX centeredSelectedObstructionYr *
      (∑ a : LongCodePaperGaussianLabel 3,
        (longCodePaperCoordinateGaussianLabelCoeff
          (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
          centeredSelectedObstruction a centeredSelectedObstructionX
          (longCodePaperGaussianSplitAssemble
            (q := 3) (R := 2) centeredSelectedObstructionI (fun _ => 0) centeredSelectedObstructionYr)) ^ (2 : ℕ))
      = 0
  rw [hsum']
  ring

lemma centeredSelectedObstruction_gaussianPolyAbsDeviationCubeIntegrand_eq_const
    (ya : LongCodePaperGaussianLabel 3 → ℝ) :
    longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
        centeredSelectedObstruction centeredSelectedObstructionX
        (longCodePaperGaussianSplitAssemble
          (q := 3) (R := 2) centeredSelectedObstructionI ya centeredSelectedObstructionYr)
      =
    longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
        centeredSelectedObstruction centeredSelectedObstructionX centeredSelectedObstructionYr := by
  have hsum :
      ∑ a : LongCodePaperGaussianLabel 3,
        longCodePaperCoordinateGaussianLabelCoeff
          (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
          centeredSelectedObstruction a centeredSelectedObstructionX centeredSelectedObstructionZ * ya a
        =
      0 := by
    refine Finset.sum_eq_zero ?_
    intro a ha
    rw [centeredSelectedObstructionGaussianLabelCoeff_eq_zero]
    simp
  have hpoint :=
    longCodePaperCoordinateGaussianPointwise_splitAssemble_eq
      (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI centeredSelectedObstruction
      (fun t => |t - 1 / (3 : ℝ)| ^ (3 : ℕ))
      centeredSelectedObstructionX ya centeredSelectedObstructionYr
  have hsum' :
      ∑ a : LongCodePaperGaussianLabel 3,
        longCodePaperCoordinateGaussianLabelCoeff
          (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
          centeredSelectedObstruction a centeredSelectedObstructionX
          (longCodePaperGaussianSplitAssemble
            (q := 3) (R := 2) centeredSelectedObstructionI (fun _ => 0) centeredSelectedObstructionYr) * ya a
        =
      0 := by
    simpa [centeredSelectedObstructionZ] using hsum
  rw [hsum'] at hpoint
  simpa [longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand,
    longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand,
    longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand] using hpoint

lemma centeredSelectedObstruction_centeredIncrement_eq_zero :
    longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
        centeredSelectedObstruction centeredSelectedObstructionX centeredSelectedObstructionYr
      =
    0 := by
  unfold longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
  have hconst :
      (fun ya : LongCodePaperGaussianLabel 3 → ℝ =>
        longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
          (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
          centeredSelectedObstruction centeredSelectedObstructionX
          (longCodePaperGaussianSplitAssemble
            (q := 3) (R := 2) centeredSelectedObstructionI ya centeredSelectedObstructionYr))
        =
      fun _ : LongCodePaperGaussianLabel 3 → ℝ =>
        longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
          (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
          centeredSelectedObstruction centeredSelectedObstructionX centeredSelectedObstructionYr := by
    funext ya
    exact centeredSelectedObstruction_gaussianPolyAbsDeviationCubeIntegrand_eq_const ya
  rw [hconst]
  simp

lemma centeredSelectedObstruction_base_zeroActive
    (yr : longCodePaperGaussianInactiveIndex 3 2 centeredSelectedObstructionI → ℝ) :
    longCodePaperCoordinateBase
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
        centeredSelectedObstruction centeredSelectedObstructionX
        (longCodePaperGaussianSplitAssemble
          (q := 3) (R := 2) centeredSelectedObstructionI (fun _ => 0) yr)
      =
    (1 / 3 : ℝ) + 2 * (mooPaperWolffEta 3) * (1 / 24 : ℝ) := by
  have hfilter :
      (Finset.univ.filter
        (fun β : LongCodePoint 3 2 =>
          β centeredSelectedObstructionI = 0 ∧ longCodeDegree (q := 3) β ≤ 1)) =
      {0, centeredSelectedObstructionBetaIn, -centeredSelectedObstructionBetaIn} := by
    native_decide
  have hdegIn : longCodeDegree (q := 3) centeredSelectedObstructionBetaIn = 1 := by
    native_decide
  have hdegNegIn : longCodeDegree (q := 3) (-centeredSelectedObstructionBetaIn) = 1 := by
    native_decide
  have hprod_zero :
      Finset.prod
          (Finset.univ.filter (fun j : Fin 2 => centeredSelectedObstructionI.1 < j.1))
          (fun j => longCodePaperDiscreteFactor (q := 3) (R := 2) (0 : LongCodePoint 3 2) j
            centeredSelectedObstructionX) =
        (1 : ℂ) := by
    simp [centeredSelectedObstructionI, longCodePaperDiscreteFactor]
  have hprod_betaIn :
      Finset.prod
          (Finset.univ.filter (fun j : Fin 2 => centeredSelectedObstructionI.1 < j.1))
          (fun j => longCodePaperDiscreteFactor (q := 3) (R := 2)
            centeredSelectedObstructionBetaIn j centeredSelectedObstructionX) =
        (1 : ℂ) := by
    simp [centeredSelectedObstructionI, centeredSelectedObstructionX, longCodePaperDiscreteFactor,
      centeredSelectedObstructionBetaIn]
  have hprod_negBetaIn :
      Finset.prod
          (Finset.univ.filter (fun j : Fin 2 => centeredSelectedObstructionI.1 < j.1))
          (fun j => longCodePaperDiscreteFactor (q := 3) (R := 2)
            (-centeredSelectedObstructionBetaIn) j centeredSelectedObstructionX) =
        (1 : ℂ) := by
    simp [centeredSelectedObstructionI, centeredSelectedObstructionX, longCodePaperDiscreteFactor,
      centeredSelectedObstructionBetaIn]
  have hmem0 : (0 : LongCodePoint 3 2) ∈ centeredSelectedObstructionSupport := by
    simp [centeredSelectedObstructionSupport]
  have hmemIn : centeredSelectedObstructionBetaIn ∈ centeredSelectedObstructionSupport := by
    simp [centeredSelectedObstructionSupport]
  have hmemNegIn : -centeredSelectedObstructionBetaIn ∈ centeredSelectedObstructionSupport := by
    simp [centeredSelectedObstructionSupport]
  have hdeg0 : longCodeDegree (q := 3) (0 : LongCodePoint 3 2) = 0 := by
    native_decide
  unfold longCodePaperCoordinateBase
  unfold longCodePaperCoordinateBaseC
  rw [hfilter]
  rw [Finset.sum_insert (by native_decide :
    (0 : LongCodePoint 3 2) ∉
      insert centeredSelectedObstructionBetaIn ({-centeredSelectedObstructionBetaIn} :
        Finset (LongCodePoint 3 2)))]
  rw [Finset.sum_insert (by native_decide :
    centeredSelectedObstructionBetaIn ∉ ({-centeredSelectedObstructionBetaIn} :
      Finset (LongCodePoint 3 2)))]
  rw [Finset.sum_singleton]
  rw [centeredSelectedObstructionFourierCoeff, ite_eq_left hmem0]
  rw [centeredSelectedObstructionFourierCoeff, ite_eq_left hmemIn]
  rw [centeredSelectedObstructionFourierCoeff, ite_eq_left hmemNegIn]
  rw [hprod_zero, hprod_betaIn, hprod_negBetaIn]
  simp [centeredSelectedObstructionCoeff_zero, centeredSelectedObstructionCoeff_betaIn,
    centeredSelectedObstructionCoeff_negBetaIn, centeredSelectedObstructionInCoeff, centeredSelectedObstructionI,
    hdeg0, hdegIn, hdegNegIn, one_sub_mooPaperWolffGamma]
  ring_nf

lemma centeredSelectedObstruction_baseAbsDeviation_zeroActive
    (yr : longCodePaperGaussianInactiveIndex 3 2 centeredSelectedObstructionI → ℝ) :
    longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
        centeredSelectedObstruction centeredSelectedObstructionX yr
      =
    2 * (mooPaperWolffEta 3) * (1 / 24 : ℝ) := by
  unfold longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
  have hbase :
      longCodePaperCoordinateBase
          (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
          centeredSelectedObstruction centeredSelectedObstructionX
          (longCodePaperGaussianSplitAssemble
            (q := 3) (R := 2) centeredSelectedObstructionI (fun _ => 0) yr)
        =
      (1 / 3 : ℝ) + 2 * (mooPaperWolffEta 3) * (1 / 24 : ℝ) := by
    exact centeredSelectedObstruction_base_zeroActive yr
  rw [hbase]
  have heta_nonneg : 0 ≤ mooPaperWolffEta 3 := le_of_lt (mooPaperWolffEta_pos 3)
  simp [heta_nonneg]

lemma centeredSelectedObstructionGaussianLabelCoeffC_label1_zeroActive
    (x : LongCodePoint 3 2)
    (yr : longCodePaperGaussianInactiveIndex 3 2 centeredSelectedObstructionI → ℝ) :
    longCodePaperCoordinateGaussianLabelCoeffC
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
        centeredSelectedObstruction centeredSelectedObstructionLabel1
        x
        (longCodePaperGaussianSplitAssemble
          (q := 3) (R := 2) centeredSelectedObstructionI (fun _ => 0) yr)
      =
    ((mooPaperWolffEta 3 * (1 / 10000 : ℝ) : ℝ) : ℂ) * Complex.I := by
  have hgamma_eta : ((1 : ℂ) - (mooPaperWolffGamma 3 : ℂ)) = (mooPaperWolffEta 3 : ℂ) := by
    exact_mod_cast one_sub_mooPaperWolffGamma 3
  have hfilter :
      (Finset.univ.filter
        (fun β : LongCodePoint 3 2 =>
          β centeredSelectedObstructionI = centeredSelectedObstructionLabel1.1 ∧
            longCodeDegree (q := 3) β ≤ 1)) =
      {centeredSelectedObstructionBetaAct} := by
    native_decide
  have hdeg : longCodeDegree (q := 3) centeredSelectedObstructionBetaAct = 1 := by
    native_decide
  have hmem : centeredSelectedObstructionBetaAct ∈ centeredSelectedObstructionSupport := by
    simp [centeredSelectedObstructionSupport]
  have hprod_left :
      ∏ j with ↑j < ↑centeredSelectedObstructionI,
          longCodePaperGaussianFactor (q := 3) (R := 2)
            centeredSelectedObstructionBetaAct j
            (longCodePaperGaussianSplitAssemble
              (q := 3) (R := 2) centeredSelectedObstructionI (fun _ => 0) yr) = 1 := by
    simp [centeredSelectedObstructionI]
  have hprod_right :
      ∏ j with ↑centeredSelectedObstructionI < ↑j,
          longCodePaperDiscreteFactor (q := 3) (R := 2) centeredSelectedObstructionBetaAct j x = 1 := by
    have hbeta1 : centeredSelectedObstructionBetaAct (1 : Fin 2) = 0 := by
      native_decide
    have hfilter_right :
        (Finset.univ.filter (fun j : Fin 2 => ↑centeredSelectedObstructionI < ↑j)) =
          ({(1 : Fin 2)} : Finset (Fin 2)) := by
      native_decide
    rw [hfilter_right, Finset.prod_singleton]
    simp [hbeta1, longCodePaperDiscreteFactor]
  unfold longCodePaperCoordinateGaussianLabelCoeffC
  rw [hfilter, Finset.sum_singleton]
  unfold longCodePaperCoordinateRestCoeffC
  rw [centeredSelectedObstructionFourierCoeff, ite_eq_left hmem]
  have hcoeff :
      centeredSelectedObstructionCoeff centeredSelectedObstructionBetaAct = centeredSelectedObstructionActCoeff := by
    simpa using centeredSelectedObstructionCoeff_betaAct
  rw [hdeg, hcoeff]
  simp [hprod_left, hprod_right]
  rw [hgamma_eta]
  simp [centeredSelectedObstructionActCoeff]
  ring

lemma centeredSelectedObstructionGaussianLabelCoeffC_labelNeg_zeroActive
    (x : LongCodePoint 3 2)
    (yr : longCodePaperGaussianInactiveIndex 3 2 centeredSelectedObstructionI → ℝ) :
    longCodePaperCoordinateGaussianLabelCoeffC
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
        centeredSelectedObstruction centeredSelectedObstructionLabelNeg
        x
        (longCodePaperGaussianSplitAssemble
          (q := 3) (R := 2) centeredSelectedObstructionI (fun _ => 0) yr)
      =
    -(((mooPaperWolffEta 3 * (1 / 10000 : ℝ) : ℝ) : ℂ) * Complex.I) := by
  have hgamma_eta : ((1 : ℂ) - (mooPaperWolffGamma 3 : ℂ)) = (mooPaperWolffEta 3 : ℂ) := by
    exact_mod_cast one_sub_mooPaperWolffGamma 3
  have hfilter :
      (Finset.univ.filter
        (fun β : LongCodePoint 3 2 =>
          β centeredSelectedObstructionI = centeredSelectedObstructionLabelNeg.1 ∧
            longCodeDegree (q := 3) β ≤ 1)) =
      {-centeredSelectedObstructionBetaAct} := by
    native_decide
  have hdeg : longCodeDegree (q := 3) (-centeredSelectedObstructionBetaAct) = 1 := by
    native_decide
  have hmem : -centeredSelectedObstructionBetaAct ∈ centeredSelectedObstructionSupport := by
    simp [centeredSelectedObstructionSupport]
  have hprod_left :
      ∏ j with ↑j < ↑centeredSelectedObstructionI,
          longCodePaperGaussianFactor (q := 3) (R := 2)
            (-centeredSelectedObstructionBetaAct) j
            (longCodePaperGaussianSplitAssemble
              (q := 3) (R := 2) centeredSelectedObstructionI (fun _ => 0) yr) = 1 := by
    simp [centeredSelectedObstructionI]
  have hprod_right :
      ∏ j with ↑centeredSelectedObstructionI < ↑j,
          longCodePaperDiscreteFactor (q := 3) (R := 2) (-centeredSelectedObstructionBetaAct) j x = 1 := by
    have hbeta1 : (-centeredSelectedObstructionBetaAct) (1 : Fin 2) = 0 := by
      native_decide
    have hfilter_right :
        (Finset.univ.filter (fun j : Fin 2 => ↑centeredSelectedObstructionI < ↑j)) =
          ({(1 : Fin 2)} : Finset (Fin 2)) := by
      native_decide
    rw [hfilter_right, Finset.prod_singleton]
    simp [hbeta1, longCodePaperDiscreteFactor]
  unfold longCodePaperCoordinateGaussianLabelCoeffC
  rw [hfilter, Finset.sum_singleton]
  unfold longCodePaperCoordinateRestCoeffC
  rw [centeredSelectedObstructionFourierCoeff, ite_eq_left hmem]
  have hcoeff :
      centeredSelectedObstructionCoeff (-centeredSelectedObstructionBetaAct) =
        -centeredSelectedObstructionActCoeff := by
    simpa using centeredSelectedObstructionCoeff_negBetaAct
  rw [hdeg, hcoeff]
  simp [hprod_left, hprod_right]
  rw [hgamma_eta]
  simp [centeredSelectedObstructionActCoeff]
  ring

lemma centeredSelectedObstructionGaussianLabelCoeff_eq_zero_any
    (x : LongCodePoint 3 2)
    (a : LongCodePaperGaussianLabel 3)
    (ya : LongCodePaperGaussianLabel 3 → ℝ)
    (yr : longCodePaperGaussianInactiveIndex 3 2 centeredSelectedObstructionI → ℝ) :
    longCodePaperCoordinateGaussianLabelCoeff
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
        centeredSelectedObstruction a x
        (longCodePaperGaussianSplitAssemble
          (q := 3) (R := 2) centeredSelectedObstructionI ya yr)
      =
    0 := by
  rw [longCodePaperCoordinateGaussianLabelCoeff_splitAssemble_eq_zeroActive
    (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
    centeredSelectedObstruction a x ya yr]
  rcases centeredSelectedObstructionLabel_cases a with rfl | rfl
  · have hC :
        longCodePaperCoordinateGaussianLabelCoeffC
            (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
            centeredSelectedObstruction centeredSelectedObstructionLabel1 x
            (longCodePaperGaussianSplitAssemble
              (q := 3) (R := 2) centeredSelectedObstructionI (fun _ => 0) yr)
          =
        ((mooPaperWolffEta 3 * (1 / 10000 : ℝ) : ℝ) : ℂ) * Complex.I := by
      exact centeredSelectedObstructionGaussianLabelCoeffC_label1_zeroActive x yr
    simp [longCodePaperCoordinateGaussianLabelCoeff, hC]
  · have hC :
        longCodePaperCoordinateGaussianLabelCoeffC
            (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
            centeredSelectedObstruction centeredSelectedObstructionLabelNeg x
            (longCodePaperGaussianSplitAssemble
              (q := 3) (R := 2) centeredSelectedObstructionI (fun _ => 0) yr)
          =
        -(((mooPaperWolffEta 3 * (1 / 10000 : ℝ) : ℝ) : ℂ) * Complex.I) := by
      exact centeredSelectedObstructionGaussianLabelCoeffC_labelNeg_zeroActive x yr
    simp [longCodePaperCoordinateGaussianLabelCoeff, hC]

lemma centeredSelectedObstruction_activeLabelImSqMass_zeroActive
    (yr : longCodePaperGaussianInactiveIndex 3 2 centeredSelectedObstructionI → ℝ) :
    longCodePaperCoordinateActiveLabelImSqMass
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
        centeredSelectedObstruction centeredSelectedObstructionX
        (longCodePaperGaussianSplitAssemble
          (q := 3) (R := 2) centeredSelectedObstructionI (fun _ => 0) yr)
      =
    2 * (mooPaperWolffEta 3 * (1 / 10000 : ℝ)) ^ (2 : ℕ) := by
  have huniv :
      (Finset.univ : Finset (LongCodePaperGaussianLabel 3)) =
      {centeredSelectedObstructionLabel1, centeredSelectedObstructionLabelNeg} := by
    native_decide
  unfold longCodePaperCoordinateActiveLabelImSqMass
  rw [huniv, Finset.sum_pair centeredSelectedObstructionLabel1_ne_labelNeg]
  rw [centeredSelectedObstructionGaussianLabelCoeffC_label1_zeroActive,
    centeredSelectedObstructionGaussianLabelCoeffC_labelNeg_zeroActive]
  simp [pow_two]
  ring

lemma centeredSelectedObstruction_labelImWeightedIntegrand_eq_const
    (yr : longCodePaperGaussianInactiveIndex 3 2 centeredSelectedObstructionI → ℝ) :
    longCodePaperCoordinateInactiveBaseAbsDeviationLabelImWeightedIntegrand
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
        centeredSelectedObstruction centeredSelectedObstructionX yr
      =
    2 * mooPaperWolffEta 3 * (1 / 24 : ℝ) *
      (2 * (mooPaperWolffEta 3 * (1 / 10000 : ℝ)) ^ (2 : ℕ)) := by
  unfold longCodePaperCoordinateInactiveBaseAbsDeviationLabelImWeightedIntegrand
  change
    longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
        centeredSelectedObstruction centeredSelectedObstructionX yr *
      longCodePaperCoordinateActiveLabelImSqMass
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
        centeredSelectedObstruction centeredSelectedObstructionX
        (longCodePaperGaussianSplitAssemble
          (q := 3) (R := 2) centeredSelectedObstructionI (fun _ => 0) yr)
      =
    2 * mooPaperWolffEta 3 * (1 / 24 : ℝ) *
      (2 * (mooPaperWolffEta 3 * (1 / 10000 : ℝ)) ^ (2 : ℕ))
  rw [centeredSelectedObstruction_baseAbsDeviation_zeroActive,
    centeredSelectedObstruction_activeLabelImSqMass_zeroActive]

lemma centeredSelectedObstruction_gaussianPolyAbsDeviationCubeIntegrand_eq_const_any
    (x : LongCodePoint 3 2)
    (ya : LongCodePaperGaussianLabel 3 → ℝ)
    (yr : longCodePaperGaussianInactiveIndex 3 2 centeredSelectedObstructionI → ℝ) :
    longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
        centeredSelectedObstruction x
        (longCodePaperGaussianSplitAssemble
          (q := 3) (R := 2) centeredSelectedObstructionI ya yr)
      =
    longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
        centeredSelectedObstruction x yr := by
  have hsum0 :
      ∑ a : LongCodePaperGaussianLabel 3,
        longCodePaperCoordinateGaussianLabelCoeff
          (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
          centeredSelectedObstruction a x
          (longCodePaperGaussianSplitAssemble
            (q := 3) (R := 2) centeredSelectedObstructionI (fun _ => 0) yr) * ya a
        =
      0 := by
    refine Finset.sum_eq_zero ?_
    intro a ha
    rw [centeredSelectedObstructionGaussianLabelCoeff_eq_zero_any x a (fun _ => 0) yr]
    simp
  have hpoint :=
    longCodePaperCoordinateGaussianPointwise_splitAssemble_eq
      (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI centeredSelectedObstruction
      (fun t => |t - 1 / (3 : ℝ)| ^ (3 : ℕ))
      x ya yr
  rw [hsum0] at hpoint
  simpa [longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand,
    longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand,
    longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand] using hpoint

lemma centeredSelectedObstruction_centeredIncrement_eq_zero_any
    (x : LongCodePoint 3 2)
    (yr : longCodePaperGaussianInactiveIndex 3 2 centeredSelectedObstructionI → ℝ) :
    longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI centeredSelectedObstruction
        x yr
      =
    0 := by
  unfold longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementIntegrand
  have hconst :
      (fun ya : LongCodePaperGaussianLabel 3 → ℝ =>
        longCodePaperCoordinateGaussianPolyAbsDeviationCubeIntegrand
          (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
          centeredSelectedObstruction x
          (longCodePaperGaussianSplitAssemble
            (q := 3) (R := 2) centeredSelectedObstructionI ya yr))
        =
      fun _ : LongCodePaperGaussianLabel 3 → ℝ =>
        longCodePaperCoordinateInactiveBaseAbsDeviationCubeIntegrand
          (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
          centeredSelectedObstruction x yr := by
    funext ya
    exact centeredSelectedObstruction_gaussianPolyAbsDeviationCubeIntegrand_eq_const_any x ya yr
  rw [hconst]
  simp

lemma centeredSelectedObstruction_combinedIntegrand_nonneg
    (x : LongCodePoint 3 2)
    (yr : longCodePaperGaussianInactiveIndex 3 2 centeredSelectedObstructionI → ℝ) :
    0 ≤
      longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedIntegrand
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
        centeredSelectedObstruction x yr := by
  unfold
    longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedIntegrand
  have him :
      0 ≤
        longCodePaperCoordinateInactiveBaseAbsDeviationLabelImWeightedIntegrand
          (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
          centeredSelectedObstruction x yr := by
    unfold longCodePaperCoordinateInactiveBaseAbsDeviationLabelImWeightedIntegrand
    exact mul_nonneg
      (longCodePaperCoordinateInactiveBaseAbsDeviationIntegrand_nonneg
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
        centeredSelectedObstruction x yr)
      (longCodePaperCoordinateActiveLabelImSqMass_nonneg
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
        centeredSelectedObstruction x
        (longCodePaperGaussianSplitAssemble
          (q := 3) (R := 2) centeredSelectedObstructionI (fun _ => 0) yr))
  rw [centeredSelectedObstruction_centeredIncrement_eq_zero_any x yr]
  nlinarith

lemma centeredSelectedObstruction_combinedIntegrand_eq_const
    (yr : longCodePaperGaussianInactiveIndex 3 2 centeredSelectedObstructionI → ℝ) :
    longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedIntegrand
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
        centeredSelectedObstruction centeredSelectedObstructionX yr
      =
    3 *
      (2 * mooPaperWolffEta 3 * (1 / 24 : ℝ) *
        (2 * (mooPaperWolffEta 3 * (1 / 10000 : ℝ)) ^ (2 : ℕ))) := by
  unfold
    longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedIntegrand
  rw [centeredSelectedObstruction_centeredIncrement_eq_zero_any centeredSelectedObstructionX yr,
    centeredSelectedObstruction_labelImWeightedIntegrand_eq_const]
  ring

theorem
    not_MooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedBoundConcreteQLinkedLamSelectedAtWolffGamma_three :
    ¬
      MooUniformQaryPaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedBoundConcreteQLinkedLamSelectedAtWolffGamma
        3 := by
  intro hcombined
  let μr : Measure (longCodePaperGaussianInactiveIndex 3 2 centeredSelectedObstructionI → ℝ) :=
    Measure.pi (fun _ : longCodePaperGaussianInactiveIndex 3 2 centeredSelectedObstructionI =>
      gaussianReal 0 1)
  let F : LongCodePoint 3 2 → ℝ := fun x =>
    ∫ yr : longCodePaperGaussianInactiveIndex 3 2 centeredSelectedObstructionI → ℝ,
      longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedIntegrand
        (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
        centeredSelectedObstruction x yr ∂μr
  rcases hcombined 1 (by norm_num) 1 (1 / 4 : ℝ) (by norm_num) (by norm_num)
      (R := 2)
      centeredSelectedObstruction
      centeredSelectedObstruction_nonneg
      centeredSelectedObstruction_le_one
      centeredSelectedObstruction_mean
      centeredSelectedObstruction_influence_le_quarter
      centeredSelectedObstructionI with
    ⟨hcombined_int, hcombined_bound⟩
  have hF_nonneg : ∀ x : LongCodePoint 3 2, 0 ≤ F x := by
    intro x
    unfold F
    refine MeasureTheory.integral_nonneg ?_
    intro yr
    exact centeredSelectedObstruction_combinedIntegrand_nonneg x yr
  have hpoint :
      F centeredSelectedObstructionX =
        3 *
          (2 * mooPaperWolffEta 3 * (1 / 24 : ℝ) *
            (2 * (mooPaperWolffEta 3 * (1 / 10000 : ℝ)) ^ (2 : ℕ))) := by
    unfold F
    calc
      ∫ yr : longCodePaperGaussianInactiveIndex 3 2 centeredSelectedObstructionI → ℝ,
          longCodePaperCoordinateInactiveCenteredGaussianPolyAbsDeviationCubeIncrementPlusThreeMulLabelImWeightedIntegrand
            (q := 3) (R := 2) (mooPaperWolffGamma 3) 1 centeredSelectedObstructionI
            centeredSelectedObstruction centeredSelectedObstructionX yr
        ∂μr
        =
      ∫ _yr : longCodePaperGaussianInactiveIndex 3 2 centeredSelectedObstructionI → ℝ,
          3 *
            (2 * mooPaperWolffEta 3 * (1 / 24 : ℝ) *
              (2 * (mooPaperWolffEta 3 * (1 / 10000 : ℝ)) ^ (2 : ℕ)))
        ∂μr := by
            refine MeasureTheory.integral_congr_ae ?_
            exact Filter.Eventually.of_forall centeredSelectedObstruction_combinedIntegrand_eq_const
      _ =
      3 *
        (2 * mooPaperWolffEta 3 * (1 / 24 : ℝ) *
          (2 * (mooPaperWolffEta 3 * (1 / 10000 : ℝ)) ^ (2 : ℕ))) := by
            simp [μr]
  have hcard : Fintype.card (LongCodePoint 3 2) = 9 := by
    native_decide
  have havg_lower :
      (3 *
          (2 * mooPaperWolffEta 3 * (1 / 24 : ℝ) *
            (2 * (mooPaperWolffEta 3 * (1 / 10000 : ℝ)) ^ (2 : ℕ)))) / 9
        ≤
      Probability.avg F := by
    unfold Probability.avg
    rw [hcard]
    have hsum_lower :
        F centeredSelectedObstructionX ≤ ∑ x : LongCodePoint 3 2, F x := by
      simpa using
        (Finset.single_le_sum
          (fun x hx => hF_nonneg x)
          (by simp : centeredSelectedObstructionX ∈
            (Finset.univ : Finset (LongCodePoint 3 2))))
    have hsum_lower' :
        3 *
            (2 * mooPaperWolffEta 3 * (1 / 24 : ℝ) *
              (2 * (mooPaperWolffEta 3 * (1 / 10000 : ℝ)) ^ (2 : ℕ)))
          ≤
        ∑ x : LongCodePoint 3 2, F x := by
      simpa [hpoint] using hsum_lower
    exact div_le_div_of_nonneg_right hsum_lower' (by positivity)
  have hsqrt3_lt_two : Real.sqrt (3 : ℝ) < 2 := by
    have hsq :
        (Real.sqrt (3 : ℝ)) ^ (2 : ℕ) < (2 : ℝ) ^ (2 : ℕ) := by
      rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 3)]
      norm_num
    nlinarith [Real.sqrt_nonneg (3 : ℝ)]
  have hηinv_cube_lt :
      ((mooPaperWolffEta 3)⁻¹ : ℝ) ^ (3 : ℕ) < 16 := by
    rw [mooPaperWolffEta_inv_cube]
    have haux : 8 * Real.sqrt (3 : ℝ) < 16 := by
      nlinarith [hsqrt3_lt_two]
    simpa using haux
  have hηcube_lower :
      (1 / 16 : ℝ) < (mooPaperWolffEta 3) ^ (3 : ℕ) := by
    have hηpos : 0 < mooPaperWolffEta 3 := mooPaperWolffEta_pos 3
    have hηinv_cube_pos : 0 < ((mooPaperWolffEta 3)⁻¹ : ℝ) ^ (3 : ℕ) := by
      positivity
    have hrecip :
        1 / (((mooPaperWolffEta 3)⁻¹ : ℝ) ^ (3 : ℕ)) = (mooPaperWolffEta 3) ^ (3 : ℕ) := by
      field_simp [(mooPaperWolffEta_pos 3).ne']
    rw [← hrecip]
    exact one_div_lt_one_div_of_lt hηinv_cube_pos hηinv_cube_lt
  have hleft_strict :
      (1 / 28800000000 : ℝ) < Probability.avg F := by
    have hmid :
        (1 / 28800000000 : ℝ)
          <
        (3 *
            (2 * mooPaperWolffEta 3 * (1 / 24 : ℝ) *
              (2 * (mooPaperWolffEta 3 * (1 / 10000 : ℝ)) ^ (2 : ℕ)))) / 9 := by
      have hrewrite :
          (3 *
              (2 * mooPaperWolffEta 3 * (1 / 24 : ℝ) *
                (2 * (mooPaperWolffEta 3 * (1 / 10000 : ℝ)) ^ (2 : ℕ)))) / 9
            =
          (mooPaperWolffEta 3) ^ (3 : ℕ) / 1800000000 := by
        ring_nf
      rw [hrewrite]
      nlinarith
    exact lt_of_lt_of_le hmid havg_lower
  let lam : ℝ := mooExplicitZetaConcreteQLinkedLamSelected 3 1
  let gap : ℝ := 1 / (3 : ℝ) - lam / Real.sqrt 3
  have hlam_pos : 0 < lam := by
    exact mooExplicitZetaConcreteQLinkedLamSelected_pos (q := 3) (η := 1) (by norm_num)
  have hgap_lt_third : gap < 1 / 3 := by
    dsimp [gap]
    have hdiv_pos : 0 < lam / Real.sqrt 3 := by positivity
    nlinarith
  have hleft_factor_le : (3 * gap) * ((1 : ℝ) / 6) ≤ (1 : ℝ) / 6 := by
    nlinarith
  have hsqrt_factor_le : (8 * Real.sqrt 3) ^ (1 : ℕ) ≤ 16 := by
    have hsqrt3_le_two : Real.sqrt 3 ≤ 2 := le_of_lt hsqrt3_lt_two
    simpa [pow_one] using (show 8 * Real.sqrt 3 ≤ 16 by nlinarith)
  have hinf_rpow_le :
      ((2 * (1 / 10000 : ℝ) ^ (2 : ℕ)) ^ (3 / 2 : ℝ)) ≤ (1 / 5000 : ℝ) ^ (3 : ℕ) := by
    calc
      ((2 * (1 / 10000 : ℝ) ^ (2 : ℕ)) ^ (3 / 2 : ℝ))
        ≤
      (((1 / 5000 : ℝ) ^ (2 : ℕ)) ^ (3 / 2 : ℝ)) := by
            refine Real.rpow_le_rpow ?_ ?_ (by positivity)
            · positivity
            · norm_num
      _ = (1 / 5000 : ℝ) ^ (3 : ℕ) := by
            simpa using sq_rpow_threeHalves_eq_cube (1 / 5000 : ℝ) (by positivity)
  have hright_factor_le :
      (8 * Real.sqrt 3) ^ (1 : ℕ) * ((2 * (1 / 10000 : ℝ) ^ (2 : ℕ)) ^ (3 / 2 : ℝ))
        ≤
      16 * ((1 / 5000 : ℝ) ^ (3 : ℕ)) := by
    exact mul_le_mul hsqrt_factor_le hinf_rpow_le (by positivity) (by positivity)
  have hupper :
      Probability.avg F ≤ (1 / 46875000000 : ℝ) := by
    calc
      Probability.avg F
        ≤
      (3 * gap) * ((1 : ℝ) / 6) *
        ((8 * Real.sqrt 3) ^ (1 : ℕ) *
          ((2 * (1 / 10000 : ℝ) ^ (2 : ℕ)) ^ (3 / 2 : ℝ))) := by
          simpa [F, μr, lam, gap, centeredSelectedObstructionI, centeredSelectedObstruction_influence_zero,
            pow_one] using hcombined_bound
      _ ≤
      ((1 : ℝ) / 6) * (16 * ((1 / 5000 : ℝ) ^ (3 : ℕ))) := by
          exact mul_le_mul hleft_factor_le hright_factor_le (by positivity) (by positivity)
      _ = (1 / 46875000000 : ℝ) := by
          norm_num
  have hupper_strict : Probability.avg F < (1 / 28800000000 : ℝ) := by
    have : (1 / 46875000000 : ℝ) < (1 / 28800000000 : ℝ) := by
      norm_num
    exact lt_of_le_of_lt hupper this
  exact (not_lt_of_ge hupper_strict.le) hleft_strict
