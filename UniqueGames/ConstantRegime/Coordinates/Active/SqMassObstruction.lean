import UniqueGames.ConstantRegime.Coordinates.Active.GaussianBridge
import UniqueGames.LongCodeMOO.Coordinates.Active.CorrectedMass
import UniqueGames.ConstantRegime.Coordinates.GaussianResamplingReduction
import UniqueGames.ConstantRegime.RealChain.SymmetricReconstruction

/-!
# UniqueGames.ConstantRegime.Coordinates.Active.SqMassObstruction

The historical active squared-mass law is false as soon as `q > 2`.

We use the one-coordinate sparse Fourier counterexample supported on the two characters `1` and
`-1`, with purely imaginary coefficients.  The old label-side mass only sees real parts, so it
vanishes; the corrected Parseval law still sees positive `normSq` mass.
-/

namespace UniqueGames.ConstantRegime

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexConjugate

instance instNeZeroOneNat : NeZero (1 : ℕ) := ⟨by decide⟩

noncomputable section

lemma longCodeValue_one_ne_neg_one_of_two_lt
    {q : ℕ} [NeZero q]
    (hq : 2 < q) :
    (1 : LongCodeValue q) ≠ -1 := by
  intro h
  have htwo : ((2 : ℤ) : ZMod q) = 0 := by
    have h' := congrArg (fun z : ZMod q => z + (1 : ZMod q)) h
    norm_num at h'
    simpa using h'
  have hdvd : (q : ℤ) ∣ 2 := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (a := 2) (b := q)).mp htwo
  have hdvd' : q ∣ 2 := Int.natCast_dvd.mp hdvd
  have hqle : q ≤ 2 := Nat.le_of_dvd (by omega) hdvd'
  omega

def activeSqMassObstructionBeta1
    {q : ℕ} [NeZero q] :
    LongCodePoint q 1 :=
  Function.update 0 (0 : Fin 1) 1

lemma activeSqMassObstructionBeta1_ne_zero
    {q : ℕ} [NeZero q]
    (hq : 2 < q) :
    activeSqMassObstructionBeta1 (q := q) ≠ (0 : LongCodePoint q 1) := by
  intro h
  have h0 := congrArg (fun β : LongCodePoint q 1 => β 0) h
  have hone : (1 : LongCodeValue q) = 0 := by
    simpa [activeSqMassObstructionBeta1] using h0
  have hdvd : (q : ℤ) ∣ 1 := by
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a := 1) (b := q)).mp (by simpa using hone)
  have hdvd' : q ∣ 1 := Int.natCast_dvd.mp hdvd
  have hqle : q ≤ 1 := Nat.le_of_dvd (by omega) hdvd'
  omega

lemma activeSqMassObstructionBeta1_ne_neg
    {q : ℕ} [NeZero q]
    (hq : 2 < q) :
    activeSqMassObstructionBeta1 (q := q) ≠ -activeSqMassObstructionBeta1 (q := q) := by
  intro h
  have h0 := congrArg (fun β : LongCodePoint q 1 => β 0) h
  exact longCodeValue_one_ne_neg_one_of_two_lt (q := q) hq (by
    simpa [activeSqMassObstructionBeta1] using h0)

def activeSqMassObstructionSupport
    {q : ℕ} [NeZero q] :
    Finset (LongCodePoint q 1) :=
  {activeSqMassObstructionBeta1 (q := q), -activeSqMassObstructionBeta1 (q := q)}

def activeSqMassObstructionCoeff
    {q : ℕ} [NeZero q] :
    LongCodePoint q 1 → ℂ := fun β =>
  if β = activeSqMassObstructionBeta1 (q := q) then
    Complex.I
  else if β = -activeSqMassObstructionBeta1 (q := q) then
    -Complex.I
  else
    0

lemma activeSqMassObstructionSupport_negClosed
    {q : ℕ} [NeZero q] :
    LongCodePointNegClosed (activeSqMassObstructionSupport (q := q)) := by
  intro β
  constructor <;> intro hβ <;> simp [activeSqMassObstructionSupport] at hβ ⊢
  · rcases hβ with rfl | rfl <;> simp
  · rcases hβ with hβ | hβ
    · right
      simpa using congrArg Neg.neg hβ
    · left
      simpa using congrArg Neg.neg hβ

lemma activeSqMassObstructionCoeff_conjSymmetric
    {q : ℕ} [NeZero q]
    (hq : 2 < q) :
    LongCodePointConjSymmetric (activeSqMassObstructionCoeff (q := q)) := by
  intro β
  by_cases hβ : β = activeSqMassObstructionBeta1 (q := q)
  · subst hβ
    have hneq : -activeSqMassObstructionBeta1 (q := q) ≠ activeSqMassObstructionBeta1 (q := q) := by
      intro h
      exact activeSqMassObstructionBeta1_ne_neg (q := q) hq h.symm
    calc
      activeSqMassObstructionCoeff (q := q) (-activeSqMassObstructionBeta1 (q := q))
        = -Complex.I := by
            unfold activeSqMassObstructionCoeff
            simp [hneq]
      _ = Complex.conj Complex.I := by simp
      _ = Complex.conj (activeSqMassObstructionCoeff (q := q) (activeSqMassObstructionBeta1 (q := q))) := by
            unfold activeSqMassObstructionCoeff
            simp
  by_cases hβneg : β = -activeSqMassObstructionBeta1 (q := q)
  · subst hβneg
    calc
      activeSqMassObstructionCoeff (q := q) (-(-activeSqMassObstructionBeta1 (q := q)))
        = Complex.I := by
            unfold activeSqMassObstructionCoeff
            simp
      _ = Complex.conj (-Complex.I) := by simp
      _ = Complex.conj (activeSqMassObstructionCoeff (q := q) (-activeSqMassObstructionBeta1 (q := q))) := by
            unfold activeSqMassObstructionCoeff
            have hneq : -activeSqMassObstructionBeta1 (q := q) ≠ activeSqMassObstructionBeta1 (q := q) := by
              intro h
              exact activeSqMassObstructionBeta1_ne_neg (q := q) hq h.symm
            simp [hneq]
  have hnegβ :
      -β ≠ activeSqMassObstructionBeta1 (q := q) := by
    intro h
    apply hβneg
    simpa using congrArg Neg.neg h
  have hnegβneg :
      -β ≠ -activeSqMassObstructionBeta1 (q := q) := by
    intro h
    apply hβ
    simpa using congrArg Neg.neg h
  simp [activeSqMassObstructionCoeff, hβ, hβneg, hnegβ, hnegβneg]

def activeSqMassObstructionFunc
    {q : ℕ} [NeZero q] :
    LongCodeRealFunc q 1 :=
  longCodeSparseBasisSumR
    (activeSqMassObstructionSupport (q := q))
    (activeSqMassObstructionCoeff (q := q))

lemma activeSqMassObstructionFourierCoeff
    {q : ℕ} [NeZero q]
    (hq : 2 < q)
    (β : LongCodePoint q 1) :
    longCodeFourierCoeffReal (q := q) (R := 1)
      (activeSqMassObstructionFunc (q := q)) β
      =
    if β ∈ activeSqMassObstructionSupport (q := q) then
      activeSqMassObstructionCoeff (q := q) β
    else
      0 := by
  simpa [activeSqMassObstructionFunc] using
    longCodeFourierCoeffReal_sparseBasisSumR
      (q := q) (R := 1)
      (activeSqMassObstructionSupport (q := q))
      (activeSqMassObstructionSupport_negClosed (q := q))
      (activeSqMassObstructionCoeff (q := q))
      (activeSqMassObstructionCoeff_conjSymmetric (q := q) hq)
      β

def activeSqMassObstructionLabel1
    {q : ℕ} [NeZero q] :
    2 < q → LongCodePaperGaussianLabel q
  | hq =>
  ⟨(1 : LongCodeValue q), by
    intro h
    have hdvd : (q : ℤ) ∣ 1 := by
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a := 1) (b := q)).mp (by simpa using h)
    have hdvd' : q ∣ 1 := Int.natCast_dvd.mp hdvd
    have hqle : q ≤ 1 := Nat.le_of_dvd (by omega) hdvd'
    exact (NeZero.ne q) (by omega)⟩

def activeSqMassObstructionLabelNeg
    {q : ℕ} [NeZero q] :
    2 < q → LongCodePaperGaussianLabel q
  | hq =>
  ⟨-(1 : LongCodeValue q),
    by
      intro h
      have hone : (1 : LongCodeValue q) = 0 := by
        simpa using neg_eq_zero.mp h
      have hdvd : (q : ℤ) ∣ 1 := by
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (a := 1) (b := q)).mp (by simpa using hone)
      have hdvd' : q ∣ 1 := Int.natCast_dvd.mp hdvd
      have hqle : q ≤ 1 := Nat.le_of_dvd (by omega) hdvd'
      exact (NeZero.ne q) (by omega)⟩

lemma activeSqMassObstructionLabel1_ne_labelNeg
    {q : ℕ} [NeZero q]
    (hq : 2 < q) :
    activeSqMassObstructionLabel1 (q := q) hq ≠ activeSqMassObstructionLabelNeg (q := q) hq := by
  intro h
  exact longCodeValue_one_ne_neg_one_of_two_lt (q := q) hq (by
    simpa [activeSqMassObstructionLabel1, activeSqMassObstructionLabelNeg] using
      congrArg Subtype.val h)

@[simp] lemma activeSqMassObstructionPoint_eq_beta1_iff
    {q : ℕ} [NeZero q]
    (hq : 2 < q)
    (a : LongCodePaperGaussianLabel q) :
    Function.update (0 : LongCodePoint q 1) (0 : Fin 1) a.1 = activeSqMassObstructionBeta1 (q := q)
      ↔ a = activeSqMassObstructionLabel1 (q := q) hq := by
  constructor
  · intro h
    have h0 := congrArg (fun β : LongCodePoint q 1 => β 0) h
    apply Subtype.ext
    simpa [activeSqMassObstructionBeta1, activeSqMassObstructionLabel1] using h0
  · intro h
    have ha : a.1 = 1 := by
      simpa [activeSqMassObstructionLabel1] using congrArg Subtype.val h
    ext j
    fin_cases j
    simpa [activeSqMassObstructionBeta1] using ha

@[simp] lemma activeSqMassObstructionPoint_eq_negBeta1_iff
    {q : ℕ} [NeZero q]
    (hq : 2 < q)
    (a : LongCodePaperGaussianLabel q) :
    Function.update (0 : LongCodePoint q 1) (0 : Fin 1) a.1 = -activeSqMassObstructionBeta1 (q := q)
      ↔ a = activeSqMassObstructionLabelNeg (q := q) hq := by
  constructor
  · intro h
    have h0 := congrArg (fun β : LongCodePoint q 1 => β 0) h
    apply Subtype.ext
    simpa [activeSqMassObstructionBeta1, activeSqMassObstructionLabelNeg] using h0
  · intro h
    have ha : a.1 = -1 := by
      simpa [activeSqMassObstructionLabelNeg] using congrArg Subtype.val h
    ext j
    fin_cases j
    simpa [activeSqMassObstructionBeta1] using ha

lemma activeSqMassObstructionPoint_label1_eq_beta1
    {q : ℕ} [NeZero q]
    (hq : 2 < q) :
    Function.update (0 : LongCodePoint q 1) (0 : Fin 1)
        (activeSqMassObstructionLabel1 (q := q) hq).1
      =
    activeSqMassObstructionBeta1 (q := q) :=
  (activeSqMassObstructionPoint_eq_beta1_iff (q := q) hq
    (activeSqMassObstructionLabel1 (q := q) hq)).2 rfl

lemma activeSqMassObstructionPoint_label1_ne_negBeta1
    {q : ℕ} [NeZero q]
    (hq : 2 < q) :
    Function.update (0 : LongCodePoint q 1) (0 : Fin 1)
        (activeSqMassObstructionLabel1 (q := q) hq).1
      ≠
    -activeSqMassObstructionBeta1 (q := q) := by
  intro h
  have hEq :
      activeSqMassObstructionLabel1 (q := q) hq =
        activeSqMassObstructionLabelNeg (q := q) hq := by
    exact (activeSqMassObstructionPoint_eq_negBeta1_iff (q := q) hq
      (activeSqMassObstructionLabel1 (q := q) hq)).1 h
  exact activeSqMassObstructionLabel1_ne_labelNeg (q := q) hq hEq

lemma activeSqMassObstructionPoint_labelNeg_eq_negBeta1
    {q : ℕ} [NeZero q]
    (hq : 2 < q) :
    Function.update (0 : LongCodePoint q 1) (0 : Fin 1)
        (activeSqMassObstructionLabelNeg (q := q) hq).1
      =
    -activeSqMassObstructionBeta1 (q := q) :=
  (activeSqMassObstructionPoint_eq_negBeta1_iff (q := q) hq
    (activeSqMassObstructionLabelNeg (q := q) hq)).2 rfl

lemma activeSqMassObstructionPoint_labelNeg_ne_beta1
    {q : ℕ} [NeZero q]
    (hq : 2 < q) :
    Function.update (0 : LongCodePoint q 1) (0 : Fin 1)
        (activeSqMassObstructionLabelNeg (q := q) hq).1
      ≠
    activeSqMassObstructionBeta1 (q := q) := by
  intro h
  have hEq :
      activeSqMassObstructionLabelNeg (q := q) hq =
        activeSqMassObstructionLabel1 (q := q) hq := by
    exact (activeSqMassObstructionPoint_eq_beta1_iff (q := q) hq
      (activeSqMassObstructionLabelNeg (q := q) hq)).1 h
  exact activeSqMassObstructionLabel1_ne_labelNeg (q := q) hq hEq.symm

lemma longCodeDegree_update_zero_label
    {q : ℕ} [NeZero q]
    (a : LongCodePaperGaussianLabel q) :
    longCodeDegree (q := q)
      (Function.update (0 : LongCodePoint q 1) (0 : Fin 1) a.1) = 1 := by
  unfold longCodeDegree longCodeSupport
  have hsupp :
      (Finset.univ.filter
        (fun i : Fin 1 =>
          Function.update (0 : LongCodePoint q 1) (0 : Fin 1) a.1 i ≠ 0))
      =
      ({0} : Finset (Fin 1)) := by
    ext i
    fin_cases i
    simp [a.2]
  rw [hsupp]
  simp

lemma longCodePaperCoordinateGaussianLabelCoeffC_oneCoord
    {q : ℕ} [NeZero q]
    (h : LongCodeRealFunc q 1)
    (a : LongCodePaperGaussianLabel q)
    (x : LongCodePoint q 1)
    (z : Fin (longCodePaperGaussianDim q 1) → ℝ) :
    longCodePaperCoordinateGaussianLabelCoeffC (q := q) (R := 1) 0 1 (0 : Fin 1) h a x z
      =
    longCodeFourierCoeffReal (q := q) (R := 1) h
      (Function.update (0 : LongCodePoint q 1) (0 : Fin 1) a.1) := by
  unfold longCodePaperCoordinateGaussianLabelCoeffC
  let βa : LongCodePoint q 1 := Function.update (0 : LongCodePoint q 1) (0 : Fin 1) a.1
  have hfilter :
      (Finset.univ.filter
        (fun β : LongCodePoint q 1 => β (0 : Fin 1) = a.1 ∧ longCodeDegree (q := q) β ≤ 1))
      =
    {βa} := by
      ext β
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hβ
        ext j
        fin_cases j
        simpa [βa] using hβ.1
      · intro hβ
        subst hβ
        exact ⟨rfl, by
          simp [βa, longCodeDegree_update_zero_label (q := q) a]⟩
  rw [hfilter]
  simp [βa, longCodePaperCoordinateRestCoeffC, longCodeDegree, longCodeSupport]

lemma activeSqMassObstructionGaussianLabelCoeffC_eq
    {q : ℕ} [NeZero q]
    (hq : 2 < q)
    (a : LongCodePaperGaussianLabel q)
    (x : LongCodePoint q 1)
    (z : Fin (longCodePaperGaussianDim q 1) → ℝ) :
    longCodePaperCoordinateGaussianLabelCoeffC
        (q := q) (R := 1) 0 1 (0 : Fin 1)
        (activeSqMassObstructionFunc (q := q)) a x z
      =
    if a = activeSqMassObstructionLabel1 (q := q) hq then
      Complex.I
    else if a = activeSqMassObstructionLabelNeg (q := q) hq then
      -Complex.I
    else
      0 := by
  rw [longCodePaperCoordinateGaussianLabelCoeffC_oneCoord
    (q := q) (h := activeSqMassObstructionFunc (q := q))]
  rw [activeSqMassObstructionFourierCoeff (q := q) hq]
  by_cases ha1 : a = activeSqMassObstructionLabel1 (q := q) hq
  · subst ha1
    have hbeta := activeSqMassObstructionPoint_label1_eq_beta1 (q := q) hq
    simp [activeSqMassObstructionSupport, activeSqMassObstructionCoeff,
      hbeta]
  by_cases haneg : a = activeSqMassObstructionLabelNeg (q := q) hq
  · subst haneg
    have hnegbeta := activeSqMassObstructionPoint_labelNeg_eq_negBeta1 (q := q) hq
    have hlabelneq :
        activeSqMassObstructionLabelNeg (q := q) hq ≠
          activeSqMassObstructionLabel1 (q := q) hq := by
      intro h
      exact activeSqMassObstructionLabel1_ne_labelNeg (q := q) hq h.symm
    have hpointneq :
        -activeSqMassObstructionBeta1 (q := q) ≠ activeSqMassObstructionBeta1 (q := q) := by
      intro h
      exact activeSqMassObstructionBeta1_ne_neg (q := q) hq h.symm
    simp [activeSqMassObstructionSupport, activeSqMassObstructionCoeff,
      hnegbeta, hlabelneq, hpointneq]
  have hneq_beta1 :
      Function.update (0 : LongCodePoint q 1) (0 : Fin 1) a.1 ≠
        activeSqMassObstructionBeta1 (q := q) := by
    intro h
    exact ha1 ((activeSqMassObstructionPoint_eq_beta1_iff (q := q) hq a).1 h)
  have hneq_negBeta1 :
      Function.update (0 : LongCodePoint q 1) (0 : Fin 1) a.1 ≠
        -activeSqMassObstructionBeta1 (q := q) := by
    intro h
    exact haneg ((activeSqMassObstructionPoint_eq_negBeta1_iff (q := q) hq a).1 h)
  simp [activeSqMassObstructionSupport, hneq_beta1, hneq_negBeta1, ha1, haneg]

lemma activeSqMassObstructionGaussianLabelCoeff_eq_zero
    {q : ℕ} [NeZero q]
    (hq : 2 < q)
    (a : LongCodePaperGaussianLabel q)
    (x : LongCodePoint q 1)
    (z : Fin (longCodePaperGaussianDim q 1) → ℝ) :
    longCodePaperCoordinateGaussianLabelCoeff
        (q := q) (R := 1) 0 1 (0 : Fin 1)
        (activeSqMassObstructionFunc (q := q)) a x z
      =
    0 := by
  unfold longCodePaperCoordinateGaussianLabelCoeff
  rw [activeSqMassObstructionGaussianLabelCoeffC_eq (q := q) hq a x z]
  split_ifs <;> simp

lemma activeSqMassObstruction_splitAssemble_zero_negInvariant
    {q : ℕ} [NeZero q] :
    LongCodePaperGaussianNegInvariant
      (q := q) (R := 1)
      (longCodePaperGaussianSplitAssemble
        (q := q) (R := 1) (0 : Fin 1) (fun _ => 0) (fun _ => 0)) := by
  intro j a
  fin_cases j
  unfold longCodePaperGaussianSplitAssemble longCodePaperGaussianSplitAssembleIndex
  simp

theorem not_MooUniformQaryPaperCoordinateActiveSqMassLaw_of_two_lt
    {q : ℕ} [NeZero q]
    (hq : 2 < q) :
    ¬ MooUniformQaryPaperCoordinateActiveSqMassLaw q := by
  intro hsq
  let k : Fin 1 := 0
  let x : LongCodePoint q 1 := 0
  let yr : longCodePaperGaussianInactiveIndex q 1 k → ℝ := fun _ => 0
  let z :=
    longCodePaperGaussianSplitAssemble (q := q) (R := 1) k (fun _ => 0) yr
  have hz : LongCodePaperGaussianNegInvariant (q := q) (R := 1) z := by
    simpa [z, k, yr] using activeSqMassObstruction_splitAssemble_zero_negInvariant (q := q)
  have hsq' :=
    hsq (R := 1) (γ := 0) (d := 1) k
      (activeSqMassObstructionFunc (q := q)) x yr
  have hleft_zero :
      ∑ a : LongCodePaperGaussianLabel q,
        (longCodePaperCoordinateGaussianLabelCoeff
          (q := q) (R := 1) 0 1 k (activeSqMassObstructionFunc (q := q)) a x z) ^ 2
        =
      0 := by
    refine Finset.sum_eq_zero ?_
    intro a ha
    rw [activeSqMassObstructionGaussianLabelCoeff_eq_zero (q := q) hq a x z]
    simp
  have hdisc_zero :
      ∑ u : LongCodePaperRealCoord q,
        (longCodePaperCoordinateDiscreteRealCoeff
          (q := q) (R := 1) 0 1 k (activeSqMassObstructionFunc (q := q)) x z u) ^ 2
        =
      0 := by
    rw [← hsq', hleft_zero]
  have hcomplex :
      ∑ u : LongCodePaperRealCoord q,
        (longCodePaperCoordinateDiscreteRealCoeff
          (q := q) (R := 1) 0 1 k (activeSqMassObstructionFunc (q := q)) x z u) ^ 2
        =
      ∑ a : LongCodePaperGaussianLabel q,
        Complex.normSq
          (longCodePaperCoordinateGaussianLabelCoeffC
            (q := q) (R := 1) 0 1 k (activeSqMassObstructionFunc (q := q)) a x z) := by
    simpa [k, z] using
      longCodePaperCoordinateActiveComplexSqMassLaw
        (q := q) (R := 1) 0 1 k (activeSqMassObstructionFunc (q := q)) x z hz
  have hnorm_one :
      Complex.normSq
        (longCodePaperCoordinateGaussianLabelCoeffC
          (q := q) (R := 1) 0 1 k (activeSqMassObstructionFunc (q := q))
          (activeSqMassObstructionLabel1 (q := q) hq) x z)
        =
      1 := by
    rw [activeSqMassObstructionGaussianLabelCoeffC_eq
      (q := q) hq (activeSqMassObstructionLabel1 (q := q) hq) x z]
    simp [Complex.normSq]
  have hcomplex_pos :
      0 <
        ∑ a : LongCodePaperGaussianLabel q,
          Complex.normSq
            (longCodePaperCoordinateGaussianLabelCoeffC
              (q := q) (R := 1) 0 1 k (activeSqMassObstructionFunc (q := q)) a x z) := by
    have hle :
        Complex.normSq
            (longCodePaperCoordinateGaussianLabelCoeffC
              (q := q) (R := 1) 0 1 k (activeSqMassObstructionFunc (q := q))
              (activeSqMassObstructionLabel1 (q := q) hq) x z)
          ≤
        ∑ a : LongCodePaperGaussianLabel q,
          Complex.normSq
            (longCodePaperCoordinateGaussianLabelCoeffC
              (q := q) (R := 1) 0 1 k (activeSqMassObstructionFunc (q := q)) a x z) := by
      simpa using
        Finset.single_le_sum
          (fun a ha =>
            Complex.normSq_nonneg
              (longCodePaperCoordinateGaussianLabelCoeffC
                (q := q) (R := 1) 0 1 k (activeSqMassObstructionFunc (q := q)) a x z))
          (by simp : activeSqMassObstructionLabel1 (q := q) hq ∈
            (Finset.univ : Finset (LongCodePaperGaussianLabel q)))
    rw [hnorm_one] at hle
    linarith
  have hcomplex_zero :
      ∑ a : LongCodePaperGaussianLabel q,
        Complex.normSq
          (longCodePaperCoordinateGaussianLabelCoeffC
            (q := q) (R := 1) 0 1 k (activeSqMassObstructionFunc (q := q)) a x z) = 0 := by
    rw [← hcomplex, hdisc_zero]
  exact (not_lt_of_ge hcomplex_zero.le) hcomplex_pos

end

end UniqueGames.ConstantRegime
