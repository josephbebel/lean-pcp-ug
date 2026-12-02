import ForMathlib.Analysis.Complex.ConjAbsCompat
import UniqueGames.LongCodeMOO.RealChain.Ensemble.LocalModel
import UniqueGames.LongCodeMOO.RealChain.Ensemble.LocalHypercontractive
import UniqueGames.LongCodeMOO.RealChain.Conjugation
import Gaussian.Hypercontractivity.LinearFunctional

/-!
# Character expansions on one coordinate as real affine functions

A function `a ↦ ∑_b A_b χ_b(a)` on one coordinate, with complex coefficients `A`, has real part
`A_0.re + ∑_u c_u e_u(a)`, an affine function in the real orthonormal basis `e_u`
(`re_sum_mul_longCodeValueChar_eq_affine`); the same holds with the characters replaced by the
real-basis Gaussian factors (`re_sum_mul_longCodePaperRealGaussianFactor_eq_affine`). When
`A_{-b} = conj A_b` the sum is real. Combined with the one-coordinate `(2, 3, η)` bounds of
`UniqueGames.LongCodeMOO.RealChain.Ensemble.LocalHypercontractive`, this bounds the third absolute
moment of such a sum, on the discrete and on the Gaussian side, by the `3/2` power of the scaled
square mass `longCodePaperRealActiveScaledSqMass`.
-/

namespace UniqueGames
section

open MeasureTheory ProbabilityTheory Gaussian Gaussian
open scoped BigOperators
open scoped ComplexConjugate

noncomputable section

/-- The constant term `Re A_0` of a one-coordinate character expansion `∑_b A_b χ_b`. -/
def longCodePaperRealActiveBase
    {q : ℕ} [NeZero q]
    (A : LongCodeValue q → ℂ) : ℝ :=
  Complex.re (A 0)

/-- The real basis coefficients of the nonconstant part of `Re ∑_b A_b χ_b`: the sum over
`b ≠ 0` of the coefficients `longCodePaperRealCoordCoeffOfChar b (A b)` of `Re (A_b χ_b)`. -/
def longCodePaperRealActiveCoeff
    {q : ℕ} [NeZero q]
    (A : LongCodeValue q → ℂ) :
    LongCodePaperRealCoord q → ℝ :=
  fun u =>
    ∑ b : LongCodeValue q,
      if hb : b ≠ 0 then
        longCodePaperRealCoordCoeffOfChar (q := q) b hb (A b) u
      else
        0

/-- The real basis coefficients `longCodePaperRealActiveCoeff A` divided by `η`. -/
def longCodePaperRealActiveScaledCoeff
    {q : ℕ} [NeZero q]
    (η : ℝ)
    (A : LongCodeValue q → ℂ) :
    LongCodePaperRealCoord q → ℝ :=
  fun u => η⁻¹ * longCodePaperRealActiveCoeff (q := q) A u

/-- The scaled square mass `(Re A_0)² + ∑_u (c_u / η)²` of a one-coordinate character expansion,
where `c = longCodePaperRealActiveCoeff A`. -/
def longCodePaperRealActiveScaledSqMass
    {q : ℕ} [NeZero q]
    (η : ℝ)
    (A : LongCodeValue q → ℂ) : ℝ :=
  (longCodePaperRealActiveBase (q := q) A) ^ (2 : ℕ) +
    ∑ u : LongCodePaperRealCoord q,
      (longCodePaperRealActiveScaledCoeff (q := q) η A u) ^ (2 : ℕ)

/-- The coefficient vector `A` with every nonconstant coefficient divided by `η`. -/
def longCodePaperRealActiveUnscaled
    {q : ℕ} [NeZero q]
    (η : ℝ)
    (A : LongCodeValue q → ℂ) : LongCodeValue q → ℂ :=
  fun b => if b = 0 then A b else (((η⁻¹ : ℝ) : ℂ) * A b)

lemma longCodePaperRealCoordCoeffOfChar_real_mul
    {q : ℕ} [NeZero q]
    (b : LongCodeValue q) (hb : b ≠ 0) (r : ℝ) (C : ℂ)
    (u : LongCodePaperRealCoord q) :
    longCodePaperRealCoordCoeffOfChar (q := q) b hb (((r : ℂ) * C)) u
      =
    r * longCodePaperRealCoordCoeffOfChar (q := q) b hb C u := by
  classical
  rcases u with a | a
  · unfold longCodePaperRealCoordCoeffOfChar
    dsimp
    by_cases ha : a = longCodePaperRealRep hb
    · by_cases hself :
          (longCodePaperRealRep hb).1 = -(longCodePaperRealRep hb).1
      · rw [ite_eq_left ha, ite_eq_left hself, ite_eq_left ha, ite_eq_left hself]
        simp
      · rw [ite_eq_left ha, ite_eq_right hself, ite_eq_left ha, ite_eq_right hself]
        simp [div_eq_mul_inv]
        ring
    · rw [ite_eq_right ha, ite_eq_right ha]
      ring
  · unfold longCodePaperRealCoordCoeffOfChar
    dsimp
    by_cases ha : a.1 = longCodePaperRealRep hb
    · by_cases hrep : b = (longCodePaperRealRep hb).1
      · rw [ite_eq_left ha, ite_eq_left hrep, ite_eq_left ha, ite_eq_left hrep]
        simp [div_eq_mul_inv]
        ring
      · rw [ite_eq_left ha, ite_eq_right hrep, ite_eq_left ha, ite_eq_right hrep]
        simp [div_eq_mul_inv]
        ring
    · rw [ite_eq_right ha, ite_eq_right ha]
      ring

theorem longCodePaperRealActiveBase_unscaled
    {q : ℕ} [NeZero q]
    (η : ℝ)
    (A : LongCodeValue q → ℂ) :
    longCodePaperRealActiveBase (q := q) (longCodePaperRealActiveUnscaled (q := q) η A)
      =
    longCodePaperRealActiveBase (q := q) A := by
  simp [longCodePaperRealActiveBase, longCodePaperRealActiveUnscaled]

theorem longCodePaperRealActiveCoeff_unscaled
    {q : ℕ} [NeZero q]
    (η : ℝ)
    (A : LongCodeValue q → ℂ) :
    longCodePaperRealActiveCoeff (q := q) (longCodePaperRealActiveUnscaled (q := q) η A)
      =
    longCodePaperRealActiveScaledCoeff (q := q) η A := by
  funext u
  unfold longCodePaperRealActiveScaledCoeff
  unfold longCodePaperRealActiveCoeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro b hb
  by_cases hb0 : b = 0
  · simp [hb0]
  · have hb0' : b ≠ 0 := hb0
    simp [hb0, longCodePaperRealActiveUnscaled]
    have hηC :
        (((η : ℝ) : ℂ)⁻¹ * A b) = (((η⁻¹ : ℝ) : ℂ) * A b) := by
      simp
    rw [hηC]
    exact longCodePaperRealCoordCoeffOfChar_real_mul
      (q := q) b hb0' η⁻¹ (A b) u

/-- The real part of a one-coordinate character expansion `∑_b A_b χ_b(a)` is the affine function
`Re A_0 + ∑_u c_u e_u(a)` with `c = longCodePaperRealActiveCoeff A`. -/
theorem re_sum_mul_longCodeValueChar_eq_affine
    {q : ℕ} [NeZero q]
    (A : LongCodeValue q → ℂ)
    (a : LongCodeValue q) :
    Complex.re (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a))
      =
    longCodePaperRealCoordAffineCombo (q := q)
      (longCodePaperRealActiveBase (q := q) A)
      (longCodePaperRealActiveCoeff (q := q) A) a := by
  classical
  unfold longCodePaperRealCoordAffineCombo
    longCodePaperRealActiveBase longCodePaperRealActiveCoeff
  have hsplit :
      ∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a)
        =
      A 0 + Finset.sum (Finset.univ.filter (fun b : LongCodeValue q => b ≠ 0))
        (fun b => A b * ZMod.stdAddChar (N := q) (b * a)) := by
    have hsplit' :
        ∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a)
          =
        Finset.sum (Finset.univ.filter (fun b : LongCodeValue q => b = 0))
          (fun b => A b * ZMod.stdAddChar (N := q) (b * a))
          +
        Finset.sum (Finset.univ.filter (fun b : LongCodeValue q => b ≠ 0))
          (fun b => A b * ZMod.stdAddChar (N := q) (b * a)) := by
      simpa using
        (Finset.sum_filter_add_sum_filter_not
          (s := Finset.univ)
          (p := fun b : LongCodeValue q => b = 0)
          (f := fun b => A b * ZMod.stdAddChar (N := q) (b * a))).symm
    rw [hsplit']
    have hzero :
        Finset.sum (Finset.univ.filter (fun b : LongCodeValue q => b = 0))
          (fun b => A b * ZMod.stdAddChar (N := q) (b * a))
          =
        A 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b hb hne
        exact (hne (Finset.mem_filter.mp hb).2).elim
      · simp
    rw [hzero]
  rw [hsplit]
  rw [Complex.add_re]
  congr 1
  have hfilter :
      Finset.sum (Finset.univ.filter (fun b : LongCodeValue q => b ≠ 0))
        (fun b => A b * ZMod.stdAddChar (N := q) (b * a))
        =
      ∑ b : LongCodeValue q,
        if hb : b ≠ 0 then
          A b * ZMod.stdAddChar (N := q) (b * a)
        else
          0 := by
    simpa using
      (Finset.sum_filter
        (s := Finset.univ)
        (p := fun b : LongCodeValue q => b ≠ 0)
        (f := fun b => A b * ZMod.stdAddChar (N := q) (b * a)))
  rw [hfilter]
  rw [Complex.map_sum]
  calc
    ∑ b : LongCodeValue q,
      Complex.re
        (if hb : b ≠ 0 then
          A b * ZMod.stdAddChar (N := q) (b * a)
        else
          0)
        =
    ∑ b : LongCodeValue q,
      if hb : b ≠ 0 then
        ∑ u : LongCodePaperRealCoord q,
          longCodePaperRealCoordCoeffOfChar (q := q) b hb (A b) u *
            longCodePaperRealCoordEval u a
      else
        0 := by
          refine Finset.sum_congr rfl ?_
          intro b hb
          by_cases hb0 : b ≠ 0
          · simpa [hb0, longCodeValueChar] using
              re_mul_longCodeValueChar_eq_sum_realCoords_of_nonzero
                (q := q) b hb0 (A b) a
          · simp [hb0]
    _ =
    ∑ u : LongCodePaperRealCoord q,
      (∑ b : LongCodeValue q,
        if hb : b ≠ 0 then
          longCodePaperRealCoordCoeffOfChar (q := q) b hb (A b) u
        else
          0) *
        longCodePaperRealCoordEval u a := by
          have hswap₁ :
              (∑ b : LongCodeValue q,
                if hb : b ≠ 0 then
                  ∑ u : LongCodePaperRealCoord q,
                    longCodePaperRealCoordCoeffOfChar (q := q) b hb (A b) u *
                      longCodePaperRealCoordEval u a
                else
                  0)
                =
              ∑ b : LongCodeValue q,
                ∑ u : LongCodePaperRealCoord q,
                  (if hb : b ≠ 0 then
                    longCodePaperRealCoordCoeffOfChar (q := q) b hb (A b) u
                  else
                    0) *
                    longCodePaperRealCoordEval u a := by
            refine Finset.sum_congr rfl ?_
            intro b hb
            by_cases hb0 : b ≠ 0 <;> simp [hb0]
          have hswap₂ :
              (∑ b : LongCodeValue q,
                ∑ u : LongCodePaperRealCoord q,
                  (if hb : b ≠ 0 then
                    longCodePaperRealCoordCoeffOfChar (q := q) b hb (A b) u
                  else
                    0) *
                    longCodePaperRealCoordEval u a)
                =
              ∑ u : LongCodePaperRealCoord q,
                ∑ b : LongCodeValue q,
                  (if hb : b ≠ 0 then
                    longCodePaperRealCoordCoeffOfChar (q := q) b hb (A b) u
                  else
                    0) *
                    longCodePaperRealCoordEval u a := by
            simpa using
              (Finset.sum_comm
                (s := Finset.univ)
                (t := Finset.univ)
                (f := fun b u =>
                  (if hb : b ≠ 0 then
                    longCodePaperRealCoordCoeffOfChar (q := q) b hb (A b) u
                  else
                    0) *
                    longCodePaperRealCoordEval u a))
          have hswap₃ :
              (∑ u : LongCodePaperRealCoord q,
                ∑ b : LongCodeValue q,
                  (if hb : b ≠ 0 then
                    longCodePaperRealCoordCoeffOfChar (q := q) b hb (A b) u
                  else
                    0) *
                    longCodePaperRealCoordEval u a)
                =
              ∑ u : LongCodePaperRealCoord q,
                (∑ b : LongCodeValue q,
                  if hb : b ≠ 0 then
                    longCodePaperRealCoordCoeffOfChar (q := q) b hb (A b) u
                  else
                    0) *
                  longCodePaperRealCoordEval u a := by
            refine Finset.sum_congr rfl ?_
            intro u hu
            rw [← Finset.sum_mul]
          exact hswap₁.trans (hswap₂.trans hswap₃)

theorem conj_sum_mul_longCodeValueChar_of_symm
    {q : ℕ} [NeZero q]
    (A : LongCodeValue q → ℂ)
    (hA : ∀ b, A (-b) = Complex.conj (A b))
    (a : LongCodeValue q) :
    Complex.conj (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a))
      =
    ∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a) := by
  classical
  rw [Complex.conj_sum]
  refine Finset.sum_bij (fun b _ => -b) ?_ ?_ ?_ ?_
  · intro b hb
    simp
  · intro b hb b' hb' hEq
    simpa using congrArg Neg.neg hEq
  · intro b hb
    refine ⟨-b, by simp, by simp⟩
  · intro b hb
    calc
      Complex.conj (A b * ZMod.stdAddChar (N := q) (b * a))
          =
      Complex.conj (A b) * Complex.conj (ZMod.stdAddChar (N := q) (b * a)) := by
            rw [Complex.conj_mul]
      _ = A (-b) * Complex.conj (ZMod.stdAddChar (N := q) (b * a)) := by
            rw [hA]
      _ = A (-b) * ZMod.stdAddChar (N := q) ((-b) * a) := by
            congr 1
            simpa [Complex.conj, longCodeValueChar] using
              (longCodeValueChar_neg (q := q) b a).symm

theorem sum_mul_longCodeValueChar_im_eq_zero_of_symm
    {q : ℕ} [NeZero q]
    (A : LongCodeValue q → ℂ)
    (hA : ∀ b, A (-b) = Complex.conj (A b))
    (a : LongCodeValue q) :
    (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a)).im = 0 := by
  have hz : conj (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a))
      =
      ∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a) := by
    simpa [Complex.conj] using
      conj_sum_mul_longCodeValueChar_of_symm (q := q) A hA a
  exact Complex.conj_eq_iff_im.mp hz

theorem abs_sum_mul_longCodeValueChar_eq_abs_re_of_symm
    {q : ℕ} [NeZero q]
    (A : LongCodeValue q → ℂ)
    (hA : ∀ b, A (-b) = Complex.conj (A b))
    (a : LongCodeValue q) :
    Complex.abs (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a))
      =
    |Complex.re (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a))| := by
  let z : ℂ := ∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a)
  have hz : z = (Complex.re z : ℂ) := by
    apply Complex.ext
    · simp [z]
    · simpa [z] using sum_mul_longCodeValueChar_im_eq_zero_of_symm (q := q) A hA a
  change Complex.abs z = |Complex.re z|
  rw [hz]
  simp [Complex.abs, Real.norm_eq_abs]

theorem avg_abs_re_sum_mul_longCodeValueChar_le_scaledSqMass
    {q : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (hdisc : MooUniformQaryPaperRealCoordLocalAffineHypercontractive q η)
    (A : LongCodeValue q → ℂ) :
    Probability.avg (fun a : LongCodeValue q =>
      |Complex.re (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a))| ^ (3 : ℕ))
      ≤
    (longCodePaperRealActiveScaledSqMass (q := q) η A) ^ (3 / 2 : ℝ) := by
  have hlocal :=
    hdisc
      (longCodePaperRealActiveBase (q := q) A)
      (longCodePaperRealActiveScaledCoeff (q := q) η A)
  calc
    Probability.avg (fun a : LongCodeValue q =>
      |Complex.re (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a))| ^ (3 : ℕ))
        =
    Probability.avg (fun a : LongCodeValue q =>
      |longCodePaperRealCoordAffineCombo (q := q)
        (longCodePaperRealActiveBase (q := q) A)
        (fun u =>
          η * longCodePaperRealActiveScaledCoeff (q := q) η A u) a| ^ (3 : ℕ)) := by
          refine Probability.avg_eq_of_const ?_
          intro a
          rw [re_sum_mul_longCodeValueChar_eq_affine (q := q) A a]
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

/-- Discrete third-moment bound: if the affine discrete `(2, 3, η)` bound holds, `η ≠ 0`, and
`A_{-b} = conj A_b`, then `E_a |∑_b A_b χ_b(a)|³` is at most the `3/2` power of the scaled square
mass of `A`. -/
theorem avg_abs_sum_mul_longCodeValueChar_le_scaledSqMass
    {q : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (hdisc : MooUniformQaryPaperRealCoordLocalAffineHypercontractive q η)
    (A : LongCodeValue q → ℂ)
    (hA : ∀ b, A (-b) = Complex.conj (A b)) :
    Probability.avg (fun a : LongCodeValue q =>
      Complex.abs (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a)) ^ (3 : ℕ))
      ≤
    (longCodePaperRealActiveScaledSqMass (q := q) η A) ^ (3 / 2 : ℝ) := by
  calc
    Probability.avg (fun a : LongCodeValue q =>
      Complex.abs (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a)) ^ (3 : ℕ))
        =
    Probability.avg (fun a : LongCodeValue q =>
      |Complex.re (∑ b : LongCodeValue q, A b * ZMod.stdAddChar (N := q) (b * a))| ^ (3 : ℕ)) := by
          refine Probability.avg_eq_of_const ?_
          intro a
          rw [abs_sum_mul_longCodeValueChar_eq_abs_re_of_symm (q := q) A hA a]
    _ ≤ (longCodePaperRealActiveScaledSqMass (q := q) η A) ^ (3 / 2 : ℝ) := by
          exact avg_abs_re_sum_mul_longCodeValueChar_le_scaledSqMass
            (q := q) hη hdisc A

/-- Gaussian third-moment bound: if the affine Gaussian `(2, 3, η)` bound holds and `η ≠ 0`, the
third absolute moment of the Gaussian affine function `Re A_0 + ∑_u c_u g_u` is at most the `3/2`
power of the scaled square mass of `A`. -/
theorem gaussianMean_abs_affine_of_activeChar_le_scaledSqMass
    {q : ℕ} [NeZero q] {η : ℝ}
    (hη : η ≠ 0)
    (hgauss : MooGaussianPaperRealCoordLocalAffineHypercontractive q η)
    (A : LongCodeValue q → ℂ) :
    Gaussian.gaussianMean (localPaperRealActiveGaussianDim q)
      (fun y =>
        |longCodePaperRealGaussianAffineCombo (q := q)
          (longCodePaperRealActiveBase (q := q) A)
          (fun u => longCodePaperRealActiveCoeff (q := q) A u) y| ^ (3 : ℕ))
      ≤
    (longCodePaperRealActiveScaledSqMass (q := q) η A) ^ (3 / 2 : ℝ) := by
  have hlocal :=
    hgauss
      (longCodePaperRealActiveBase (q := q) A)
      (longCodePaperRealActiveScaledCoeff (q := q) η A)
  calc
    Gaussian.gaussianMean (localPaperRealActiveGaussianDim q)
      (fun y =>
        |longCodePaperRealGaussianAffineCombo (q := q)
          (longCodePaperRealActiveBase (q := q) A)
          (fun u => longCodePaperRealActiveCoeff (q := q) A u) y| ^ (3 : ℕ))
        =
    Gaussian.gaussianMean (localPaperRealActiveGaussianDim q)
      (fun y =>
        |longCodePaperRealGaussianAffineCombo (q := q)
          (longCodePaperRealActiveBase (q := q) A)
          (fun u =>
            η * longCodePaperRealActiveScaledCoeff (q := q) η A u) y| ^ (3 : ℕ)) := by
          refine Gaussian.gaussianMean_eq_of_pointwise ?_
          intro y
          have hcombo :
              longCodePaperRealGaussianAffineCombo (q := q)
                (longCodePaperRealActiveBase (q := q) A)
                (fun u => longCodePaperRealActiveCoeff (q := q) A u) y
                =
              longCodePaperRealGaussianAffineCombo (q := q)
                (longCodePaperRealActiveBase (q := q) A)
                (fun u => η * longCodePaperRealActiveScaledCoeff (q := q) η A u) y := by
            unfold longCodePaperRealGaussianAffineCombo longCodePaperRealGaussianLinearCombo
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

/-- The second moment of the Gaussian affine function `Re A_0 + ∑_u (c_u / η) g_u` is the scaled
square mass of `A`. -/
theorem gaussianMean_sq_affine_of_activeChar_eq_scaledSqMass
    {q : ℕ} [NeZero q] {η : ℝ}
    (A : LongCodeValue q → ℂ) :
    Gaussian.gaussianMean (localPaperRealActiveGaussianDim q)
      (fun y =>
        (longCodePaperRealGaussianAffineCombo (q := q)
          (longCodePaperRealActiveBase (q := q) A)
          (longCodePaperRealActiveScaledCoeff (q := q) η A) y) ^ (2 : ℕ))
      =
    longCodePaperRealActiveScaledSqMass (q := q) η A := by
  let n := localPaperRealActiveGaussianDim q
  let a0 : ℝ := longCodePaperRealActiveBase (q := q) A
  let c0 : LongCodePaperRealCoord q → ℝ :=
    longCodePaperRealActiveScaledCoeff (q := q) η A
  let a : Fin n → ℝ := fun j => c0 ((localPaperRealActiveGaussianEquiv q).symm j)
  let lin : (Fin n → ℝ) → ℝ := fun y =>
    longCodePaperRealGaussianLinearCombo (q := q) c0 y
  have hlinear (y : Fin n → ℝ) :
      lin y = Gaussian.linearFunctional a y := by
    let y0 : Fin (longCodePaperRealActiveGaussianDim q) → ℝ := y
    exact longCodePaperRealGaussianLinearCombo_eq_linearFunctional
      (q := q) c0 y0
  have hlin :
      Gaussian.gaussianMean n
        lin
        = 0 := by
    calc
      Gaussian.gaussianMean n
        lin
          =
      Gaussian.gaussianMean n (fun y => Gaussian.linearFunctional a y) := by
            refine Gaussian.gaussianMean_eq_of_pointwise ?_
            intro y
            exact hlinear y
      _ = 0 := by
            unfold Gaussian.gaussianMean
            change
              (∫ z : Fin n → ℝ, ∑ i : Fin n, a i * z i ∂Gaussian.gaussianPi n) = 0
            calc
              (∫ z : Fin n → ℝ, ∑ i : Fin n, a i * z i ∂Gaussian.gaussianPi n)
                  =
              ∑ i : Fin n, ∫ z : Fin n → ℝ, a i * z i ∂Gaussian.gaussianPi n := by
                    simpa using
                      (MeasureTheory.integral_finsetSum (μ := Gaussian.gaussianPi n)
                        (s := Finset.univ) (f := fun i z => a i * z i) (by
                          intro i hi
                          have hint_i :
                              Integrable (fun z : Fin n → ℝ => z i) (Gaussian.gaussianPi n) := by
                            simpa [Gaussian.gaussianPi] using
                              (MeasureTheory.integrable_comp_eval
                                (μ := fun _ : Fin n => gaussianReal 0 1) (i := i)
                                (f := id) integrable_id_gaussianReal01)
                          exact hint_i.const_mul (a i)))
              _ = 0 := by
                    refine Finset.sum_eq_zero ?_
                    intro i hi
                    calc
                      ∫ z : Fin n → ℝ, a i * z i ∂Gaussian.gaussianPi n
                          =
                      a i * ∫ z : Fin n → ℝ, z i ∂Gaussian.gaussianPi n := by
                            rw [MeasureTheory.integral_const_mul]
                      _ = 0 := by
                            rw [Gaussian.Multilinear.integral_pi_apply_gaussianPi]
                            ring
  have hsq :
      Gaussian.gaussianMean n
        (fun y => (lin y) ^ (2 : ℕ))
        =
      ∑ u : LongCodePaperRealCoord q, (c0 u) ^ (2 : ℕ) := by
    calc
      Gaussian.gaussianMean n
        (fun y => (lin y) ^ (2 : ℕ))
          =
      Gaussian.gaussianMean n (fun y => (Gaussian.linearFunctional a y) ^ (2 : ℕ)) := by
            refine Gaussian.gaussianMean_eq_of_pointwise ?_
            intro y
            exact congrArg (fun t : ℝ => t ^ (2 : ℕ)) (hlinear y)
      _ = ∑ j : Fin n, (a j) ^ (2 : ℕ) := by
            simpa using gaussianMean_sq_linearFunctional (n := n) a
      _ = ∑ u : LongCodePaperRealCoord q, (c0 u) ^ (2 : ℕ) := by
            exact (Fintype.sum_equiv (localPaperRealActiveGaussianEquiv q)
              (fun u : LongCodePaperRealCoord q => (c0 u) ^ (2 : ℕ))
              (fun j : Fin n => (a j) ^ (2 : ℕ))
              (by
                intro u
                simp [a, n])).symm
  have hlin_int :
      Integrable lin (Gaussian.gaussianPi n) := by
    refine (Gaussian.integrable_linearFunctional a).congr ?_
    filter_upwards with y
    exact (hlinear y).symm
  have hsq_int :
      Integrable (fun y => (lin y) ^ (2 : ℕ)) (Gaussian.gaussianPi n) := by
    refine (Gaussian.integrable_sq_linearFunctional a).congr ?_
    filter_upwards with y
    exact congrArg (fun t : ℝ => t ^ (2 : ℕ)) (hlinear y).symm
  have hcross0 :
      Gaussian.gaussianMean n (fun y => lin y * (2 * a0)) = 0 := by
    rw [gaussianMean_mul_const, hlin]
    ring
  calc
    Gaussian.gaussianMean n
      (fun y =>
        (longCodePaperRealGaussianAffineCombo (q := q) a0 c0 y) ^ (2 : ℕ))
        =
    Gaussian.gaussianMean n
      (fun y => a0 ^ (2 : ℕ) + lin y * (2 * a0) + (lin y) ^ (2 : ℕ)) := by
          refine Gaussian.gaussianMean_eq_of_pointwise ?_
          intro y
          simp [lin, longCodePaperRealGaussianAffineCombo, pow_two]
          ring
    _ =
    Gaussian.gaussianMean n (fun _ : Fin n → ℝ => a0 ^ (2 : ℕ)) +
      (Gaussian.gaussianMean n (fun y => lin y * (2 * a0)) +
        Gaussian.gaussianMean n (fun y => (lin y) ^ (2 : ℕ))) := by
          have hsplit :
              (fun y : Fin n → ℝ => a0 ^ (2 : ℕ) + lin y * (2 * a0) + (lin y) ^ (2 : ℕ))
                =
              (fun _ : Fin n → ℝ => a0 ^ (2 : ℕ)) +
                ((fun y => lin y * (2 * a0)) + fun y => (lin y) ^ (2 : ℕ)) := by
            funext y
            simp [Pi.add_apply]
            ring
          rw [hsplit]
          unfold Gaussian.gaussianMean _root_.gaussianMean
          change
            (∫ x : Fin n → ℝ,
              ((fun _ : Fin n → ℝ => a0 ^ (2 : ℕ)) +
                ((fun y => lin y * (2 * a0)) + fun y => (lin y) ^ (2 : ℕ))) x
                ∂Gaussian.gaussianPi n)
              =
            (∫ x : Fin n → ℝ, (fun _ : Fin n → ℝ => a0 ^ (2 : ℕ)) x ∂Gaussian.gaussianPi n) +
              ((∫ x : Fin n → ℝ, (fun y => lin y * (2 * a0)) x ∂Gaussian.gaussianPi n) +
                ∫ x : Fin n → ℝ, (fun y => (lin y) ^ (2 : ℕ)) x ∂Gaussian.gaussianPi n)
          have hadd1 :
              (∫ x : Fin n → ℝ,
                ((fun _ : Fin n → ℝ => a0 ^ (2 : ℕ)) +
                  ((fun y => lin y * (2 * a0)) + fun y => (lin y) ^ (2 : ℕ))) x
                  ∂Gaussian.gaussianPi n)
                =
              (∫ x : Fin n → ℝ, (fun _ : Fin n → ℝ => a0 ^ (2 : ℕ)) x ∂Gaussian.gaussianPi n) +
                ∫ x : Fin n → ℝ,
                  (((fun y => lin y * (2 * a0)) + fun y => (lin y) ^ (2 : ℕ))) x
                    ∂Gaussian.gaussianPi n := by
            simpa [Gaussian.gaussianPi] using
              (MeasureTheory.integral_add
                (integrable_const (a0 ^ (2 : ℕ)))
                ((hlin_int.mul_const (2 * a0)).add hsq_int))
          have hadd2 :
              (∫ x : Fin n → ℝ,
                (((fun y => lin y * (2 * a0)) + fun y => (lin y) ^ (2 : ℕ))) x
                  ∂Gaussian.gaussianPi n)
                =
              (∫ x : Fin n → ℝ, (fun y => lin y * (2 * a0)) x ∂Gaussian.gaussianPi n) +
                ∫ x : Fin n → ℝ, (fun y => (lin y) ^ (2 : ℕ)) x ∂Gaussian.gaussianPi n := by
            simpa [Gaussian.gaussianPi] using
              MeasureTheory.integral_add (hlin_int.mul_const (2 * a0)) hsq_int
          rw [hadd1, hadd2]
    _ =
    Gaussian.gaussianMean n (fun _ : Fin n → ℝ => a0 ^ (2 : ℕ)) +
      Gaussian.gaussianMean n (fun y => lin y * (2 * a0)) +
      Gaussian.gaussianMean n (fun y => (lin y) ^ (2 : ℕ)) := by
          ring
    _ = a0 ^ (2 : ℕ) + 0 + ∑ u : LongCodePaperRealCoord q, (c0 u) ^ (2 : ℕ) := by
          rw [show Gaussian.gaussianMean n (fun _ : Fin n → ℝ => a0 ^ (2 : ℕ)) = a0 ^ (2 : ℕ) by
                unfold Gaussian.gaussianMean _root_.gaussianMean
                simp]
          rw [hcross0, hsq]
    _ = a0 ^ (2 : ℕ) + ∑ u : LongCodePaperRealCoord q, (c0 u) ^ (2 : ℕ) := by
          ring
    _ = longCodePaperRealActiveScaledSqMass (q := q) η A := by
          rfl

/-- The real part of `∑_b A_b G_k(b, y)`, with real-basis Gaussian factors in place of characters,
is the Gaussian affine function `Re A_0 + ∑_u c_u y_{k,u}` of the slice of `y` at coordinate `k`,
with `c = longCodePaperRealActiveCoeff A`. -/
theorem re_sum_mul_longCodePaperRealGaussianFactor_eq_affine
    {q R : ℕ} [NeZero q]
    (A : LongCodeValue q → ℂ)
    (k : Fin R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    Complex.re
      (∑ b : LongCodeValue q,
        A b * longCodePaperRealGaussianFactor (q := q) (R := R) (fun _ => b) k y)
      =
    longCodePaperRealGaussianAffineCombo (q := q)
      (longCodePaperRealActiveBase (q := q) A)
      (longCodePaperRealActiveCoeff (q := q) A)
      (longCodePaperRealActiveSlice (q := q) (R := R) k y) := by
  classical
  unfold longCodePaperRealGaussianAffineCombo
    longCodePaperRealGaussianLinearCombo
    longCodePaperRealActiveBase longCodePaperRealActiveCoeff
  have hsplit :
      ∑ b : LongCodeValue q,
        A b * longCodePaperRealGaussianFactor (q := q) (R := R) (fun _ => b) k y
        =
      A 0 + Finset.sum (Finset.univ.filter (fun b : LongCodeValue q => b ≠ 0))
        (fun b => A b * longCodePaperRealGaussianFactor (q := q) (R := R) (fun _ => b) k y) := by
    have hsplit' :
        ∑ b : LongCodeValue q,
          A b * longCodePaperRealGaussianFactor (q := q) (R := R) (fun _ => b) k y
          =
        Finset.sum (Finset.univ.filter (fun b : LongCodeValue q => b = 0))
          (fun b => A b * longCodePaperRealGaussianFactor (q := q) (R := R) (fun _ => b) k y)
          +
        Finset.sum (Finset.univ.filter (fun b : LongCodeValue q => b ≠ 0))
          (fun b => A b * longCodePaperRealGaussianFactor (q := q) (R := R) (fun _ => b) k y) := by
      simpa using
        (Finset.sum_filter_add_sum_filter_not
          (s := Finset.univ)
          (p := fun b : LongCodeValue q => b = 0)
          (f := fun b => A b * longCodePaperRealGaussianFactor (q := q) (R := R) (fun _ => b) k y)).symm
    rw [hsplit']
    have hzero :
        Finset.sum (Finset.univ.filter (fun b : LongCodeValue q => b = 0))
          (fun b => A b * longCodePaperRealGaussianFactor (q := q) (R := R) (fun _ => b) k y)
          =
        A 0 := by
      rw [Finset.sum_eq_single 0]
      · simp [longCodePaperRealGaussianFactor]
      · intro b hb hne
        exact (hne (Finset.mem_filter.mp hb).2).elim
      · simp [longCodePaperRealGaussianFactor]
    rw [hzero]
  rw [hsplit]
  rw [Complex.add_re]
  congr 1
  have hfilter :
      Finset.sum (Finset.univ.filter (fun b : LongCodeValue q => b ≠ 0))
        (fun b => A b * longCodePaperRealGaussianFactor (q := q) (R := R) (fun _ => b) k y)
        =
      ∑ b : LongCodeValue q,
        if hb : b ≠ 0 then
          A b * longCodePaperRealGaussianFactor (q := q) (R := R) (fun _ => b) k y
        else
          0 := by
    simpa using
      (Finset.sum_filter
        (s := Finset.univ)
        (p := fun b : LongCodeValue q => b ≠ 0)
        (f := fun b =>
          A b * longCodePaperRealGaussianFactor (q := q) (R := R) (fun _ => b) k y))
  rw [hfilter]
  rw [Complex.map_sum]
  calc
    ∑ b : LongCodeValue q,
      Complex.re
        (if hb : b ≠ 0 then
          A b * longCodePaperRealGaussianFactor (q := q) (R := R) (fun _ => b) k y
        else
          0)
        =
    ∑ b : LongCodeValue q,
      if hb : b ≠ 0 then
        ∑ u : LongCodePaperRealCoord q,
          longCodePaperRealCoordCoeffOfChar (q := q) b hb (A b) u *
            (longCodePaperRealActiveSlice (q := q) (R := R) k y)
              ((localPaperRealActiveGaussianEquiv q) u)
      else
        0 := by
          refine Finset.sum_congr rfl ?_
          intro b hb
          by_cases hb0 : b ≠ 0
          · have hslice :
                (∑ u : LongCodePaperRealCoord q,
                  longCodePaperRealCoordCoeffOfChar (q := q) b hb0 (A b) u *
                    y ((longCodePaperRealGaussianEquiv q R) (k, u)))
                  =
                ∑ u : LongCodePaperRealCoord q,
                  longCodePaperRealCoordCoeffOfChar (q := q) b hb0 (A b) u *
                    (longCodePaperRealActiveSlice (q := q) (R := R) k y)
                      ((localPaperRealActiveGaussianEquiv q) u) := by
                  refine Finset.sum_congr rfl ?_
                  intro u hu
                  have hcoord :
                      (longCodePaperRealActiveGaussianEquiv q).symm
                          ((localPaperRealActiveGaussianEquiv q) u)
                        = u := by
                    unfold longCodePaperRealActiveGaussianEquiv
                      localPaperRealActiveGaussianEquiv
                    exact Equiv.symm_apply_apply (Fintype.equivFin (LongCodePaperRealCoord q)) u
                  simp [longCodePaperRealActiveSlice, hcoord]
            simpa [hb0] using
              Eq.trans
                (re_mul_longCodePaperRealGaussianFactor_eq_sum_realCoords_of_nonzero
                  (q := q) (R := R) b hb0 (A b) k y)
                hslice
          · simp [hb0]
    _ =
    ∑ u : LongCodePaperRealCoord q,
      (∑ b : LongCodeValue q,
        if hb : b ≠ 0 then
          longCodePaperRealCoordCoeffOfChar (q := q) b hb (A b) u
        else
          0) *
        (longCodePaperRealActiveSlice (q := q) (R := R) k y)
          ((localPaperRealActiveGaussianEquiv q) u) := by
          have hswap₁ :
              (∑ b : LongCodeValue q,
                if hb : b ≠ 0 then
                  ∑ u : LongCodePaperRealCoord q,
                    longCodePaperRealCoordCoeffOfChar (q := q) b hb (A b) u *
                      (longCodePaperRealActiveSlice (q := q) (R := R) k y)
                        ((localPaperRealActiveGaussianEquiv q) u)
                else
                  0)
                =
              ∑ b : LongCodeValue q,
                ∑ u : LongCodePaperRealCoord q,
                  (if hb : b ≠ 0 then
                    longCodePaperRealCoordCoeffOfChar (q := q) b hb (A b) u
                  else
                    0) *
                    (longCodePaperRealActiveSlice (q := q) (R := R) k y)
                      ((localPaperRealActiveGaussianEquiv q) u) := by
            refine Finset.sum_congr rfl ?_
            intro b hb
            by_cases hb0 : b ≠ 0 <;> simp [hb0]
          have hswap₂ :
              (∑ b : LongCodeValue q,
                ∑ u : LongCodePaperRealCoord q,
                  (if hb : b ≠ 0 then
                    longCodePaperRealCoordCoeffOfChar (q := q) b hb (A b) u
                  else
                    0) *
                    (longCodePaperRealActiveSlice (q := q) (R := R) k y)
                      ((localPaperRealActiveGaussianEquiv q) u))
                =
              ∑ u : LongCodePaperRealCoord q,
                ∑ b : LongCodeValue q,
                  (if hb : b ≠ 0 then
                    longCodePaperRealCoordCoeffOfChar (q := q) b hb (A b) u
                  else
                    0) *
                    (longCodePaperRealActiveSlice (q := q) (R := R) k y)
                      ((localPaperRealActiveGaussianEquiv q) u) := by
            simpa using
              (Finset.sum_comm
                (s := Finset.univ)
                (t := Finset.univ)
                (f := fun b u =>
                  (if hb : b ≠ 0 then
                    longCodePaperRealCoordCoeffOfChar (q := q) b hb (A b) u
                  else
                    0) *
                    (longCodePaperRealActiveSlice (q := q) (R := R) k y)
                      ((localPaperRealActiveGaussianEquiv q) u)))
          have hswap₃ :
              (∑ u : LongCodePaperRealCoord q,
                ∑ b : LongCodeValue q,
                  (if hb : b ≠ 0 then
                    longCodePaperRealCoordCoeffOfChar (q := q) b hb (A b) u
                  else
                    0) *
                    (longCodePaperRealActiveSlice (q := q) (R := R) k y)
                      ((localPaperRealActiveGaussianEquiv q) u))
                =
              ∑ u : LongCodePaperRealCoord q,
                (∑ b : LongCodeValue q,
                  if hb : b ≠ 0 then
                    longCodePaperRealCoordCoeffOfChar (q := q) b hb (A b) u
                  else
                    0) *
                  (longCodePaperRealActiveSlice (q := q) (R := R) k y)
                    ((localPaperRealActiveGaussianEquiv q) u) := by
            refine Finset.sum_congr rfl ?_
            intro u hu
            rw [← Finset.sum_mul]
          exact hswap₁.trans (hswap₂.trans hswap₃)

theorem re_sum_mul_longCodePaperRealGaussianFactor_eq_scaledAffine
    {q R : ℕ} [NeZero q] (η : ℝ)
    (A : LongCodeValue q → ℂ)
    (k : Fin R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    Complex.re
      (∑ b : LongCodeValue q,
        longCodePaperRealActiveUnscaled (q := q) η A b *
          longCodePaperRealGaussianFactor (q := q) (R := R) (fun _ => b) k y)
      =
    longCodePaperRealGaussianAffineCombo (q := q)
      (longCodePaperRealActiveBase (q := q) A)
      (longCodePaperRealActiveScaledCoeff (q := q) η A)
      (longCodePaperRealActiveSlice (q := q) (R := R) k y) := by
  simpa [longCodePaperRealActiveBase_unscaled, longCodePaperRealActiveCoeff_unscaled] using
    re_sum_mul_longCodePaperRealGaussianFactor_eq_affine
      (q := q) (R := R) (longCodePaperRealActiveUnscaled (q := q) η A) k y

theorem gaussianMean_sq_re_sum_mul_longCodePaperRealGaussianFactor_unscaled_eq_scaledSqMass
    {q R : ℕ} [NeZero q]
    (η : ℝ)
    (A : LongCodeValue q → ℂ)
    (k : Fin (R + 1))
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
        (Complex.re
          (∑ b : LongCodeValue q,
            longCodePaperRealActiveUnscaled (q := q) η A b *
              longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y))
          ^ (2 : ℕ))
      =
    longCodePaperRealActiveScaledSqMass (q := q) η A := by
  let yr : longCodePaperRealInactiveIndex q (R + 1) k → ℝ := fun i =>
    yt ((longCodePaperRealGaussianEquiv q R)
      (((finSuccAboveEquiv k).symm ⟨i.1.1, i.2⟩, i.1.2)))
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
        (Complex.re
          (∑ b : LongCodeValue q,
            longCodePaperRealActiveUnscaled (q := q) η A b *
              longCodePaperRealGaussianFactor (q := q) (R := R + 1) (fun _ => b) k y))
          ^ (2 : ℕ))
        =
    Gaussian.gaussianMean (longCodePaperRealActiveGaussianDim q)
      (fun yk =>
        (longCodePaperRealGaussianAffineCombo (q := q)
          (longCodePaperRealActiveBase (q := q) A)
          (longCodePaperRealActiveScaledCoeff (q := q) η A)
          (fun j => yk j)) ^ (2 : ℕ)) := by
          refine Gaussian.gaussianMean_eq_of_pointwise ?_
          intro yk
          let y :=
            longCodePaperRealSplitAssemble (q := q) (R := R + 1) k
              (fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
              yr
          have hy :
              longCodePaperRealActiveSlice (q := q) (R := R + 1) k y = fun j => yk j := by
            funext j
            unfold longCodePaperRealActiveSlice
            unfold y
            rw [longCodePaperRealSplitAssemble_apply_active
              (q := q) (R := R + 1) (k := k)
              (ya := fun u => yk ((localPaperRealActiveGaussianEquiv q) u))
              (yr := yr)
              (u := (longCodePaperRealActiveGaussianEquiv q).symm j)]
            unfold longCodePaperRealActiveGaussianEquiv
              localPaperRealActiveGaussianEquiv
            exact congrArg yk
              (Equiv.apply_symm_apply (Fintype.equivFin (LongCodePaperRealCoord q)) j)
          change
            (Complex.re
              (∑ b : LongCodeValue q,
                longCodePaperRealActiveUnscaled (q := q) η A b *
                  longCodePaperRealGaussianFactor
                    (q := q) (R := R + 1) (fun _ => b) k y)) ^ (2 : ℕ)
              =
            (longCodePaperRealGaussianAffineCombo (q := q)
              (longCodePaperRealActiveBase (q := q) A)
              (longCodePaperRealActiveScaledCoeff (q := q) η A)
              (fun j => yk j)) ^ (2 : ℕ)
          rw [re_sum_mul_longCodePaperRealGaussianFactor_eq_scaledAffine
            (q := q) (R := R + 1) η A k y, hy]
          rfl
    _ = longCodePaperRealActiveScaledSqMass (q := q) η A := by
          exact gaussianMean_sq_affine_of_activeChar_eq_scaledSqMass (q := q) (η := η) A

theorem conj_sum_mul_longCodePaperRealGaussianFactor_of_symm
    {q R : ℕ} [NeZero q]
    (A : LongCodeValue q → ℂ)
    (hA : ∀ b, A (-b) = Complex.conj (A b))
    (k : Fin R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    Complex.conj
      (∑ b : LongCodeValue q,
        A b * longCodePaperRealGaussianFactor (q := q) (R := R) (fun _ => b) k y)
      =
    ∑ b : LongCodeValue q,
      A b * longCodePaperRealGaussianFactor (q := q) (R := R) (fun _ => b) k y := by
  classical
  rw [Complex.conj_sum]
  refine Finset.sum_bij (fun b _ => -b) ?_ ?_ ?_ ?_
  · intro b hb
    simp
  · intro b hb b' hb' hEq
    simpa using congrArg Neg.neg hEq
  · intro b hb
    refine ⟨-b, by simp, by simp⟩
  · intro b hb
    calc
      Complex.conj
          (A b * longCodePaperRealGaussianFactor (q := q) (R := R) (fun _ => b) k y)
          =
      Complex.conj (A b) *
          Complex.conj
            (longCodePaperRealGaussianFactor (q := q) (R := R) (fun _ => b) k y) := by
            rw [Complex.conj_mul]
      _ = A (-b) *
          Complex.conj
            (longCodePaperRealGaussianFactor (q := q) (R := R) (fun _ => b) k y) := by
            rw [hA]
      _ = A (-b) *
          longCodePaperRealGaussianFactor (q := q) (R := R) (fun _ => -b) k y := by
            congr 1
            calc
              conj (longCodePaperRealGaussianFactor
                  (q := q) (R := R) (fun _ => b) k y)
                  =
                longCodePaperRealGaussianFactor
                  (q := q) (R := R) (-fun _ : Fin R => b) k y := by
                  exact
                    (longCodePaperRealGaussianFactor_neg_eq_conj
                      (q := q) (R := R) (fun _ => b) k y).symm
              _ =
                longCodePaperRealGaussianFactor
                  (q := q) (R := R) (fun _ : Fin R => -b) k y := by
                  congr

theorem sum_mul_longCodePaperRealGaussianFactor_im_eq_zero_of_symm
    {q R : ℕ} [NeZero q]
    (A : LongCodeValue q → ℂ)
    (hA : ∀ b, A (-b) = Complex.conj (A b))
    (k : Fin R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    (∑ b : LongCodeValue q,
      A b * longCodePaperRealGaussianFactor (q := q) (R := R) (fun _ => b) k y).im = 0 := by
  have hz : conj
      (∑ b : LongCodeValue q,
        A b * longCodePaperRealGaussianFactor (q := q) (R := R) (fun _ => b) k y)
      =
      ∑ b : LongCodeValue q,
        A b * longCodePaperRealGaussianFactor (q := q) (R := R) (fun _ => b) k y := by
    simpa [Complex.conj] using
      conj_sum_mul_longCodePaperRealGaussianFactor_of_symm (q := q) (R := R) A hA k y
  exact Complex.conj_eq_iff_im.mp hz

/-- If `A_{-b} = conj A_b`, the Gaussian-factor sum `∑_b A_b G_k(b, y)` is real, so its absolute
value is the absolute value of its real part. -/
theorem abs_sum_mul_longCodePaperRealGaussianFactor_eq_abs_re_of_symm
    {q R : ℕ} [NeZero q]
    (A : LongCodeValue q → ℂ)
    (hA : ∀ b, A (-b) = Complex.conj (A b))
    (k : Fin R)
    (y : Fin (longCodePaperRealGaussianDim q R) → ℝ) :
    Complex.abs
      (∑ b : LongCodeValue q,
        A b * longCodePaperRealGaussianFactor (q := q) (R := R) (fun _ => b) k y)
      =
    |Complex.re
      (∑ b : LongCodeValue q,
        A b * longCodePaperRealGaussianFactor (q := q) (R := R) (fun _ => b) k y)| := by
  let z : ℂ :=
    ∑ b : LongCodeValue q,
      A b * longCodePaperRealGaussianFactor (q := q) (R := R) (fun _ => b) k y
  have hz : z = (Complex.re z : ℂ) := by
    apply Complex.ext
    · simp [z]
    · simpa [z] using
        sum_mul_longCodePaperRealGaussianFactor_im_eq_zero_of_symm
          (q := q) (R := R) A hA k y
  change Complex.abs z = |Complex.re z|
  rw [hz]
  simp [Complex.abs, Real.norm_eq_abs]

end

end
end UniqueGames
