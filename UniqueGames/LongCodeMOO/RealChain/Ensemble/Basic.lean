import UniqueGames.LongCode.Fourier
import UniqueGames.LongCodeMOO.Coordinates.Concrete.Local
import Slice.BlockBump.AvgMinTail

/-!
# A real orthonormal basis for functions on `ℤ/q`

The invariance principle of Mossel, O'Donnell and Oleszkiewicz is stated for real orthonormal
ensembles on each finite probability space `Ω_i`. The additive characters of `ℤ/q` are complex,
and keeping only their real parts loses the imaginary contribution needed to match second moments
exactly.

This file builds `q - 1` real-valued functions on the uniform space `LongCodeValue q` by pairing
each nonzero character with its negative:

* a self-inverse character (`a = -a`) contributes its real part, which is already real-valued;
* a pair `{a, -a}` with `a ≠ -a` contributes `√2 Re χ_a` and `√2 Im χ_a`.

The main results are that these functions have mean zero, unit second moment, and are pairwise
orthogonal, so they form an orthonormal basis of the mean-zero functions (the spanning statement
follows by counting and is not stated separately).
-/

namespace UniqueGames
section

open scoped BigOperators
open scoped ComplexConjugate
open AddChar

noncomputable section

/-- The position of `a` in the enumeration `Fintype.equivFin` of `LongCodeValue q`; used to pick
one representative from each pair `{a, -a}`. -/
def longCodeValueRank
    (q : ℕ) [NeZero q] (a : LongCodeValue q) : ℕ :=
  (Fintype.equivFin (LongCodeValue q) a).1

/-- The labels of the real basis: nonzero values `a` that come no later than `-a` in the
enumeration `longCodeValueRank`, one from each pair `{a, -a}`. -/
abbrev LongCodePaperRealLabel (q : ℕ) [NeZero q] :=
  {a : LongCodeValue q // a ≠ 0 ∧ longCodeValueRank q a ≤ longCodeValueRank q (-a)}

/-- The additive character `χ_a(x) = e^{2πi a x / q}` of `ℤ/q`. -/
def longCodeValueChar
    {q : ℕ} [NeZero q] (a x : LongCodeValue q) : ℂ :=
  ZMod.stdAddChar (N := q) (a * x)

/-- The uniform average of a complex-valued function on `LongCodeValue q`. -/
def longCodeValueCavg
    {q : ℕ} [NeZero q] (f : LongCodeValue q → ℂ) : ℂ :=
  ((Fintype.card (LongCodeValue q) : ℂ)⁻¹) * ∑ x, f x

lemma longCodeValueCavg_re
    {q : ℕ} [NeZero q] (f : LongCodeValue q → ℂ) :
    (longCodeValueCavg f).re = Probability.avg (fun x : LongCodeValue q => (f x).re) := by
  unfold longCodeValueCavg Probability.avg
  simp [Complex.mul_re, div_eq_mul_inv, mul_assoc, mul_comm]
  have hq : (q : ℝ) ≠ 0 := by
    exact_mod_cast (NeZero.ne q)
  field_simp [hq]

lemma longCodeValueCavg_im
    {q : ℕ} [NeZero q] (f : LongCodeValue q → ℂ) :
    (longCodeValueCavg f).im = Probability.avg (fun x : LongCodeValue q => (f x).im) := by
  unfold longCodeValueCavg Probability.avg
  simp [Complex.mul_im, div_eq_mul_inv, mul_assoc, mul_comm]
  have hq : (q : ℝ) ≠ 0 := by
    exact_mod_cast (NeZero.ne q)
  field_simp [hq]

/-- The first real basis function of label `a`: `Re χ_a` if `a = -a`, and `√2 Re χ_a` otherwise. -/
def longCodePaperRealBasisRe
    {q : ℕ} [NeZero q] (a : LongCodePaperRealLabel q) (x : LongCodeValue q) : ℝ :=
  if _hself : a.1 = -a.1 then
    Complex.re (longCodeValueChar a.1 x)
  else
    Real.sqrt 2 * Complex.re (longCodeValueChar a.1 x)

/-- The second real basis function of label `a`: `0` if `a = -a`, and `√2 Im χ_a` otherwise. -/
def longCodePaperRealBasisIm
    {q : ℕ} [NeZero q] (a : LongCodePaperRealLabel q) (x : LongCodeValue q) : ℝ :=
  if _hself : a.1 = -a.1 then
    0
  else
    Real.sqrt 2 * Complex.im (longCodeValueChar a.1 x)

lemma longCodeValueChar_neg
    {q : ℕ} [NeZero q] (a x : LongCodeValue q) :
    longCodeValueChar (-a) x = conj (longCodeValueChar a x) := by
  unfold longCodeValueChar
  rw [← AddChar.map_neg_eq_conj]
  congr 1
  ring

lemma avg_longCodeValueChar_eq_ite
    {q : ℕ} [NeZero q] (a : LongCodeValue q) :
    longCodeValueCavg (fun x : LongCodeValue q => longCodeValueChar a x) =
      if a = 0 then (1 : ℂ) else 0 := by
  unfold longCodeValueCavg longCodeValueChar
  rw [sum_stdAddChar_mul_eq_ite]
  split_ifs <;> simp

lemma avg_longCodeValueChar_eq_zero_of_ne_zero
    {q : ℕ} [NeZero q] {a : LongCodeValue q} (ha : a ≠ 0) :
    longCodeValueCavg (fun x : LongCodeValue q => longCodeValueChar a x) = 0 := by
  rw [avg_longCodeValueChar_eq_ite]
  simp [ha]

lemma longCodePaperRealLabel.eq_of_neg_eq
    {q : ℕ} [NeZero q] {a b : LongCodePaperRealLabel q}
    (hab : a.1 = -b.1) : a = b := by
  have hba : b.1 = -a.1 := by simp [hab]
  have hle1 : longCodeValueRank q a.1 ≤ longCodeValueRank q b.1 := by
    simpa [hab] using a.2.2
  have hle2 : longCodeValueRank q b.1 ≤ longCodeValueRank q a.1 := by
    simpa [hba] using b.2.2
  have hrank : longCodeValueRank q a.1 = longCodeValueRank q b.1 := le_antisymm hle1 hle2
  have hval :
      a.1 = b.1 := by
    exact (Fintype.equivFin (LongCodeValue q)).injective (Fin.ext hrank)
  exact Subtype.ext hval

lemma longCodePaperRealLabel.ne_neg
    {q : ℕ} [NeZero q] {a b : LongCodePaperRealLabel q} (hab : a ≠ b) :
    a.1 ≠ -b.1 := by
  intro hneg
  exact hab (longCodePaperRealLabel.eq_of_neg_eq (q := q) hneg)

lemma avg_longCodeValueChar_mul_eq_ite_neg
    {q : ℕ} [NeZero q] (a b : LongCodeValue q) :
    longCodeValueCavg (fun x : LongCodeValue q => longCodeValueChar a x * longCodeValueChar b x) =
    if a = -b then (1 : ℂ) else 0 := by
  have hpoint :
      (fun x : LongCodeValue q => longCodeValueChar a x * longCodeValueChar b x)
        =
      fun x : LongCodeValue q => longCodeValueChar (a + b) x := by
    funext x
    unfold longCodeValueChar
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [hpoint]
  rw [avg_longCodeValueChar_eq_ite]
  by_cases h : a = -b
  · have : a + b = 0 := by simpa using eq_neg_iff_add_eq_zero.mp h
    simp [h]
  · have : a + b ≠ 0 := by
      intro hab
      apply h
      exact eq_neg_iff_add_eq_zero.mpr hab
    simp [h, this]

lemma avg_longCodeValueChar_mul_conj_eq_ite
    {q : ℕ} [NeZero q] (a b : LongCodeValue q) :
    longCodeValueCavg (fun x : LongCodeValue q => longCodeValueChar a x * conj (longCodeValueChar b x)) =
    if a = b then (1 : ℂ) else 0 := by
  rw [show (fun x : LongCodeValue q =>
      longCodeValueChar a x * conj (longCodeValueChar b x))
      =
    fun x : LongCodeValue q => longCodeValueChar (a - b) x by
      funext x
      rw [← longCodeValueChar_neg (q := q) b x]
      unfold longCodeValueChar
      rw [show (a - b) * x = a * x + (-b) * x by ring]
      rw [AddChar.map_add_eq_mul]]
  rw [avg_longCodeValueChar_eq_ite]
  by_cases h : a = b
  · simp [h]
  · have hne : a - b ≠ 0 := by
      intro hab
      exact h (sub_eq_zero.mp hab)
    simp [h, hne]

lemma avg_re_sq_longCodeValueChar
    {q : ℕ} [NeZero q] {a : LongCodeValue q} (ha : a ≠ -a) :
    Probability.avg (fun x : LongCodeValue q => (Complex.re (longCodeValueChar a x)) ^ 2) = 1 / 2 := by
  have hsq :
      longCodeValueCavg (fun x : LongCodeValue q => (longCodeValueChar a x) ^ 2) = 0 := by
    have h2a : a + a ≠ 0 := by
      intro hzero
      exact ha (eq_neg_iff_add_eq_zero.mpr hzero)
    rw [show (fun x : LongCodeValue q => (longCodeValueChar a x) ^ 2)
        =
      (fun x : LongCodeValue q => longCodeValueChar (a + a) x) by
        funext x
        unfold longCodeValueChar
        rw [pow_two, ← AddChar.map_add_eq_mul]
        congr 1
        ring]
    rw [avg_longCodeValueChar_eq_zero_of_ne_zero]
    exact h2a
  have hnorm :
      Probability.avg (fun x : LongCodeValue q =>
        (Complex.re (longCodeValueChar a x)) ^ 2 + (Complex.im (longCodeValueChar a x)) ^ 2) = 1 := by
    calc
      Probability.avg (fun x : LongCodeValue q =>
          (Complex.re (longCodeValueChar a x)) ^ 2 + (Complex.im (longCodeValueChar a x)) ^ 2)
        = Probability.avg (fun x : LongCodeValue q => Complex.normSq (longCodeValueChar a x)) := by
            refine Probability.avg_eq_of_const ?_
            intro x
            simp [Complex.normSq, pow_two]
      _ = Probability.avg (fun _ : LongCodeValue q => (1 : ℝ)) := by
            refine Probability.avg_eq_of_const ?_
            intro x
            unfold longCodeValueChar
            have hnorm1 : Complex.normSq (ZMod.stdAddChar (N := q) (a * x)) = 1 := by
              rw [ZMod.stdAddChar_apply]
              simp
            rw [Complex.normSq_apply] at hnorm1
            exact hnorm1
      _ = 1 := by simp [Probability.avg]
  have hsq_re :
      Probability.avg (fun x : LongCodeValue q =>
        (Complex.re (longCodeValueChar a x)) ^ 2 - (Complex.im (longCodeValueChar a x)) ^ 2) = 0 := by
    have hsqr := congrArg Complex.re hsq
    rw [longCodeValueCavg_re] at hsqr
    simpa [pow_two, sub_eq_add_neg, Complex.mul_re, Complex.mul_im] using hsqr
  have hadd :
      Probability.avg (fun x : LongCodeValue q =>
        (Complex.re (longCodeValueChar a x)) ^ 2 + (Complex.im (longCodeValueChar a x)) ^ 2)
      =
      Probability.avg (fun x : LongCodeValue q => (Complex.re (longCodeValueChar a x)) ^ 2) +
        Probability.avg (fun x : LongCodeValue q => (Complex.im (longCodeValueChar a x)) ^ 2) := by
    exact Probability.avg_add _ _
  have hsub :
      Probability.avg (fun x : LongCodeValue q =>
        (Complex.re (longCodeValueChar a x)) ^ 2 - (Complex.im (longCodeValueChar a x)) ^ 2)
      =
      Probability.avg (fun x : LongCodeValue q => (Complex.re (longCodeValueChar a x)) ^ 2) -
        Probability.avg (fun x : LongCodeValue q => (Complex.im (longCodeValueChar a x)) ^ 2) := by
    exact Probability.avg_sub
      (fun x : LongCodeValue q => (Complex.re (longCodeValueChar a x)) ^ 2)
      (fun x : LongCodeValue q => (Complex.im (longCodeValueChar a x)) ^ 2)
  linarith

lemma avg_im_sq_longCodeValueChar
    {q : ℕ} [NeZero q] {a : LongCodeValue q} (ha : a ≠ -a) :
    Probability.avg (fun x : LongCodeValue q => (Complex.im (longCodeValueChar a x)) ^ 2) = 1 / 2 := by
  have hnorm :
      Probability.avg (fun x : LongCodeValue q =>
        (Complex.re (longCodeValueChar a x)) ^ 2 + (Complex.im (longCodeValueChar a x)) ^ 2) = 1 := by
    calc
      Probability.avg (fun x : LongCodeValue q =>
          (Complex.re (longCodeValueChar a x)) ^ 2 + (Complex.im (longCodeValueChar a x)) ^ 2)
        = Probability.avg (fun x : LongCodeValue q => Complex.normSq (longCodeValueChar a x)) := by
            refine Probability.avg_eq_of_const ?_
            intro x
            simp [Complex.normSq, pow_two]
      _ = Probability.avg (fun _ : LongCodeValue q => (1 : ℝ)) := by
            refine Probability.avg_eq_of_const ?_
            intro x
            unfold longCodeValueChar
            have hnorm1 : Complex.normSq (ZMod.stdAddChar (N := q) (a * x)) = 1 := by
              rw [ZMod.stdAddChar_apply]
              simp
            rw [Complex.normSq_apply] at hnorm1
            exact hnorm1
      _ = 1 := by simp [Probability.avg]
  have hre := avg_re_sq_longCodeValueChar (q := q) ha
  have hadd :
      Probability.avg (fun x : LongCodeValue q =>
        (Complex.re (longCodeValueChar a x)) ^ 2 + (Complex.im (longCodeValueChar a x)) ^ 2)
      =
      Probability.avg (fun x : LongCodeValue q => (Complex.re (longCodeValueChar a x)) ^ 2) +
        Probability.avg (fun x : LongCodeValue q => (Complex.im (longCodeValueChar a x)) ^ 2) := by
    exact Probability.avg_add _ _
  linarith

lemma avg_re_im_longCodeValueChar
    {q : ℕ} [NeZero q] {a : LongCodeValue q} (ha : a ≠ -a) :
    Probability.avg (fun x : LongCodeValue q =>
      Complex.re (longCodeValueChar a x) * Complex.im (longCodeValueChar a x)) = 0 := by
  have hsq :
      longCodeValueCavg (fun x : LongCodeValue q => (longCodeValueChar a x) ^ 2) = 0 := by
    have h2a : a + a ≠ 0 := by
      intro hzero
      exact ha (eq_neg_iff_add_eq_zero.mpr hzero)
    rw [show (fun x : LongCodeValue q => (longCodeValueChar a x) ^ 2)
        =
      (fun x : LongCodeValue q => longCodeValueChar (a + a) x) by
        funext x
        unfold longCodeValueChar
        rw [pow_two, ← AddChar.map_add_eq_mul]
        congr 1
        ring]
    rw [avg_longCodeValueChar_eq_zero_of_ne_zero]
    exact h2a
  have him :
      (longCodeValueCavg (fun x : LongCodeValue q => (longCodeValueChar a x) ^ 2)).im =
        Probability.avg (fun x : LongCodeValue q =>
          2 * (Complex.re (longCodeValueChar a x) * Complex.im (longCodeValueChar a x))) := by
    rw [longCodeValueCavg_im]
    simp [pow_two, Complex.mul_im]
    ring_nf
  have hscale :
      Probability.avg (fun x : LongCodeValue q =>
        2 * (Complex.re (longCodeValueChar a x) * Complex.im (longCodeValueChar a x)))
      =
      2 * Probability.avg (fun x : LongCodeValue q =>
        Complex.re (longCodeValueChar a x) * Complex.im (longCodeValueChar a x)) := by
    simpa using
      (Probability.avg_mul_left
        (2 : ℝ)
        (fun x : LongCodeValue q =>
          Complex.re (longCodeValueChar a x) * Complex.im (longCodeValueChar a x)))
  rw [hsq] at him
  rw [hscale] at him
  norm_num at him
  linarith

theorem avg_longCodePaperRealBasisRe_eq_zero
    {q : ℕ} [NeZero q] (a : LongCodePaperRealLabel q) :
    Probability.avg (fun x : LongCodeValue q => longCodePaperRealBasisRe a x) = 0 := by
  unfold longCodePaperRealBasisRe
  split_ifs with hself
  · have hchar := avg_longCodeValueChar_eq_zero_of_ne_zero (q := q) a.2.1
    simpa [longCodeValueCavg_re] using congrArg Complex.re hchar
  · have hchar := avg_longCodeValueChar_eq_zero_of_ne_zero (q := q) a.2.1
    have hre0 : Probability.avg (fun x : LongCodeValue q => (longCodeValueChar a.1 x).re) = 0 := by
      simpa [longCodeValueCavg_re] using congrArg Complex.re hchar
    calc
      Probability.avg (fun x : LongCodeValue q => Real.sqrt 2 * (longCodeValueChar a.1 x).re)
        = Real.sqrt 2 * Probability.avg (fun x : LongCodeValue q => (longCodeValueChar a.1 x).re) := by
            simpa using
              (Probability.avg_mul_left
                (Real.sqrt 2)
                (fun x : LongCodeValue q => (longCodeValueChar a.1 x).re))
      _ = 0 := by simp [hre0]

theorem avg_longCodePaperRealBasisIm_eq_zero
    {q : ℕ} [NeZero q] (a : LongCodePaperRealLabel q) :
    Probability.avg (fun x : LongCodeValue q => longCodePaperRealBasisIm a x) = 0 := by
  unfold longCodePaperRealBasisIm
  split_ifs with hself
  · simp [Probability.avg]
  · have hchar := avg_longCodeValueChar_eq_zero_of_ne_zero (q := q) a.2.1
    have him0 : Probability.avg (fun x : LongCodeValue q => (longCodeValueChar a.1 x).im) = 0 := by
      simpa [longCodeValueCavg_im] using congrArg Complex.im hchar
    calc
      Probability.avg (fun x : LongCodeValue q => Real.sqrt 2 * (longCodeValueChar a.1 x).im)
        = Real.sqrt 2 * Probability.avg (fun x : LongCodeValue q => (longCodeValueChar a.1 x).im) := by
            simpa using
              (Probability.avg_mul_left
                (Real.sqrt 2)
                (fun x : LongCodeValue q => (longCodeValueChar a.1 x).im))
      _ = 0 := by simp [him0]

theorem avg_sq_longCodePaperRealBasisRe
    {q : ℕ} [NeZero q] (a : LongCodePaperRealLabel q) :
    Probability.avg (fun x : LongCodeValue q => (longCodePaperRealBasisRe a x) ^ 2) = 1 := by
  unfold longCodePaperRealBasisRe
  split_ifs with hself
  · calc
      Probability.avg (fun x : LongCodeValue q => ((longCodeValueChar a.1 x).re) ^ 2)
        = Probability.avg (fun _ : LongCodeValue q => (1 : ℝ)) := by
            refine Probability.avg_eq_of_const ?_
            intro x
            have hreal :
                Complex.im (longCodeValueChar a.1 x) = 0 := by
              have hconj : longCodeValueChar a.1 x = conj (longCodeValueChar a.1 x) := by
                have hself' : -a.1 = a.1 := by
                  simpa using congrArg Neg.neg hself
                calc
                  longCodeValueChar a.1 x = longCodeValueChar (-a.1) x := by rw [hself']
                  _ = conj (longCodeValueChar a.1 x) := by
                    simpa using longCodeValueChar_neg (q := q) a.1 x
              have him : (longCodeValueChar a.1 x).im = -(longCodeValueChar a.1 x).im := by
                simpa using congrArg Complex.im hconj
              linarith
            have hnorm1 : Complex.normSq (longCodeValueChar a.1 x) = 1 := by
              unfold longCodeValueChar
              rw [ZMod.stdAddChar_apply]
              simp
            have hre1 : (Complex.re (longCodeValueChar a.1 x)) ^ 2 = 1 := by
              have hnorm1' :
                  (Complex.re (longCodeValueChar a.1 x)) *
                      (Complex.re (longCodeValueChar a.1 x)) +
                    (Complex.im (longCodeValueChar a.1 x)) *
                      (Complex.im (longCodeValueChar a.1 x)) = 1 := by
                have hnorm1'' :
                    Complex.normSq (ZMod.stdAddChar (N := q) (a.1 * x)) = 1 := by
                  simpa [longCodeValueChar] using hnorm1
                rw [Complex.normSq_apply] at hnorm1''
                exact hnorm1''
              nlinarith [hnorm1', hreal]
            simp [hre1]
      _ = 1 := by simp [Probability.avg]
  · calc
      Probability.avg (fun x : LongCodeValue q => (Real.sqrt 2 * Complex.re (longCodeValueChar a.1 x)) ^ 2)
        = Probability.avg (fun x : LongCodeValue q =>
            2 * (Complex.re (longCodeValueChar a.1 x)) ^ 2) := by
              refine Probability.avg_eq_of_const ?_
              intro x
              calc
                (Real.sqrt 2 * Complex.re (longCodeValueChar a.1 x)) ^ 2
                  = (Real.sqrt 2) ^ 2 * (Complex.re (longCodeValueChar a.1 x)) ^ 2 := by ring
                _ = 2 * (Complex.re (longCodeValueChar a.1 x)) ^ 2 := by
                  rw [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by positivity)]
      _ = 2 *
            Probability.avg (fun x : LongCodeValue q => (Complex.re (longCodeValueChar a.1 x)) ^ 2) := by
              simpa using
                (Probability.avg_mul_left
                  (2 : ℝ)
                  (fun x : LongCodeValue q => (Complex.re (longCodeValueChar a.1 x)) ^ 2))
      _ = 2 * (1 / 2) := by rw [avg_re_sq_longCodeValueChar (q := q) hself]
      _ = 1 := by norm_num

theorem avg_sq_longCodePaperRealBasisIm
    {q : ℕ} [NeZero q] (a : LongCodePaperRealLabel q) :
    Probability.avg (fun x : LongCodeValue q => (longCodePaperRealBasisIm a x) ^ 2) =
      if a.1 = -a.1 then 0 else 1 := by
  unfold longCodePaperRealBasisIm
  split_ifs with hself
  · simp [Probability.avg]
  · calc
      Probability.avg (fun x : LongCodeValue q => (Real.sqrt 2 * Complex.im (longCodeValueChar a.1 x)) ^ 2)
        = Probability.avg (fun x : LongCodeValue q =>
            2 * (Complex.im (longCodeValueChar a.1 x)) ^ 2) := by
              refine Probability.avg_eq_of_const ?_
              intro x
              calc
                (Real.sqrt 2 * Complex.im (longCodeValueChar a.1 x)) ^ 2
                  = (Real.sqrt 2) ^ 2 * (Complex.im (longCodeValueChar a.1 x)) ^ 2 := by ring
                _ = 2 * (Complex.im (longCodeValueChar a.1 x)) ^ 2 := by
                  rw [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by positivity)]
      _ = 2 *
            Probability.avg (fun x : LongCodeValue q => (Complex.im (longCodeValueChar a.1 x)) ^ 2) := by
              simpa using
                (Probability.avg_mul_left
                  (2 : ℝ)
                  (fun x : LongCodeValue q => (Complex.im (longCodeValueChar a.1 x)) ^ 2))
      _ = 2 * (1 / 2) := by rw [avg_im_sq_longCodeValueChar (q := q) hself]
      _ = 1 := by norm_num

theorem avg_mul_longCodePaperRealBasisReIm_eq_zero
    {q : ℕ} [NeZero q] (a : LongCodePaperRealLabel q) :
    Probability.avg (fun x : LongCodeValue q =>
      longCodePaperRealBasisRe a x * longCodePaperRealBasisIm a x) = 0 := by
  unfold longCodePaperRealBasisRe longCodePaperRealBasisIm
  split_ifs with hself
  · simp [Probability.avg]
  · calc
      Probability.avg (fun x : LongCodeValue q =>
          (Real.sqrt 2 * Complex.re (longCodeValueChar a.1 x)) *
            (Real.sqrt 2 * Complex.im (longCodeValueChar a.1 x)))
        = Probability.avg (fun x : LongCodeValue q =>
            2 * (Complex.re (longCodeValueChar a.1 x) * Complex.im (longCodeValueChar a.1 x))) := by
              refine Probability.avg_eq_of_const ?_
              intro x
              calc
                (Real.sqrt 2 * Complex.re (longCodeValueChar a.1 x)) *
                    (Real.sqrt 2 * Complex.im (longCodeValueChar a.1 x))
                  = (Real.sqrt 2 * Real.sqrt 2) *
                      (Complex.re (longCodeValueChar a.1 x) *
                        Complex.im (longCodeValueChar a.1 x)) := by ring
                _ = 2 *
                      (Complex.re (longCodeValueChar a.1 x) *
                        Complex.im (longCodeValueChar a.1 x)) := by
                  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := by
                    nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by positivity)]
                  rw [hs2]
      _ = 2 * Probability.avg (fun x : LongCodeValue q =>
            Complex.re (longCodeValueChar a.1 x) * Complex.im (longCodeValueChar a.1 x)) := by
              simpa using
                (Probability.avg_mul_left
                  (2 : ℝ)
                  (fun x : LongCodeValue q =>
                    Complex.re (longCodeValueChar a.1 x) * Complex.im (longCodeValueChar a.1 x)))
      _ = 0 := by rw [avg_re_im_longCodeValueChar (q := q) hself]; ring

lemma longCodeValueChar_eq_re_im_basis
    {q : ℕ} [NeZero q] (a : LongCodePaperRealLabel q) (x : LongCodeValue q) :
    longCodeValueChar a.1 x =
      if _hself : a.1 = -a.1 then
        (longCodePaperRealBasisRe a x : ℂ)
      else
        ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          ((longCodePaperRealBasisRe a x : ℂ) + Complex.I * (longCodePaperRealBasisIm a x : ℂ)) := by
  unfold longCodePaperRealBasisRe longCodePaperRealBasisIm
  split_ifs with hself
  · have hreal :
      longCodeValueChar a.1 x = conj (longCodeValueChar a.1 x) := by
      have hself' : -a.1 = a.1 := by
        simpa using congrArg Neg.neg hself
      calc
        longCodeValueChar a.1 x = longCodeValueChar (-a.1) x := by rw [hself']
        _ = conj (longCodeValueChar a.1 x) := by
          simpa using longCodeValueChar_neg (q := q) a.1 x
    have him : (longCodeValueChar a.1 x).im = 0 := by
      have him' : (longCodeValueChar a.1 x).im = -(longCodeValueChar a.1 x).im := by
        simpa using congrArg Complex.im hreal
      linarith
    apply Complex.ext <;> simp [him]
  · apply Complex.ext
    · have hs2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
        nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by positivity)]
      simp; linear_combination (-(longCodeValueChar a.1 x).re) * hs2
    · have hs2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
        nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by positivity)]
      simp; linear_combination (-(longCodeValueChar a.1 x).im) * hs2

lemma longCodeValueChar_neg_eq_re_im_basis
    {q : ℕ} [NeZero q] (a : LongCodePaperRealLabel q) (x : LongCodeValue q) :
    longCodeValueChar (-a.1) x =
      if _hself : a.1 = -a.1 then
        (longCodePaperRealBasisRe a x : ℂ)
      else
        ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          ((longCodePaperRealBasisRe a x : ℂ) - Complex.I * (longCodePaperRealBasisIm a x : ℂ)) := by
  rw [longCodeValueChar_neg]
  rw [longCodeValueChar_eq_re_im_basis (q := q) a x]
  split_ifs with hself
  · simp
  · apply Complex.ext
    · have hs2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
        nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by positivity)]
      simp [mul_comm]
    · have hs2 : Real.sqrt 2 * (Real.sqrt 2 / 2) = 1 := by
        nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by positivity)]
      simp [mul_comm]

lemma avg_re_mul_re_longCodeValueChar
    {q : ℕ} [NeZero q] (a b : LongCodeValue q) :
    Probability.avg (fun x : LongCodeValue q =>
      (longCodeValueChar a x).re * (longCodeValueChar b x).re)
      =
    ((longCodeValueCavg (fun x : LongCodeValue q =>
        longCodeValueChar a x * longCodeValueChar b x)).re +
      (longCodeValueCavg (fun x : LongCodeValue q =>
        longCodeValueChar a x * conj (longCodeValueChar b x))).re) / 2 := by
  have hpoint :
      (fun x : LongCodeValue q =>
        (longCodeValueChar a x).re * (longCodeValueChar b x).re)
        =
      (fun x : LongCodeValue q =>
        (1 / 2 : ℝ) *
          ((longCodeValueChar a x * longCodeValueChar b x).re +
            (longCodeValueChar a x * conj (longCodeValueChar b x)).re)) := by
    funext x
    simp [Complex.mul_re]
    ring
  calc
    Probability.avg (fun x : LongCodeValue q =>
        (longCodeValueChar a x).re * (longCodeValueChar b x).re)
      =
        Probability.avg (fun x : LongCodeValue q =>
          (1 / 2 : ℝ) *
            ((longCodeValueChar a x * longCodeValueChar b x).re +
              (longCodeValueChar a x * conj (longCodeValueChar b x)).re)) := by
          rw [hpoint]
    _ = (1 / 2 : ℝ) * Probability.avg (fun x : LongCodeValue q =>
          (longCodeValueChar a x * longCodeValueChar b x).re +
            (longCodeValueChar a x * conj (longCodeValueChar b x)).re) := by
          simpa using
            (Probability.avg_mul_left
              (1 / 2 : ℝ)
              (fun x : LongCodeValue q =>
                (longCodeValueChar a x * longCodeValueChar b x).re +
                  (longCodeValueChar a x * conj (longCodeValueChar b x)).re))
    _ = (1 / 2 : ℝ) *
          ((longCodeValueCavg (fun x : LongCodeValue q =>
              longCodeValueChar a x * longCodeValueChar b x)).re +
            (longCodeValueCavg (fun x : LongCodeValue q =>
              longCodeValueChar a x * conj (longCodeValueChar b x))).re) := by
          rw [Probability.avg_add]
          rw [← longCodeValueCavg_re (q := q) (fun x : LongCodeValue q =>
              longCodeValueChar a x * longCodeValueChar b x)]
          rw [← longCodeValueCavg_re (q := q) (fun x : LongCodeValue q =>
              longCodeValueChar a x * conj (longCodeValueChar b x))]
    _ = ((longCodeValueCavg (fun x : LongCodeValue q =>
            longCodeValueChar a x * longCodeValueChar b x)).re +
          (longCodeValueCavg (fun x : LongCodeValue q =>
            longCodeValueChar a x * conj (longCodeValueChar b x))).re) / 2 := by
          ring

lemma avg_im_mul_im_longCodeValueChar
    {q : ℕ} [NeZero q] (a b : LongCodeValue q) :
    Probability.avg (fun x : LongCodeValue q =>
      (longCodeValueChar a x).im * (longCodeValueChar b x).im)
      =
    ((longCodeValueCavg (fun x : LongCodeValue q =>
        longCodeValueChar a x * conj (longCodeValueChar b x))).re -
      (longCodeValueCavg (fun x : LongCodeValue q =>
        longCodeValueChar a x * longCodeValueChar b x)).re) / 2 := by
  have hpoint :
      (fun x : LongCodeValue q =>
        (longCodeValueChar a x).im * (longCodeValueChar b x).im)
        =
      (fun x : LongCodeValue q =>
        (1 / 2 : ℝ) *
          ((longCodeValueChar a x * conj (longCodeValueChar b x)).re -
            (longCodeValueChar a x * longCodeValueChar b x).re)) := by
    funext x
    simp [Complex.mul_re]
    ring
  calc
    Probability.avg (fun x : LongCodeValue q =>
        (longCodeValueChar a x).im * (longCodeValueChar b x).im)
      =
        Probability.avg (fun x : LongCodeValue q =>
          (1 / 2 : ℝ) *
            ((longCodeValueChar a x * conj (longCodeValueChar b x)).re -
              (longCodeValueChar a x * longCodeValueChar b x).re)) := by
          rw [hpoint]
    _ = (1 / 2 : ℝ) * Probability.avg (fun x : LongCodeValue q =>
          (longCodeValueChar a x * conj (longCodeValueChar b x)).re -
            (longCodeValueChar a x * longCodeValueChar b x).re) := by
          simpa using
            (Probability.avg_mul_left
              (1 / 2 : ℝ)
              (fun x : LongCodeValue q =>
                (longCodeValueChar a x * conj (longCodeValueChar b x)).re -
                  (longCodeValueChar a x * longCodeValueChar b x).re))
    _ = (1 / 2 : ℝ) *
          ((longCodeValueCavg (fun x : LongCodeValue q =>
              longCodeValueChar a x * conj (longCodeValueChar b x))).re -
            (longCodeValueCavg (fun x : LongCodeValue q =>
              longCodeValueChar a x * longCodeValueChar b x)).re) := by
          rw [Probability.avg_sub]
          rw [← longCodeValueCavg_re (q := q) (fun x : LongCodeValue q =>
              longCodeValueChar a x * conj (longCodeValueChar b x))]
          rw [← longCodeValueCavg_re (q := q) (fun x : LongCodeValue q =>
              longCodeValueChar a x * longCodeValueChar b x)]
    _ = ((longCodeValueCavg (fun x : LongCodeValue q =>
            longCodeValueChar a x * conj (longCodeValueChar b x))).re -
          (longCodeValueCavg (fun x : LongCodeValue q =>
            longCodeValueChar a x * longCodeValueChar b x)).re) / 2 := by
          ring

theorem avg_mul_longCodePaperRealBasisRe_eq_zero_of_ne
    {q : ℕ} [NeZero q] {a b : LongCodePaperRealLabel q} (hab : a ≠ b) :
    Probability.avg (fun x : LongCodeValue q =>
      longCodePaperRealBasisRe a x * longCodePaperRealBasisRe b x) = 0 := by
  by_cases ha : a.1 = -a.1
  · by_cases hb : b.1 = -b.1
    · have hab' : a.1 ≠ b.1 := by intro h; exact hab (Subtype.ext h)
      have hneg : a.1 ≠ -b.1 := by
        intro h
        apply hab'
        calc
          a.1 = -b.1 := h
          _ = b.1 := by
            have hbeq : -b.1 = b.1 := by
              simpa using congrArg Neg.neg hb
            simpa using hbeq
      have hprod :
          Probability.avg (fun x : LongCodeValue q =>
            longCodePaperRealBasisRe a x * longCodePaperRealBasisRe b x)
            =
          Probability.avg (fun x : LongCodeValue q =>
            (longCodeValueChar a.1 x).re * (longCodeValueChar b.1 x).re) := by
        refine Probability.avg_eq_of_const ?_
        intro x
        have hrea :
            longCodePaperRealBasisRe a x = (longCodeValueChar a.1 x).re := by
          unfold longCodePaperRealBasisRe
          exact ite_eq_left ha
        have hreb :
            longCodePaperRealBasisRe b x = (longCodeValueChar b.1 x).re := by
          unfold longCodePaperRealBasisRe
          exact ite_eq_left hb
        rw [hrea, hreb]
      rw [hprod]
      rw [avg_re_mul_re_longCodeValueChar]
      rw [avg_longCodeValueChar_mul_eq_ite_neg, ite_eq_right hneg]
      rw [avg_longCodeValueChar_mul_conj_eq_ite, ite_eq_right hab']
      norm_num
    · have hprod :
          Probability.avg (fun x : LongCodeValue q =>
            longCodePaperRealBasisRe a x * longCodePaperRealBasisRe b x)
            =
          Real.sqrt 2 *
            Probability.avg (fun x : LongCodeValue q =>
              (longCodeValueChar a.1 x).re * (longCodeValueChar b.1 x).re) := by
        calc
          Probability.avg (fun x : LongCodeValue q =>
              longCodePaperRealBasisRe a x * longCodePaperRealBasisRe b x)
            = Probability.avg (fun x : LongCodeValue q =>
                Real.sqrt 2 * ((longCodeValueChar a.1 x).re * (longCodeValueChar b.1 x).re)) := by
                  refine Probability.avg_eq_of_const ?_
                  intro x
                  have hrea :
                      longCodePaperRealBasisRe a x = (longCodeValueChar a.1 x).re := by
                    unfold longCodePaperRealBasisRe
                    exact ite_eq_left ha
                  have hreb :
                      longCodePaperRealBasisRe b x =
                        Real.sqrt 2 * (longCodeValueChar b.1 x).re := by
                    unfold longCodePaperRealBasisRe
                    exact ite_eq_right hb
                  rw [hrea, hreb]
                  ring
          _ = Real.sqrt 2 *
                Probability.avg (fun x : LongCodeValue q =>
                  (longCodeValueChar a.1 x).re * (longCodeValueChar b.1 x).re) := by
                simpa using
                  (Probability.avg_mul_left
                    (Real.sqrt 2)
                    (fun x : LongCodeValue q =>
                      (longCodeValueChar a.1 x).re * (longCodeValueChar b.1 x).re))
      rw [hprod]
      have hab' : a.1 ≠ b.1 := by intro h; exact hab (Subtype.ext h)
      have hneg : a.1 ≠ -b.1 := by
        exact fun h => hab (longCodePaperRealLabel.eq_of_neg_eq (q := q) h)
      rw [avg_re_mul_re_longCodeValueChar]
      rw [avg_longCodeValueChar_mul_eq_ite_neg, ite_eq_right hneg]
      rw [avg_longCodeValueChar_mul_conj_eq_ite, ite_eq_right hab']
      norm_num
  · by_cases hb : b.1 = -b.1
    · have hab' : a.1 ≠ b.1 := by intro h; exact hab (Subtype.ext h)
      have hneg : a.1 ≠ -b.1 := by
        intro h
        apply hab'
        calc
          a.1 = -b.1 := h
          _ = b.1 := by
            have hbeq : -b.1 = b.1 := by
              simpa using congrArg Neg.neg hb
            simpa using hbeq
      have hprod :
          Probability.avg (fun x : LongCodeValue q =>
            longCodePaperRealBasisRe a x * longCodePaperRealBasisRe b x)
            =
          Real.sqrt 2 *
            Probability.avg (fun x : LongCodeValue q =>
              (longCodeValueChar a.1 x).re * (longCodeValueChar b.1 x).re) := by
        calc
          Probability.avg (fun x : LongCodeValue q =>
              longCodePaperRealBasisRe a x * longCodePaperRealBasisRe b x)
            = Probability.avg (fun x : LongCodeValue q =>
                Real.sqrt 2 * ((longCodeValueChar a.1 x).re * (longCodeValueChar b.1 x).re)) := by
                  refine Probability.avg_eq_of_const ?_
                  intro x
                  have hrea :
                      longCodePaperRealBasisRe a x =
                        Real.sqrt 2 * (longCodeValueChar a.1 x).re := by
                    unfold longCodePaperRealBasisRe
                    exact ite_eq_right ha
                  have hreb :
                      longCodePaperRealBasisRe b x = (longCodeValueChar b.1 x).re := by
                    unfold longCodePaperRealBasisRe
                    exact ite_eq_left hb
                  rw [hrea, hreb]
                  ring
          _ = Real.sqrt 2 *
                Probability.avg (fun x : LongCodeValue q =>
                  (longCodeValueChar a.1 x).re * (longCodeValueChar b.1 x).re) := by
                simpa using
                  (Probability.avg_mul_left
                    (Real.sqrt 2)
                    (fun x : LongCodeValue q =>
                      (longCodeValueChar a.1 x).re * (longCodeValueChar b.1 x).re))
      rw [hprod]
      rw [avg_re_mul_re_longCodeValueChar]
      rw [avg_longCodeValueChar_mul_eq_ite_neg, ite_eq_right hneg]
      rw [avg_longCodeValueChar_mul_conj_eq_ite, ite_eq_right hab']
      norm_num
    · have hscale :
          Probability.avg (fun x : LongCodeValue q =>
            longCodePaperRealBasisRe a x * longCodePaperRealBasisRe b x)
            =
          2 * Probability.avg (fun x : LongCodeValue q =>
            (longCodeValueChar a.1 x).re * (longCodeValueChar b.1 x).re) := by
        calc
          Probability.avg (fun x : LongCodeValue q =>
              longCodePaperRealBasisRe a x * longCodePaperRealBasisRe b x)
            = Probability.avg (fun x : LongCodeValue q =>
                2 * ((longCodeValueChar a.1 x).re * (longCodeValueChar b.1 x).re)) := by
                  refine Probability.avg_eq_of_const ?_
                  intro x
                  simpa only [longCodePaperRealBasisRe, ha, hb] using
                    (show (longCodePaperRealBasisRe a x * longCodePaperRealBasisRe b x) =
                      2 * ((longCodeValueChar a.1 x).re * (longCodeValueChar b.1 x).re) by
                        unfold longCodePaperRealBasisRe
                        simp [ha, hb]
                        calc
                          (Real.sqrt 2 * (longCodeValueChar a.1 x).re) *
                              (Real.sqrt 2 * (longCodeValueChar b.1 x).re)
                            = (Real.sqrt 2) ^ 2 *
                                ((longCodeValueChar a.1 x).re * (longCodeValueChar b.1 x).re) := by ring
                          _ = 2 * ((longCodeValueChar a.1 x).re * (longCodeValueChar b.1 x).re) := by
                            rw [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by positivity)])
          _ = 2 *
                Probability.avg (fun x : LongCodeValue q =>
                  (longCodeValueChar a.1 x).re * (longCodeValueChar b.1 x).re) := by
                simpa using
                  (Probability.avg_mul_left
                    (2 : ℝ)
                    (fun x : LongCodeValue q =>
                      (longCodeValueChar a.1 x).re * (longCodeValueChar b.1 x).re))
      rw [hscale]
      have hab' : a.1 ≠ b.1 := by intro h; exact hab (Subtype.ext h)
      have hneg : a.1 ≠ -b.1 := by exact longCodePaperRealLabel.ne_neg (q := q) hab
      rw [avg_re_mul_re_longCodeValueChar]
      rw [avg_longCodeValueChar_mul_eq_ite_neg, ite_eq_right hneg]
      rw [avg_longCodeValueChar_mul_conj_eq_ite, ite_eq_right hab']
      norm_num

theorem avg_mul_longCodePaperRealBasisIm_eq_zero_of_ne
    {q : ℕ} [NeZero q] {a b : LongCodePaperRealLabel q} (hab : a ≠ b) :
    Probability.avg (fun x : LongCodeValue q =>
      longCodePaperRealBasisIm a x * longCodePaperRealBasisIm b x) = 0 := by
  by_cases ha : a.1 = -a.1
  · calc
      Probability.avg (fun x : LongCodeValue q =>
          longCodePaperRealBasisIm a x * longCodePaperRealBasisIm b x)
        = Probability.avg (fun _ : LongCodeValue q => (0 : ℝ)) := by
            refine Probability.avg_eq_of_const ?_
            intro x
            have hia : longCodePaperRealBasisIm a x = 0 := by
              unfold longCodePaperRealBasisIm
              exact ite_eq_left ha
            rw [hia]
            simp
      _ = 0 := by simp [Probability.avg]
  · by_cases hb : b.1 = -b.1
    · calc
        Probability.avg (fun x : LongCodeValue q =>
            longCodePaperRealBasisIm a x * longCodePaperRealBasisIm b x)
          = Probability.avg (fun _ : LongCodeValue q => (0 : ℝ)) := by
              refine Probability.avg_eq_of_const ?_
              intro x
              have hib : longCodePaperRealBasisIm b x = 0 := by
                unfold longCodePaperRealBasisIm
                exact ite_eq_left hb
              rw [hib]
              simp
        _ = 0 := by simp [Probability.avg]
    · have hscale :
          Probability.avg (fun x : LongCodeValue q =>
            longCodePaperRealBasisIm a x * longCodePaperRealBasisIm b x)
            =
          2 * Probability.avg (fun x : LongCodeValue q =>
            (longCodeValueChar a.1 x).im * (longCodeValueChar b.1 x).im) := by
        calc
          Probability.avg (fun x : LongCodeValue q =>
              longCodePaperRealBasisIm a x * longCodePaperRealBasisIm b x)
            = Probability.avg (fun x : LongCodeValue q =>
                2 * ((longCodeValueChar a.1 x).im * (longCodeValueChar b.1 x).im)) := by
                  refine Probability.avg_eq_of_const ?_
                  intro x
                  simpa only [longCodePaperRealBasisIm, ha, hb] using
                    (show (longCodePaperRealBasisIm a x * longCodePaperRealBasisIm b x) =
                      2 * ((longCodeValueChar a.1 x).im * (longCodeValueChar b.1 x).im) by
                        unfold longCodePaperRealBasisIm
                        simp [ha, hb]
                        calc
                          (Real.sqrt 2 * (longCodeValueChar a.1 x).im) *
                              (Real.sqrt 2 * (longCodeValueChar b.1 x).im)
                            = (Real.sqrt 2) ^ 2 *
                                ((longCodeValueChar a.1 x).im * (longCodeValueChar b.1 x).im) := by ring
                          _ = 2 * ((longCodeValueChar a.1 x).im * (longCodeValueChar b.1 x).im) := by
                            rw [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by positivity)])
          _ = 2 *
                Probability.avg (fun x : LongCodeValue q =>
                  (longCodeValueChar a.1 x).im * (longCodeValueChar b.1 x).im) := by
                simpa using
                  (Probability.avg_mul_left
                    (2 : ℝ)
                    (fun x : LongCodeValue q =>
                      (longCodeValueChar a.1 x).im * (longCodeValueChar b.1 x).im))
      rw [hscale]
      have hab' : a.1 ≠ b.1 := by intro h; exact hab (Subtype.ext h)
      have hneg : a.1 ≠ -b.1 := by exact longCodePaperRealLabel.ne_neg (q := q) hab
      rw [avg_im_mul_im_longCodeValueChar]
      rw [avg_longCodeValueChar_mul_conj_eq_ite, ite_eq_right hab']
      rw [avg_longCodeValueChar_mul_eq_ite_neg, ite_eq_right hneg]
      norm_num


end

end
end UniqueGames
