import Invariance.Mossel.Ensemble.Complete
import UniqueGames.LongCodeMOO.Coordinates.Active.CorrectedMass
import UniqueGames.LongCodeMOO.MixedPrefix.Gaussian.HypercontractiveLemmas

/-!
# Real long-code Fourier basis

This file presents the real one-coordinate Fourier basis for `LongCodeValue q` as a finite
orthonormal ensemble (`longCodeRealFourierEnsemble`, complete as
`longCodeRealCompleteFourierEnsemble`), the form of orthonormal basis used by the coefficient
API of Mossel's invariance principle. The nonconstant basis vectors are indexed by
`LongCodePaperRealCoord q`: for each pair `{a, -a}` of nonzero labels with `a ≠ -a`, the scaled
real and imaginary parts of the character `χ_a`, and for a nonzero `a = -a`, the real part of
`χ_a` alone (real parts alone would lose the imaginary contribution to the second moment). The
zero index is the constant vector.

The file also proves a coefficient-mass comparison: the squared mass of the real coefficient
vector of the nonconstant part is at most the complex Fourier mass `∑_b |A b|²`
(`longCodeRealActiveCoeffMass_le_sum_normSq`). Hence it is bounded by the low-degree influence
`longCodeLowDegreeInfluence` whenever the complex mass is.
-/

namespace Invariance.Mossel

open UniqueGames
open scoped BigOperators
open scoped ComplexConjugate
open Probability

noncomputable section

namespace FiniteProbabilityMass

/-- Uniform probability mass on the one-coordinate q-ary long-code alphabet. -/
def longCodeValueUniformMass (q : ℕ) [NeZero q] :
    FiniteProbabilityMass (LongCodeValue q) where
  weight _ := (Fintype.card (LongCodeValue q) : ℝ)⁻¹
  nonneg _ := by positivity
  total := by
    have hcard : (Fintype.card (LongCodeValue q) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card (LongCodeValue q) ≠ 0)
    simp [Finset.sum_const, nsmul_eq_mul]

@[simp]
theorem longCodeValueUniformMass_weight
    {q : ℕ} [NeZero q] (a : LongCodeValue q) :
    (longCodeValueUniformMass q).weight a =
      (Fintype.card (LongCodeValue q) : ℝ)⁻¹ := rfl

theorem longCodeValueUniformMass_avg_eq_ust_avg
    {q : ℕ} [NeZero q] (f : LongCodeValue q → ℝ) :
    (longCodeValueUniformMass q).avg f = Probability.avg f := by
  unfold longCodeValueUniformMass FiniteProbabilityMass.avg Probability.avg
  change
    (∑ ω : LongCodeValue q,
      ((Fintype.card (LongCodeValue q) : ℝ)⁻¹) * f ω)
      =
    Finset.univ.sum f / (Fintype.card (LongCodeValue q) : ℝ)
  rw [← Finset.mul_sum]
  rw [div_eq_mul_inv]
  ring

end FiniteProbabilityMass

/-- One-coordinate complex Fourier coefficient on `LongCodeValue q`. -/
def longCodeValueFourierCoeff
    {q : ℕ} [NeZero q]
    (f : LongCodeValue q → ℂ) (b : LongCodeValue q) : ℂ :=
  longCodeValueCavg (fun x : LongCodeValue q => f x * conj (longCodeValueChar b x))

/-- One-coordinate real-function Fourier coefficient, viewed as a complex coefficient. -/
def longCodeValueRealFourierCoeff
    {q : ℕ} [NeZero q]
    (f : LongCodeValue q → ℝ) (b : LongCodeValue q) : ℂ :=
  longCodeValueFourierCoeff (q := q) (fun x : LongCodeValue q => (f x : ℂ)) b

theorem sum_longCodeValueChar_conj_mul_eq_ite
    {q : ℕ} [NeZero q] (x z : LongCodeValue q) :
    ∑ b : LongCodeValue q,
      longCodeValueChar b x * conj (longCodeValueChar b z)
      =
    if x = z then Fintype.card (LongCodeValue q) else 0 := by
  have hpoint :
      (fun b : LongCodeValue q =>
        longCodeValueChar b x * conj (longCodeValueChar b z))
        =
      fun b : LongCodeValue q => ZMod.stdAddChar (N := q) ((x - z) * b) := by
    funext b
    rw [← longCodeValueChar_neg (q := q) b z]
    unfold longCodeValueChar
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [hpoint]
  have hsum := sum_stdAddChar_mul_eq_ite (q := q) (x - z)
  rw [show
      (∑ b : LongCodeValue q, ZMod.stdAddChar (N := q) ((x - z) * b))
        =
      ∑ b : ZMod q, ZMod.stdAddChar (N := q) ((x - z) * b) by rfl]
  rw [hsum]
  by_cases hxz : x = z
  · subst hxz
    simp
  · have hsub : x - z ≠ 0 := by
      intro hzero
      exact hxz (sub_eq_zero.mp hzero)
    simp [hxz, hsub]

theorem sum_conj_longCodeValueChar_mul_eq_ite
    {q : ℕ} [NeZero q] (x z : LongCodeValue q) :
    ∑ b : LongCodeValue q,
      conj (longCodeValueChar b z) * longCodeValueChar b x
      =
    if x = z then Fintype.card (LongCodeValue q) else 0 := by
  calc
    ∑ b : LongCodeValue q,
        conj (longCodeValueChar b z) * longCodeValueChar b x
        =
      ∑ b : LongCodeValue q,
        longCodeValueChar b x * conj (longCodeValueChar b z) := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        ring
    _ = if x = z then Fintype.card (LongCodeValue q) else 0 := by
        exact sum_longCodeValueChar_conj_mul_eq_ite (q := q) x z

/-- Fourier inversion for one q-ary long-code coordinate. -/
theorem longCodeValueFourier_inversion
    {q : ℕ} [NeZero q]
    (f : LongCodeValue q → ℂ) (x : LongCodeValue q) :
    ∑ b : LongCodeValue q,
      longCodeValueFourierCoeff (q := q) f b * longCodeValueChar b x
      =
    f x := by
  have hcard_ne_nat : Fintype.card (LongCodeValue q) ≠ 0 := by
    exact Fintype.card_ne_zero
  have hcard_ne : (Fintype.card (LongCodeValue q) : ℂ) ≠ 0 := by
    exact_mod_cast hcard_ne_nat
  unfold longCodeValueFourierCoeff longCodeValueCavg
  calc
    ∑ b : LongCodeValue q,
        (((Fintype.card (LongCodeValue q) : ℂ)⁻¹) *
          ∑ z : LongCodeValue q, f z * conj (longCodeValueChar b z)) *
          longCodeValueChar b x
        =
      ((Fintype.card (LongCodeValue q) : ℂ)⁻¹) *
        ∑ b : LongCodeValue q,
          ∑ z : LongCodeValue q,
            f z * (conj (longCodeValueChar b z) * longCodeValueChar b x) := by
        have hstep :
            ∀ b : LongCodeValue q,
              (((Fintype.card (LongCodeValue q) : ℂ)⁻¹) *
                ∑ z : LongCodeValue q, f z * conj (longCodeValueChar b z)) *
                longCodeValueChar b x
                =
              ((Fintype.card (LongCodeValue q) : ℂ)⁻¹) *
                ∑ z : LongCodeValue q,
                  f z * (conj (longCodeValueChar b z) * longCodeValueChar b x) := by
          intro b
          rw [mul_assoc, Finset.sum_mul]
          refine congrArg (((Fintype.card (LongCodeValue q) : ℂ)⁻¹) * ·) ?_
          refine Finset.sum_congr rfl ?_
          intro z _hz
          ring
        rw [show
            (∑ b : LongCodeValue q,
              (((Fintype.card (LongCodeValue q) : ℂ)⁻¹) *
                ∑ z : LongCodeValue q, f z * conj (longCodeValueChar b z)) *
                longCodeValueChar b x)
              =
            ∑ b : LongCodeValue q,
              ((Fintype.card (LongCodeValue q) : ℂ)⁻¹) *
                ∑ z : LongCodeValue q,
                  f z * (conj (longCodeValueChar b z) * longCodeValueChar b x) by
              refine Finset.sum_congr rfl ?_
              intro b _hb
              exact hstep b]
        rw [← Finset.mul_sum]
    _ =
      ((Fintype.card (LongCodeValue q) : ℂ)⁻¹) *
        ∑ z : LongCodeValue q,
          ∑ b : LongCodeValue q,
            f z * (conj (longCodeValueChar b z) * longCodeValueChar b x) := by
        rw [Finset.sum_comm]
    _ =
      ((Fintype.card (LongCodeValue q) : ℂ)⁻¹) *
        ∑ z : LongCodeValue q,
          f z *
            ∑ b : LongCodeValue q,
              conj (longCodeValueChar b z) * longCodeValueChar b x := by
        refine congrArg (((Fintype.card (LongCodeValue q) : ℂ)⁻¹) * ·) ?_
        refine Finset.sum_congr rfl ?_
        intro z _hz
        rw [← Finset.mul_sum]
    _ =
      ((Fintype.card (LongCodeValue q) : ℂ)⁻¹) *
        ∑ z : LongCodeValue q,
          f z * (if x = z then Fintype.card (LongCodeValue q) else 0) := by
        refine congrArg (((Fintype.card (LongCodeValue q) : ℂ)⁻¹) * ·) ?_
        refine Finset.sum_congr rfl ?_
        intro z _hz
        rw [sum_conj_longCodeValueChar_mul_eq_ite (q := q) x z]
    _ =
      ((Fintype.card (LongCodeValue q) : ℂ)⁻¹) *
        (f x * Fintype.card (LongCodeValue q)) := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro z _hz hzx
          rw [ite_eq_right (by simpa [eq_comm] using hzx)]
          simp
        · simp
    _ = f x := by
        field_simp [hcard_ne]

theorem longCodeValueRealFourier_re_sum_eq
    {q : ℕ} [NeZero q]
    (f : LongCodeValue q → ℝ) (x : LongCodeValue q) :
    Complex.re
      (∑ b : LongCodeValue q,
        longCodeValueRealFourierCoeff (q := q) f b *
          ZMod.stdAddChar (N := q) (b * x))
      =
    f x := by
  have h :=
    congrArg Complex.re
      (longCodeValueFourier_inversion
        (q := q) (fun x : LongCodeValue q => (f x : ℂ)) x)
  simpa [longCodeValueRealFourierCoeff, longCodeValueChar] using h

/-- The number of nonconstant real Fourier coordinates for `LongCodeValue q`. -/
def longCodeRealFourierBasisDim (q : ℕ) [NeZero q] : ℕ :=
  localPaperRealActiveGaussianDim q

/--
The index map of `longCodeRealFourierBasis`: index `0` is the constant vector (`none`), and
`Fin.succ j` is the real basis index in `LongCodePaperRealCoord q` numbered `j`.
-/
def longCodeRealFourierBasisCoord
    {q : ℕ} [NeZero q] :
    Fin (longCodeRealFourierBasisDim q + 1) → Option (LongCodePaperRealCoord q) :=
  Fin.cases none
    (fun j : Fin (longCodeRealFourierBasisDim q) =>
      some ((localPaperRealActiveGaussianEquiv q).symm j))

@[simp]
theorem longCodeRealFourierBasisCoord_zero
    {q : ℕ} [NeZero q] :
    longCodeRealFourierBasisCoord (q := q)
      (0 : Fin (longCodeRealFourierBasisDim q + 1)) = none := rfl

@[simp]
theorem longCodeRealFourierBasisCoord_succ
    {q : ℕ} [NeZero q] (j : Fin (longCodeRealFourierBasisDim q)) :
    longCodeRealFourierBasisCoord (q := q) (Fin.succ j) =
      some ((localPaperRealActiveGaussianEquiv q).symm j) := rfl

/-- The real (Re/Im) Fourier basis on the q-ary one-coordinate alphabet. -/
def longCodeRealFourierBasis
    {q : ℕ} [NeZero q]
    (a : Fin (longCodeRealFourierBasisDim q + 1)) :
    LongCodeValue q → ℝ :=
  match longCodeRealFourierBasisCoord (q := q) a with
  | none => fun _ => 1
  | some u => longCodePaperRealCoordEval u

@[simp]
theorem longCodeRealFourierBasis_zero
    {q : ℕ} [NeZero q] :
    longCodeRealFourierBasis (q := q)
      (0 : Fin (longCodeRealFourierBasisDim q + 1)) =
      fun _ : LongCodeValue q => 1 := by
  rfl

@[simp]
theorem longCodeRealFourierBasis_succ
    {q : ℕ} [NeZero q] (j : Fin (longCodeRealFourierBasisDim q)) :
    longCodeRealFourierBasis (q := q) (Fin.succ j) =
      longCodePaperRealCoordEval ((localPaperRealActiveGaussianEquiv q).symm j) := by
  rfl

theorem longCodeRealFourierBasis_orthonormal
    {q : ℕ} [NeZero q]
    (a b : Fin (longCodeRealFourierBasisDim q + 1)) :
    (FiniteProbabilityMass.longCodeValueUniformMass q).avg
        (fun x : LongCodeValue q =>
          longCodeRealFourierBasis (q := q) a x *
            longCodeRealFourierBasis (q := q) b x)
      =
    if a = b then 1 else 0 := by
  classical
  rw [FiniteProbabilityMass.longCodeValueUniformMass_avg_eq_ust_avg]
  cases a using Fin.cases with
  | zero =>
      cases b using Fin.cases with
      | zero =>
          simp [Probability.avg]
      | succ b =>
          have hne : ¬(0 : Fin (longCodeRealFourierBasisDim q + 1)) = Fin.succ b := by
            intro h
            exact Fin.succ_ne_zero b h.symm
          have hmean :
              Probability.avg (longCodePaperRealCoordEval
                ((localPaperRealActiveGaussianEquiv q).symm b)) = 0 := by
            cases (localPaperRealActiveGaussianEquiv q).symm b with
            | re r =>
                simpa [longCodePaperRealCoordEval] using
                  avg_longCodePaperRealBasisRe_eq_zero (q := q) r
            | im r =>
                simpa [longCodePaperRealCoordEval] using
                  avg_longCodePaperRealBasisIm_eq_zero (q := q) r.1
          simp [longCodeRealFourierBasis, hmean, hne]
  | succ a =>
      cases b using Fin.cases with
      | zero =>
          have hne : ¬Fin.succ a = (0 : Fin (longCodeRealFourierBasisDim q + 1)) :=
            Fin.succ_ne_zero a
          have hmean :
              Probability.avg (longCodePaperRealCoordEval
                ((localPaperRealActiveGaussianEquiv q).symm a)) = 0 := by
            cases (localPaperRealActiveGaussianEquiv q).symm a with
            | re r =>
                simpa [longCodePaperRealCoordEval] using
                  avg_longCodePaperRealBasisRe_eq_zero (q := q) r
            | im r =>
                simpa [longCodePaperRealCoordEval] using
                  avg_longCodePaperRealBasisIm_eq_zero (q := q) r.1
          simp [longCodeRealFourierBasis, hmean, hne]
      | succ b =>
          have hcoord :=
            avg_mul_longCodePaperRealCoordEval_eq_ite
              (q := q)
              ((localPaperRealActiveGaussianEquiv q).symm a)
              ((localPaperRealActiveGaussianEquiv q).symm b)
          change
            Probability.avg (fun x : LongCodeValue q =>
                longCodePaperRealCoordEval ((localPaperRealActiveGaussianEquiv q).symm a) x *
                  longCodePaperRealCoordEval ((localPaperRealActiveGaussianEquiv q).symm b) x)
              =
            if Fin.succ a = Fin.succ b then 1 else 0
          rw [hcoord]
          by_cases hab : a = b
          · subst hab
            simp
          · have hcoord_ne :
                (localPaperRealActiveGaussianEquiv q).symm a ≠
                  (localPaperRealActiveGaussianEquiv q).symm b := by
              intro h
              exact hab ((localPaperRealActiveGaussianEquiv q).symm.injective h)
            have hsucc : ¬ Fin.succ a = Fin.succ b := by
              intro h
              exact hab (Fin.succ_injective (longCodeRealFourierBasisDim q) h)
            simp [hcoord_ne, hsucc]

/-- The real long-code Fourier family as a finite orthonormal ensemble. -/
def longCodeRealFourierEnsemble
    (q : ℕ) [NeZero q] :
    FiniteOrthonormalEnsemble
      (FiniteProbabilityMass.longCodeValueUniformMass q)
      (longCodeRealFourierBasisDim q) where
  basis := longCodeRealFourierBasis (q := q)
  basis_zero := longCodeRealFourierBasis_zero (q := q)
  orthonormal := longCodeRealFourierBasis_orthonormal (q := q)

lemma avg_longCodePaperRealCoordEval_eq_zero
    {q : ℕ} [NeZero q] (u : LongCodePaperRealCoord q) :
    Probability.avg (longCodePaperRealCoordEval u) = 0 := by
  cases u with
  | re r =>
      exact avg_longCodePaperRealBasisRe_eq_zero (q := q) r
  | im r =>
      exact avg_longCodePaperRealBasisIm_eq_zero (q := q) r.1

lemma avg_longCodePaperRealCoordAffineCombo_eq_base
    {q : ℕ} [NeZero q] (a0 : ℝ) (c : LongCodePaperRealCoord q → ℝ) :
    Probability.avg (longCodePaperRealCoordAffineCombo (q := q) a0 c) = a0 := by
  unfold longCodePaperRealCoordAffineCombo
  rw [Probability.avg_add]
  have hconst :
      Probability.avg (fun _ : LongCodeValue q => a0) = a0 := by
    exact UniqueGames.avg_const (α := LongCodeValue q) a0
  have hlin :
      Probability.avg (longCodePaperRealCoordLinearCombo (q := q) c) = 0 :=
    avg_longCodePaperRealCoordLinearCombo_eq_zero (q := q) c
  rw [hconst, hlin]
  ring

lemma avg_mul_longCodePaperRealCoordLinearCombo_coordEval
    {q : ℕ} [NeZero q] (c : LongCodePaperRealCoord q → ℝ)
    (u : LongCodePaperRealCoord q) :
    Probability.avg (fun a : LongCodeValue q =>
        longCodePaperRealCoordLinearCombo (q := q) c a *
          longCodePaperRealCoordEval u a)
      =
    c u := by
  classical
  unfold longCodePaperRealCoordLinearCombo
  calc
    Probability.avg (fun a : LongCodeValue q =>
        (∑ v : LongCodePaperRealCoord q, c v * longCodePaperRealCoordEval v a) *
          longCodePaperRealCoordEval u a)
        =
      Probability.avg (fun a : LongCodeValue q =>
        ∑ v : LongCodePaperRealCoord q,
          c v * (longCodePaperRealCoordEval v a *
            longCodePaperRealCoordEval u a)) := by
        refine congrArg Probability.avg ?_
        funext a
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro v _hv
        ring
    _ =
      ∑ v : LongCodePaperRealCoord q,
        Probability.avg (fun a : LongCodeValue q =>
          c v * (longCodePaperRealCoordEval v a *
            longCodePaperRealCoordEval u a)) := by
        exact (sum_avg_eq_avg_sum
          (fun v : LongCodePaperRealCoord q => fun a : LongCodeValue q =>
            c v * (longCodePaperRealCoordEval v a *
              longCodePaperRealCoordEval u a))).symm
    _ =
      ∑ v : LongCodePaperRealCoord q,
        c v * (if v = u then 1 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro v _hv
        rw [Probability.avg_mul_left]
        rw [avg_mul_longCodePaperRealCoordEval_eq_ite (q := q) v u]
    _ = c u := by
        rw [Finset.sum_eq_single u]
        · simp
        · intro v _hv hvu
          simp [hvu]
        · intro hu
          exact False.elim (hu (Finset.mem_univ u))

lemma avg_mul_longCodePaperRealCoordAffineCombo_coordEval
    {q : ℕ} [NeZero q] (a0 : ℝ) (c : LongCodePaperRealCoord q → ℝ)
    (u : LongCodePaperRealCoord q) :
    Probability.avg (fun a : LongCodeValue q =>
        longCodePaperRealCoordAffineCombo (q := q) a0 c a *
          longCodePaperRealCoordEval u a)
      =
    c u := by
  unfold longCodePaperRealCoordAffineCombo
  calc
    Probability.avg (fun a : LongCodeValue q =>
        (a0 + longCodePaperRealCoordLinearCombo (q := q) c a) *
          longCodePaperRealCoordEval u a)
        =
      Probability.avg (fun a : LongCodeValue q =>
        a0 * longCodePaperRealCoordEval u a +
          longCodePaperRealCoordLinearCombo (q := q) c a *
            longCodePaperRealCoordEval u a) := by
        refine congrArg Probability.avg ?_
        funext a
        ring
    _ =
      Probability.avg (fun a : LongCodeValue q => a0 * longCodePaperRealCoordEval u a) +
        Probability.avg (fun a : LongCodeValue q =>
          longCodePaperRealCoordLinearCombo (q := q) c a *
            longCodePaperRealCoordEval u a) := by
        rw [Probability.avg_add]
    _ =
      a0 * Probability.avg (longCodePaperRealCoordEval u) +
        Probability.avg (fun a : LongCodeValue q =>
          longCodePaperRealCoordLinearCombo (q := q) c a *
            longCodePaperRealCoordEval u a) := by
        rw [Probability.avg_mul_left]
    _ = c u := by
        rw [avg_longCodePaperRealCoordEval_eq_zero,
          avg_mul_longCodePaperRealCoordLinearCombo_coordEval]
        ring

theorem longCodeValueRealFourier_affine_reconstruct
    {q : ℕ} [NeZero q]
    (f : LongCodeValue q → ℝ) (x : LongCodeValue q) :
    longCodePaperRealCoordAffineCombo (q := q)
        (longCodePaperRealActiveBase (q := q)
          (longCodeValueRealFourierCoeff (q := q) f))
        (longCodePaperRealActiveCoeff (q := q)
          (longCodeValueRealFourierCoeff (q := q) f)) x
      =
    f x := by
  calc
    longCodePaperRealCoordAffineCombo (q := q)
        (longCodePaperRealActiveBase (q := q)
          (longCodeValueRealFourierCoeff (q := q) f))
        (longCodePaperRealActiveCoeff (q := q)
          (longCodeValueRealFourierCoeff (q := q) f)) x
        =
      Complex.re
        (∑ b : LongCodeValue q,
          longCodeValueRealFourierCoeff (q := q) f b *
            ZMod.stdAddChar (N := q) (b * x)) := by
        exact (re_sum_mul_longCodeValueChar_eq_affine
          (q := q) (longCodeValueRealFourierCoeff (q := q) f) x).symm
    _ = f x := by
        exact longCodeValueRealFourier_re_sum_eq (q := q) f x

theorem longCodeRealFourier_complete
    (q : ℕ) [NeZero q] :
    ∀ f : LongCodeValue q → ℝ,
      (longCodeRealFourierEnsemble q).linearEval
          (fun a : Fin (longCodeRealFourierBasisDim q + 1) =>
            (FiniteProbabilityMass.longCodeValueUniformMass q).avg
              (fun ω : LongCodeValue q =>
                f ω * longCodeRealFourierBasis (q := q) a ω))
        = f := by
  classical
  intro f
  let A : LongCodeValue q → ℂ := longCodeValueRealFourierCoeff (q := q) f
  let a0 : ℝ := longCodePaperRealActiveBase (q := q) A
  let c : LongCodePaperRealCoord q → ℝ := longCodePaperRealActiveCoeff (q := q) A
  have hzero :
      (FiniteProbabilityMass.longCodeValueUniformMass q).avg
          (fun ω : LongCodeValue q =>
            f ω * longCodeRealFourierBasis (q := q)
              (0 : Fin (longCodeRealFourierBasisDim q + 1)) ω)
        =
      a0 := by
    rw [longCodeRealFourierBasis_zero]
    simp only [mul_one]
    rw [FiniteProbabilityMass.longCodeValueUniformMass_avg_eq_ust_avg]
    calc
      Probability.avg f
          =
        Probability.avg (longCodePaperRealCoordAffineCombo (q := q) a0 c) := by
          refine Probability.avg_eq_of_const ?_
          intro x
          exact (longCodeValueRealFourier_affine_reconstruct (q := q) f x).symm
      _ = a0 := by
          exact avg_longCodePaperRealCoordAffineCombo_eq_base (q := q) a0 c
  have hsucc :
      ∀ j : Fin (longCodeRealFourierBasisDim q),
        (FiniteProbabilityMass.longCodeValueUniformMass q).avg
            (fun ω : LongCodeValue q =>
              f ω * longCodeRealFourierBasis (q := q) (Fin.succ j) ω)
          =
        c ((localPaperRealActiveGaussianEquiv q).symm j) := by
    intro j
    rw [longCodeRealFourierBasis_succ]
    rw [FiniteProbabilityMass.longCodeValueUniformMass_avg_eq_ust_avg]
    calc
      Probability.avg (fun ω : LongCodeValue q =>
          f ω *
            longCodePaperRealCoordEval ((localPaperRealActiveGaussianEquiv q).symm j) ω)
          =
        Probability.avg (fun ω : LongCodeValue q =>
          longCodePaperRealCoordAffineCombo (q := q) a0 c ω *
            longCodePaperRealCoordEval ((localPaperRealActiveGaussianEquiv q).symm j) ω) := by
          refine Probability.avg_eq_of_const ?_
          intro x
          rw [longCodeValueRealFourier_affine_reconstruct (q := q) f x]
      _ = c ((localPaperRealActiveGaussianEquiv q).symm j) := by
          exact avg_mul_longCodePaperRealCoordAffineCombo_coordEval
            (q := q) a0 c ((localPaperRealActiveGaussianEquiv q).symm j)
  funext x
  unfold FiniteOrthonormalEnsemble.linearEval
  change
    (∑ a : Fin (longCodeRealFourierBasisDim q + 1),
      (FiniteProbabilityMass.longCodeValueUniformMass q).avg
          (fun ω : LongCodeValue q =>
            f ω * longCodeRealFourierBasis (q := q) a ω) *
        longCodeRealFourierBasis (q := q) a x)
      =
    f x
  rw [Fin.sum_univ_succ]
  rw [hzero, longCodeRealFourierBasis_zero]
  simp only [mul_one]
  have htail :
      (∑ j : Fin (longCodeRealFourierBasisDim q),
        (FiniteProbabilityMass.longCodeValueUniformMass q).avg
            (fun ω : LongCodeValue q =>
              f ω * longCodeRealFourierBasis (q := q) (Fin.succ j) ω) *
          longCodeRealFourierBasis (q := q) (Fin.succ j) x)
        =
      ∑ u : LongCodePaperRealCoord q, c u * longCodePaperRealCoordEval u x := by
    calc
      (∑ j : Fin (longCodeRealFourierBasisDim q),
        (FiniteProbabilityMass.longCodeValueUniformMass q).avg
            (fun ω : LongCodeValue q =>
              f ω * longCodeRealFourierBasis (q := q) (Fin.succ j) ω) *
          longCodeRealFourierBasis (q := q) (Fin.succ j) x)
          =
        ∑ j : Fin (longCodeRealFourierBasisDim q),
          c ((localPaperRealActiveGaussianEquiv q).symm j) *
            longCodePaperRealCoordEval ((localPaperRealActiveGaussianEquiv q).symm j) x := by
          refine Finset.sum_congr rfl ?_
          intro j _hj
          rw [hsucc j, longCodeRealFourierBasis_succ]
      _ =
        ∑ u : LongCodePaperRealCoord q, c u * longCodePaperRealCoordEval u x := by
          exact Fintype.sum_equiv
            (localPaperRealActiveGaussianEquiv q).symm
            (fun j : Fin (longCodeRealFourierBasisDim q) =>
              c ((localPaperRealActiveGaussianEquiv q).symm j) *
                longCodePaperRealCoordEval ((localPaperRealActiveGaussianEquiv q).symm j) x)
            (fun u : LongCodePaperRealCoord q => c u * longCodePaperRealCoordEval u x)
            (by intro j; rfl)
  rw [htail]
  exact longCodeValueRealFourier_affine_reconstruct (q := q) f x

/-- The real long-code Fourier family as a complete finite orthonormal ensemble. -/
def longCodeRealCompleteFourierEnsemble
    (q : ℕ) [NeZero q] :
    CompleteFiniteOrthonormalEnsemble
      (FiniteProbabilityMass.longCodeValueUniformMass q)
      (longCodeRealFourierBasisDim q) where
  ensemble := longCodeRealFourierEnsemble q
  complete := longCodeRealFourier_complete q

/-- The sum of squares of the real coefficients `longCodePaperRealActiveCoeff A u` over all
nonconstant real basis indices `u`. -/
def longCodeRealActiveCoeffMass
    {q : ℕ} [NeZero q] (A : LongCodeValue q → ℂ) : ℝ :=
  ∑ u : LongCodePaperRealCoord q,
    (longCodePaperRealActiveCoeff (q := q) A u) ^ (2 : ℕ)

lemma avg_sq_longCodePaperRealActiveAffine_eq_base_add_coeffMass
    {q : ℕ} [NeZero q] (A : LongCodeValue q → ℂ) :
    Probability.avg (fun a : LongCodeValue q =>
        (longCodePaperRealCoordAffineCombo (q := q)
          (longCodePaperRealActiveBase (q := q) A)
          (longCodePaperRealActiveCoeff (q := q) A) a) ^ (2 : ℕ))
      =
    (longCodePaperRealActiveBase (q := q) A) ^ (2 : ℕ) +
      longCodeRealActiveCoeffMass (q := q) A := by
  let a0 := longCodePaperRealActiveBase (q := q) A
  let c := longCodePaperRealActiveCoeff (q := q) A
  let lin : LongCodeValue q → ℝ := longCodePaperRealCoordLinearCombo (q := q) c
  have hlin0 : Probability.avg lin = 0 := by
    simpa [lin, c] using avg_longCodePaperRealCoordLinearCombo_eq_zero (q := q) c
  have hsq :
      Probability.avg (fun a : LongCodeValue q => (lin a) ^ (2 : ℕ))
        =
      ∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ) := by
    simpa [lin, c] using avg_sq_longCodePaperRealCoordLinearCombo_eq_sum_sq (q := q) c
  calc
    Probability.avg (fun a : LongCodeValue q =>
        (longCodePaperRealCoordAffineCombo (q := q)
          (longCodePaperRealActiveBase (q := q) A)
          (longCodePaperRealActiveCoeff (q := q) A) a) ^ (2 : ℕ))
      =
    Probability.avg (fun a : LongCodeValue q =>
        a0 ^ (2 : ℕ) + lin a * (2 * a0) + (lin a) ^ (2 : ℕ)) := by
          refine congrArg Probability.avg ?_
          funext a
          simp [a0, c, lin, longCodePaperRealCoordAffineCombo, pow_two]
          ring
    _ =
    Probability.avg (fun _ : LongCodeValue q => a0 ^ (2 : ℕ)) +
      (Probability.avg (fun a : LongCodeValue q => lin a * (2 * a0)) +
        Probability.avg (fun a : LongCodeValue q => (lin a) ^ (2 : ℕ))) := by
          rw [Probability.avg_add, Probability.avg_add]
          ring
    _ =
    a0 ^ (2 : ℕ) + 0 + ∑ u : LongCodePaperRealCoord q, (c u) ^ (2 : ℕ) := by
          have hmul :
              Probability.avg (fun a : LongCodeValue q => lin a * (2 * a0)) = 0 := by
            calc
              Probability.avg (fun a : LongCodeValue q => lin a * (2 * a0))
                =
              Probability.avg (fun a : LongCodeValue q => (2 * a0) * lin a) := by
                refine congrArg Probability.avg ?_
                funext a
                ring
              _ = (2 * a0) * Probability.avg lin := by
                simpa using
                  (Probability.avg_mul_left (2 * a0) (fun a : LongCodeValue q => lin a))
              _ = 0 := by simp [hlin0]
          have hconst :
              Probability.avg (fun _ : LongCodeValue q => a0 ^ (2 : ℕ)) = a0 ^ (2 : ℕ) := by
            exact UniqueGames.avg_const (α := LongCodeValue q) (a0 ^ (2 : ℕ))
          rw [hconst, hmul, hsq]
          ring
    _ =
    (longCodePaperRealActiveBase (q := q) A) ^ (2 : ℕ) +
      longCodeRealActiveCoeffMass (q := q) A := by
          simp [a0, c, longCodeRealActiveCoeffMass]

/--
Parseval comparison: the real coefficient mass `longCodeRealActiveCoeffMass A` is at most the
complex Fourier mass `∑_b |A b|²`.
-/
theorem longCodeRealActiveCoeffMass_le_sum_normSq
    {q : ℕ} [NeZero q] (A : LongCodeValue q → ℂ) :
    longCodeRealActiveCoeffMass (q := q) A
      ≤
    ∑ b : LongCodeValue q, Complex.normSq (A b) := by
  have hpoint :
      Probability.avg (fun a : LongCodeValue q =>
          (Complex.re
            (∑ b : LongCodeValue q,
              A b * ZMod.stdAddChar (N := q) (b * a))) ^ (2 : ℕ))
        =
      Probability.avg (fun a : LongCodeValue q =>
        (longCodePaperRealCoordAffineCombo (q := q)
          (longCodePaperRealActiveBase (q := q) A)
          (longCodePaperRealActiveCoeff (q := q) A) a) ^ (2 : ℕ)) := by
    refine congrArg Probability.avg ?_
    funext a
    rw [re_sum_mul_longCodeValueChar_eq_affine (q := q) A a]
  have hle :=
    avg_sq_re_sum_mul_longCodeValueChar_le_sum_normSq (q := q) A
  rw [hpoint, avg_sq_longCodePaperRealActiveAffine_eq_base_add_coeffMass] at hle
  have hbase_nonneg : 0 ≤ (longCodePaperRealActiveBase (q := q) A) ^ (2 : ℕ) := by
    positivity
  linarith

/--
If a family of complex coefficients has total squared mass at most the low-degree influence of
`h` at coordinate `i`, then so does its real coefficient mass.
-/
theorem longCodeRealActiveCoeffMass_le_lowDegreeInfluence_of_sum_normSq_le
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeRealFunc q R)
    (i : Fin R) (A : LongCodeValue q → ℂ)
    (hA :
      (∑ b : LongCodeValue q, Complex.normSq (A b))
        ≤ longCodeLowDegreeInfluence (q := q) (R := R) d h i) :
    longCodeRealActiveCoeffMass (q := q) A
      ≤ longCodeLowDegreeInfluence (q := q) (R := R) d h i :=
  (longCodeRealActiveCoeffMass_le_sum_normSq (q := q) A).trans hA

/--
The squared mass of the Gaussian coefficients of `h` on the last-support block at coordinate `i`
is bounded by the degree-`d` influence of `h` at `i`.
-/
theorem longCodeLastCoordBlockCoeffMass_le_lowDegreeInfluence
    {q R : ℕ} [NeZero q] (d : ℕ) (i : Fin R) (h : LongCodeRealFunc q R) :
    Finset.sum
        (longCodeCanonicalGaussianLastCoordBlockSupport (q := q) (R := R) d i)
        (fun v =>
          (longCodeCanonicalGaussianLastCoordBlockCoeff (q := q) (R := R) d h v) ^ (2 : ℕ))
      ≤
    longCodeLowDegreeInfluence (q := q) (R := R) d h i := by
  rw [sum_sq_longCodeCanonicalGaussianLastCoordBlockCoeff]
  exact longCodeLowDegreeLastCoordBlockMass_le_influence (q := q) (R := R) d i h

end

end Invariance.Mossel
