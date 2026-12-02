import UniqueGames.LongCodeMOO.Coordinates.Concrete.Local
import UniqueGames.LongCodeMOO.Coordinates.Active.RestCoeff
import UniqueGames.LongCodeMOO.Core.GaussianResample

/-!
# Gaussian cancellation for the active block

In the hybrid model of `UniqueGames.LongCodeMOO.Coordinates.Concrete.Local`, the Gaussian active
block is linear in the active Gaussian variables `z_{(k, a)}`, `a ≠ 0`, with coefficients that do
not depend on them (`longCodePaperCoordinateGaussianBlock_eq_sum_labels`). This file uses that
to show that, against any weight `A` not depending on the active variables, the Gaussian mean of
`A · block` vanishes and the Gaussian mean of `A · block²` equals that of
`A · ∑_a (coefficient of z_{(k, a)})²`. These are the first- and second-order terms of the
Taylor expansion of `Ψ` around `Qtilde`.
-/

namespace UniqueGames
section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section

/-- The coefficient of the active Gaussian variable `z_{(k, a)}` in the Gaussian active block,
as a complex number: the sum of `longCodePaperCoordinateRestCoeffC` over the characters `β` of
degree at most `d` with `β k = a`. -/
def longCodePaperCoordinateGaussianLabelCoeffC
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (a : LongCodePaperGaussianLabel q)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℂ :=
  Finset.sum (Finset.univ.filter
      (fun β : LongCodePoint q R => β k = a.1 ∧ longCodeDegree (q := q) β ≤ d))
    (fun β => longCodePaperCoordinateRestCoeffC (q := q) (R := R) γ k h β x z)

/-- The real part of `longCodePaperCoordinateGaussianLabelCoeffC`: the coefficient of
`z_{(k, a)}` in `longCodePaperCoordinateGaussianBlock`. -/
def longCodePaperCoordinateGaussianLabelCoeff
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (a : LongCodePaperGaussianLabel q)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℝ :=
  Complex.re (longCodePaperCoordinateGaussianLabelCoeffC (q := q) (R := R) γ d k h a x z)

theorem longCodePaperCoordinateGaussianLabelCoeff_update_active
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (a b : LongCodePaperGaussianLabel q)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ)
    (t : ℝ) :
    longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x
      (Function.update z ((longCodePaperGaussianEquiv q R) (k, b)) t)
      =
    longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z := by
  unfold longCodePaperCoordinateGaussianLabelCoeff longCodePaperCoordinateGaussianLabelCoeffC
  refine congrArg Complex.re ?_
  refine Finset.sum_congr rfl ?_
  intro β hβ
  have hprod :
      Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
        (fun j =>
          longCodePaperGaussianFactor (q := q) (R := R) β j
            (Function.update z ((longCodePaperGaussianEquiv q R) (k, b)) t))
      =
      Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
        (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z) := by
    refine Finset.prod_congr rfl ?_
    intro j hj
    have hjne : j ≠ k := by
      have hjlt : j.1 < k.1 := (Finset.mem_filter.mp hj).2
      intro hEq
      simp [hEq] at hjlt
    by_cases hβj : β j = 0
    · simp [longCodePaperGaussianFactor, hβj]
    · have hcoord :
          (longCodePaperGaussianEquiv q R) (j, ⟨β j, hβj⟩)
            ≠
          (longCodePaperGaussianEquiv q R) (k, b) := by
        intro heq
        exact hjne (by
          simpa using congrArg Prod.fst ((longCodePaperGaussianEquiv q R).injective heq))
      simp [longCodePaperGaussianFactor, hβj, hcoord]
  unfold longCodePaperCoordinateRestCoeffC
  rw [hprod]

theorem longCodePaperCoordinateGaussianBlockC_eq_sum_labelsC
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperCoordinateGaussianBlockC (q := q) (R := R) γ d k h x z
      =
    ∑ a : LongCodePaperGaussianLabel q,
      longCodePaperCoordinateGaussianLabelCoeffC (q := q) (R := R) γ d k h a x z *
        (z ((longCodePaperGaussianEquiv q R) (k, a)) : ℂ) := by
  classical
  unfold longCodePaperCoordinateGaussianBlockC longCodePaperCoordinateGaussianLabelCoeffC
  have hsplit :
      Finset.sum
        (Finset.univ.filter
          (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
        (fun β =>
          (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
              longCodeFourierCoeffReal (q := q) (R := R) h β) *
            Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
              (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z) *
            longCodePaperGaussianFactor (q := q) (R := R) β k z *
            Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
              (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x))
        =
      ∑ a : LongCodePaperGaussianLabel q,
        Finset.sum
          (Finset.univ.filter
            (fun β : LongCodePoint q R => β k = a.1 ∧ longCodeDegree (q := q) β ≤ d))
          (fun β =>
            (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
                longCodeFourierCoeffReal (q := q) (R := R) h β) *
              Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
                (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z) *
              longCodePaperGaussianFactor (q := q) (R := R) β k z *
              Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
                (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x)) := by
    calc
      _ =
        Finset.sum
          (Finset.univ.filter
            (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
          (fun β =>
            ∑ a : LongCodePaperGaussianLabel q,
              if hEq : β k = a.1 then
                (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
                    longCodeFourierCoeffReal (q := q) (R := R) h β) *
                  Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
                    (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z) *
                  longCodePaperGaussianFactor (q := q) (R := R) β k z *
                  Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
                    (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x)
              else 0) := by
              refine Finset.sum_congr rfl ?_
              intro β hβ
              have hk : β k ≠ 0 := (Finset.mem_filter.mp hβ).2.1
              let a : LongCodePaperGaussianLabel q := ⟨β k, hk⟩
              rw [Finset.sum_eq_single a]
              · simp [a]
              · intro b hb hba
                by_cases hEq : β k = b.1
                · have : b = a := Subtype.ext hEq.symm
                  exact (hba this).elim
                · simp [hEq]
              · intro ha
                simp at ha
      _ = ∑ a : LongCodePaperGaussianLabel q,
          Finset.sum
            (Finset.univ.filter
              (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
            (fun β =>
              if hEq : β k = a.1 then
                (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
                    longCodeFourierCoeffReal (q := q) (R := R) h β) *
                  Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
                    (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z) *
                  longCodePaperGaussianFactor (q := q) (R := R) β k z *
                  Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
                    (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x)
              else 0) := by
              rw [Finset.sum_comm]
      _ = _ := by
        refine Finset.sum_congr rfl ?_
        intro a ha
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl ?_
        intro β hβ
        by_cases hEq : β k = a.1
        · have hneq : β k ≠ 0 := by
            rw [hEq]
            exact a.2
          simp [hEq, a.2]
        · simp [hEq]
  rw [hsplit]
  refine Finset.sum_congr rfl ?_
  intro a ha
  have hz :
      ∀ β : LongCodePoint q R,
        β k = a.1 →
        longCodePaperGaussianFactor (q := q) (R := R) β k z
          =
        (z ((longCodePaperGaussianEquiv q R) (k, a)) : ℂ) := by
    intro β hβ
    unfold longCodePaperGaussianFactor
    split_ifs with hzero
    · exact (a.2 (hβ.symm.trans hzero)).elim
    · simp [hβ]
  let c : ℂ := (z ((longCodePaperGaussianEquiv q R) (k, a)) : ℂ)
  calc
    Finset.sum
      (Finset.univ.filter
        (fun β : LongCodePoint q R => β k = a.1 ∧ longCodeDegree (q := q) β ≤ d))
      (fun β =>
        (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
            longCodeFourierCoeffReal (q := q) (R := R) h β) *
          Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
            (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z) *
          longCodePaperGaussianFactor (q := q) (R := R) β k z *
          Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
            (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x))
      =
    Finset.sum
      (Finset.univ.filter
        (fun β : LongCodePoint q R => β k = a.1 ∧ longCodeDegree (q := q) β ≤ d))
      (fun β =>
        ((((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
            longCodeFourierCoeffReal (q := q) (R := R) h β) *
          Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
            (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z) *
          Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
            (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x)) * c) := by
      refine Finset.sum_congr rfl ?_
      intro β hβ
      have hβk : β k = a.1 := (Finset.mem_filter.mp hβ).2.1
      rw [hz β hβk]
      simp [c]
      ring
    _ =
      (Finset.sum
        (Finset.univ.filter
          (fun β : LongCodePoint q R => β k = a.1 ∧ longCodeDegree (q := q) β ≤ d))
        (fun β =>
          (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
              longCodeFourierCoeffReal (q := q) (R := R) h β) *
            Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
              (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z) *
            Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
              (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x))) * c := by
      rw [Finset.sum_mul]

/-- The Gaussian active block is the linear form `∑_a c_a(x, z) · z_{(k, a)}`, where `c_a` is
`longCodePaperCoordinateGaussianLabelCoeff`. -/
theorem longCodePaperCoordinateGaussianBlock_eq_sum_labels
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z
      =
    ∑ a : LongCodePaperGaussianLabel q,
      longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z *
        z ((longCodePaperGaussianEquiv q R) (k, a)) := by
  unfold longCodePaperCoordinateGaussianBlock longCodePaperCoordinateGaussianLabelCoeff
  simpa [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using
    congrArg Complex.re
      (longCodePaperCoordinateGaussianBlockC_eq_sum_labelsC
        (q := q) (R := R) γ d k h x z)

/-- If `A` does not depend on the active Gaussian variables, then the Gaussian mean of
`A · block` is zero (under the stated measurability and integrability hypotheses). -/
theorem gaussianMean_longCodePaperCoordinateLinearGaussian_eq_zero
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (A : (Fin (longCodePaperGaussianDim q R) → ℝ) → ℝ)
    (x : LongCodePoint q R)
    (hAupd :
      ∀ a : LongCodePaperGaussianLabel q,
        ∀ z : Fin (longCodePaperGaussianDim q R) → ℝ, ∀ t : ℝ,
          A (Function.update z ((longCodePaperGaussianEquiv q R) (k, a)) t) = A z)
    (hcoeff_meas :
      ∀ a : LongCodePaperGaussianLabel q,
        Measurable
          (fun z =>
            A z *
              longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z))
    (hcoeff_upd :
      ∀ a b : LongCodePaperGaussianLabel q,
        ∀ z : Fin (longCodePaperGaussianDim q R) → ℝ, ∀ t : ℝ,
          longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x
            (Function.update z ((longCodePaperGaussianEquiv q R) (k, b)) t)
            =
          longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z)
    (hprod_int :
      ∀ a : LongCodePaperGaussianLabel q,
        Integrable
          (fun z =>
            (A z *
              longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z) *
              z ((longCodePaperGaussianEquiv q R) (k, a)))
          (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1))) :
    gaussianMean (longCodePaperGaussianDim q R)
      (fun z => A z * longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z) = 0 := by
  simp_rw [longCodePaperCoordinateGaussianBlock_eq_sum_labels (q := q) (R := R) γ d k h x]
  have hsum :
      (fun z =>
        A z *
          ∑ a : LongCodePaperGaussianLabel q,
            longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z *
              z ((longCodePaperGaussianEquiv q R) (k, a)))
        =
      (fun z =>
        ∑ a : LongCodePaperGaussianLabel q,
          A z *
            (longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z *
              z ((longCodePaperGaussianEquiv q R) (k, a)))) := by
    funext z
    rw [Finset.mul_sum]
  rw [hsum]
  simp [gaussianMean]
  rw [MeasureTheory.integral_finsetSum]
  ·
    refine Finset.sum_eq_zero ?_
    intro a ha
    have hz :
        ∫ z,
          A z *
            (longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z *
              z ((longCodePaperGaussianEquiv q R) (k, a)))
            ∂(Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)) = 0 := by
      change gaussianMean (longCodePaperGaussianDim q R)
        (fun z =>
          A z *
            (longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z *
              z ((longCodePaperGaussianEquiv q R) (k, a)))) = 0
      simpa [mul_assoc] using
        gaussianMean_mul_coord_eq_zero_of_update_invariant
          ((longCodePaperGaussianEquiv q R) (k, a))
          (fun z =>
            A z * longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z)
          (hcoeff_meas a)
          (by
            intro z t
            simp [hAupd a z t, hcoeff_upd a a z t])
          (hprod_int a)
    simpa [mul_assoc, mul_left_comm, mul_comm] using hz
  intro a ha
  simpa [mul_assoc, mul_left_comm, mul_comm] using hprod_int a

/-- The linear Taylor term at `Qtilde` has Gaussian mean zero: `E[Ψ'(Qtilde) · block] = 0`. -/
theorem gaussianMean_longCodePaperCoordinateLinearGaussian_at_base_eq_zero
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (hcoeff_meas :
      ∀ a : LongCodePaperGaussianLabel q,
        Measurable
          (fun z =>
            deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) *
              longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z))
    (hprod_int :
      ∀ a : LongCodePaperGaussianLabel q,
        Integrable
          (fun z =>
            (deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) *
              longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z) *
              z ((longCodePaperGaussianEquiv q R) (k, a)))
          (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1))) :
    gaussianMean (longCodePaperGaussianDim q R)
      (fun z =>
        deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) *
          longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z) = 0 := by
  refine gaussianMean_longCodePaperCoordinateLinearGaussian_eq_zero
    (q := q) (R := R) γ d k h
    (fun z => deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z)) x
    ?_ hcoeff_meas ?_ hprod_int
  · intro a z t
    simp [longCodePaperCoordinateBase_update_gaussian_active]
  · intro a b z t
    exact longCodePaperCoordinateGaussianLabelCoeff_update_active
      (q := q) (R := R) γ d k h a b x z t

/-- The quadratic factorization for a weight `A`: the Gaussian mean of `A · block²` equals the
Gaussian mean of `A · ∑_a c_a²`, where `c_a` is `longCodePaperCoordinateGaussianLabelCoeff`. -/
def MooPaperCoordinateConcreteGaussianQuadraticFactorization
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (A : (Fin (longCodePaperGaussianDim q R) → ℝ) → ℝ)
    (x : LongCodePoint q R)
    : Prop :=
  gaussianMean (longCodePaperGaussianDim q R)
    (fun z => A z * (longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z) ^ 2)
    =
  gaussianMean (longCodePaperGaussianDim q R)
    (fun z =>
      A z *
        ∑ a : LongCodePaperGaussianLabel q,
          (longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z) ^ 2)

/-- If `A` does not depend on the active Gaussian variables, the quadratic factorization
`MooPaperCoordinateConcreteGaussianQuadraticFactorization` holds: the cross terms
`z_{(k, a)} z_{(k, b)}`, `a ≠ b`, average to zero and each `z_{(k, a)}²` averages to one. -/
theorem mooPaperCoordinateConcreteGaussianQuadraticFactorization
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (A : (Fin (longCodePaperGaussianDim q R) → ℝ) → ℝ)
    (x : LongCodePoint q R)
    (hA_meas : Measurable A)
    (hAupd :
      ∀ a : LongCodePaperGaussianLabel q,
        ∀ z : Fin (longCodePaperGaussianDim q R) → ℝ, ∀ t : ℝ,
          A (Function.update z ((longCodePaperGaussianEquiv q R) (k, a)) t) = A z)
    (hcoeff_meas :
      ∀ a : LongCodePaperGaussianLabel q,
        Measurable (longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x))
    (hcoeff_upd :
      ∀ a b : LongCodePaperGaussianLabel q,
        ∀ z : Fin (longCodePaperGaussianDim q R) → ℝ, ∀ t : ℝ,
          longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x
            (Function.update z ((longCodePaperGaussianEquiv q R) (k, b)) t)
            =
          longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z)
    (hdiag_int :
      ∀ a : LongCodePaperGaussianLabel q,
        Integrable
          (fun z =>
            A z *
              (longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z) ^ 2 *
              (z ((longCodePaperGaussianEquiv q R) (k, a))) ^ 2)
          (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)))
    (hoff_int :
      ∀ a b : LongCodePaperGaussianLabel q,
        a ≠ b →
        Integrable
          (fun z =>
            A z *
              longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z *
              longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h b x z *
              z ((longCodePaperGaussianEquiv q R) (k, a)) *
              z ((longCodePaperGaussianEquiv q R) (k, b)))
          (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)))
    (hplain_int :
      ∀ a : LongCodePaperGaussianLabel q,
        Integrable
          (fun z =>
            A z *
              (longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z) ^ 2)
          (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1))) :
    MooPaperCoordinateConcreteGaussianQuadraticFactorization
      (q := q) (R := R) γ d k h A x := by
  rw [MooPaperCoordinateConcreteGaussianQuadraticFactorization]
  simp_rw [longCodePaperCoordinateGaussianBlock_eq_sum_labels (q := q) (R := R) γ d k h x]
  unfold gaussianMean
  rw [show (fun z =>
      A z *
        (∑ a : LongCodePaperGaussianLabel q,
            longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z *
            z ((longCodePaperGaussianEquiv q R) (k, a))) ^ 2)
      =
    (fun z =>
      ∑ a : LongCodePaperGaussianLabel q,
        ∑ b : LongCodePaperGaussianLabel q,
          A z *
            longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z *
            longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h b x z *
            z ((longCodePaperGaussianEquiv q R) (k, a)) *
            z ((longCodePaperGaussianEquiv q R) (k, b))) by
      funext z
      calc
        A z *
            (∑ a : LongCodePaperGaussianLabel q,
              longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z *
                z ((longCodePaperGaussianEquiv q R) (k, a))) ^ 2
            =
          A z *
            ((∑ a : LongCodePaperGaussianLabel q,
                longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z *
                  z ((longCodePaperGaussianEquiv q R) (k, a))) *
              ∑ b : LongCodePaperGaussianLabel q,
                longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h b x z *
                  z ((longCodePaperGaussianEquiv q R) (k, b))) := by
          rw [pow_two]
        _ =
          A z *
            ∑ a : LongCodePaperGaussianLabel q,
              ∑ b : LongCodePaperGaussianLabel q,
                (longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z *
                    z ((longCodePaperGaussianEquiv q R) (k, a))) *
                  (longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h b x z *
                    z ((longCodePaperGaussianEquiv q R) (k, b))) := by
          rw [Finset.sum_mul_sum]
        _ =
          ∑ a : LongCodePaperGaussianLabel q,
            ∑ b : LongCodePaperGaussianLabel q,
              A z *
                longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z *
                longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h b x z *
                z ((longCodePaperGaussianEquiv q R) (k, a)) *
                z ((longCodePaperGaussianEquiv q R) (k, b)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro a ha
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro b hb
          ring]
  let μ := Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)
  have hterm_int :
      ∀ a ∈ Finset.univ, ∀ b ∈ Finset.univ,
        Integrable
          (fun z =>
            A z *
              longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z *
              longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h b x z *
              z ((longCodePaperGaussianEquiv q R) (k, a)) *
              z ((longCodePaperGaussianEquiv q R) (k, b))) μ := by
    intro a ha b hb
    by_cases hba : b = a
    · subst b
      simpa [μ, pow_two, mul_assoc, mul_left_comm, mul_comm] using hdiag_int a
    · have hba' : a ≠ b := by
        intro hab
        exact hba hab.symm
      simpa [μ, mul_assoc, mul_left_comm, mul_comm] using hoff_int a b hba'
  have houter_int :
      ∀ a ∈ Finset.univ,
        Integrable
          (fun z =>
            ∑ b : LongCodePaperGaussianLabel q,
              A z *
                longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z *
                longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h b x z *
                z ((longCodePaperGaussianEquiv q R) (k, a)) *
                z ((longCodePaperGaussianEquiv q R) (k, b))) μ := by
    intro a ha
    exact integrable_finsetSum _ (fun b hb => hterm_int a ha b hb)
  have hrhs_sum :
      (fun z =>
        A z *
          ∑ a : LongCodePaperGaussianLabel q,
            (longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z) ^ 2)
        =
      (fun z =>
        ∑ a : LongCodePaperGaussianLabel q,
          A z *
            (longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z) ^ 2) := by
    funext z
    rw [Finset.mul_sum]
  have hrhs_int :
      ∀ a ∈ Finset.univ,
        Integrable
          (fun z =>
            A z *
              (longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z) ^ 2) μ := by
    intro a ha
    simpa [μ] using hplain_int a
  rw [MeasureTheory.integral_finsetSum _ houter_int, hrhs_sum,
    MeasureTheory.integral_finsetSum _ hrhs_int]
  refine Finset.sum_congr rfl ?_
  intro a ha
  rw [MeasureTheory.integral_finsetSum]
  · rw [Finset.sum_eq_single a]
    · have hdiag :=
          gaussianMean_mul_coord_sq_eq_gaussianMean_of_update_invariant
            ((longCodePaperGaussianEquiv q R) (k, a))
            (fun z =>
              A z *
                (longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z) ^ 2)
            (hA_meas.mul ((hcoeff_meas a).pow_const 2))
            (by
              intro z t
              simp [hAupd a z t, hcoeff_upd a a z t])
            (hdiag_int a)
      unfold gaussianMean at hdiag
      simpa [μ, pow_two, mul_assoc, mul_left_comm, mul_comm] using hdiag
    · intro b hb hba
      have hneq :
          (longCodePaperGaussianEquiv q R) (k, a)
            ≠
          (longCodePaperGaussianEquiv q R) (k, b) := by
        intro hEq
        exact hba (by
          simpa using (congrArg Prod.snd ((longCodePaperGaussianEquiv q R).injective hEq)).symm)
      have hba' : a ≠ b := by
        intro hab
        exact hba hab.symm
      have hoff :=
        gaussianMean_mul_two_coords_eq_zero_of_update_invariant
          (k := (longCodePaperGaussianEquiv q R) (k, a))
          (l := (longCodePaperGaussianEquiv q R) (k, b))
          hneq
          (fun z =>
            A z *
              longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z *
              longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h b x z)
          ((hA_meas.mul (hcoeff_meas a)).mul (hcoeff_meas b))
          (by
            intro z t
            simp [hAupd a z t, hcoeff_upd a a z t, hcoeff_upd b a z t])
          (hoff_int a b hba')
      unfold gaussianMean at hoff
      simpa [μ, mul_assoc, mul_left_comm, mul_comm] using hoff
    · intro ha
      simp at ha
  · intro b hb
    exact hterm_int a ha b hb

/-- The quadratic factorization holds for the weight `Ψ''(Qtilde) / 2`. -/
theorem mooPaperCoordinateConcreteQuadraticAtBase
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (hA_meas :
      Measurable
        (fun z =>
          iteratedDeriv 2 Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2))
    (hcoeff_meas :
      ∀ a : LongCodePaperGaussianLabel q,
        Measurable (longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x))
    (hdiag_int :
      ∀ a : LongCodePaperGaussianLabel q,
        Integrable
          (fun z =>
            (iteratedDeriv 2 Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
              (longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z) ^ 2 *
              (z ((longCodePaperGaussianEquiv q R) (k, a))) ^ 2)
          (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)))
    (hplain_int :
      ∀ a : LongCodePaperGaussianLabel q,
        Integrable
          (fun z =>
            (iteratedDeriv 2 Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
              (longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z) ^ 2)
          (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1)))
    (hoff_int :
      ∀ a b : LongCodePaperGaussianLabel q,
        a ≠ b →
        Integrable
          (fun z =>
            (iteratedDeriv 2 Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
              longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h a x z *
              longCodePaperCoordinateGaussianLabelCoeff (q := q) (R := R) γ d k h b x z *
              z ((longCodePaperGaussianEquiv q R) (k, a)) *
              z ((longCodePaperGaussianEquiv q R) (k, b)))
          (Measure.pi (fun _ : Fin (longCodePaperGaussianDim q R) => gaussianReal 0 1))) :
    MooPaperCoordinateConcreteGaussianQuadraticFactorization
      (q := q) (R := R) γ d k h
      (fun z => iteratedDeriv 2 Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2)
      x := by
  exact mooPaperCoordinateConcreteGaussianQuadraticFactorization
    (q := q) (R := R) γ d k h
    (fun z => iteratedDeriv 2 Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2)
    x
    hA_meas
    (by
      intro a z t
      simp [longCodePaperCoordinateBase_update_gaussian_active])
    hcoeff_meas
    (by
      intro a b z t
      exact longCodePaperCoordinateGaussianLabelCoeff_update_active
        (q := q) (R := R) γ d k h a b x z t)
    hdiag_int
    hoff_int
    hplain_int

/-- The quadratic factorization for the weight `Ψ''(Qtilde) / 2`, the second-order Taylor
coefficient at `Qtilde`. `mooPaperCoordinateConcreteQuadraticAtBase` proves it under
measurability and integrability hypotheses. -/
def MooPaperCoordinateConcreteQuadraticAtBase
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R) : Prop :=
  MooPaperCoordinateConcreteGaussianQuadraticFactorization
    (q := q) (R := R) γ d k h
    (fun z => iteratedDeriv 2 Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2)
    x

end

end
end UniqueGames
