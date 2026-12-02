import UniqueGames.LongCodeMOO.Coordinates.Concrete.Base
import UniqueGames.LongCodeMOO.Analytic.TaylorRemainderSigned

/-!
# Local functions of the one-coordinate replacement step

This file builds the hybrid local functions of the replacement (Lindeberg) proof of the
invariance principle of Mossel, O'Donnell and Oleszkiewicz (MOO), for the smoothed low-degree
part `∑_{|β| ≤ d} (1 - γ)^{|β|} ĥ(β) χ_β` of a long-code function `h`. At step `k`, the
character factor of coordinate `j < k` is a Gaussian variable, that of coordinate `j > k` is the
discrete character, and the active coordinate `k` is either discrete or Gaussian:

* `Qtilde`, the part not depending on coordinate `k`, is `longCodePaperCoordinateBase`;
* the discrete active increment is `longCodePaperCoordinateDiscreteBlock`;
* the Gaussian active increment is `longCodePaperCoordinateGaussianBlock`.

It then proves the decompositions `poly = Qtilde + block`, the vanishing of the average of the
discrete block over the active coordinate, and the second-order Taylor remainder bounds at
`Qtilde` for a test function with bounded third derivative.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

/-- The discrete active block at step `k`, as a complex number: the sum over characters
`β` with `β k ≠ 0` and degree at most `d` of `(1 - γ)^{|β|} ĥ(β)` times the Gaussian factors of
the coordinates `j < k`, the discrete character at `k`, and the discrete characters at `j > k`. -/
def longCodePaperCoordinateDiscreteBlockC
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℂ :=
  Finset.sum
    (Finset.univ.filter
      (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
    (fun β =>
    (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
        longCodeFourierCoeffReal (q := q) (R := R) h β) *
      (Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
        (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z)) *
      longCodePaperDiscreteFactor (q := q) (R := R) β k x *
      (Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
        (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x)))

/-- The Gaussian active block at step `k`, as a complex number: as
`longCodePaperCoordinateDiscreteBlockC`, but with the Gaussian factor `z_{(k, β k)}` in place of
the discrete character at the active coordinate. -/
def longCodePaperCoordinateGaussianBlockC
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℂ :=
  Finset.sum
    (Finset.univ.filter
      (fun β : LongCodePoint q R => β k ≠ 0 ∧ longCodeDegree (q := q) β ≤ d))
    (fun β =>
    (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
        longCodeFourierCoeffReal (q := q) (R := R) h β) *
      (Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
        (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z)) *
      longCodePaperGaussianFactor (q := q) (R := R) β k z *
      (Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
        (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x)))

/-- The real part of `longCodePaperCoordinateDiscreteBlockC`: the discrete active increment. -/
def longCodePaperCoordinateDiscreteBlock
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℝ :=
  Complex.re (longCodePaperCoordinateDiscreteBlockC (q := q) (R := R) γ d k h x z)

/-- The real part of `longCodePaperCoordinateGaussianBlockC`: the Gaussian active increment. -/
def longCodePaperCoordinateGaussianBlock
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℝ :=
  Complex.re (longCodePaperCoordinateGaussianBlockC (q := q) (R := R) γ d k h x z)

/-- The hybrid polynomial at step `k` with the active coordinate discrete, as a complex number:
the sum over all characters of degree at most `d` of `(1 - γ)^{|β|} ĥ(β)` times Gaussian factors
for `j < k` and discrete characters for `j ≥ k`. -/
def longCodePaperCoordinateDiscretePolyC
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℂ :=
  Finset.sum
    (Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β ≤ d))
    (fun β =>
    (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
        longCodeFourierCoeffReal (q := q) (R := R) h β) *
      (Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
        (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z)) *
      longCodePaperDiscreteFactor (q := q) (R := R) β k x *
      (Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
        (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x)))

/-- The hybrid polynomial at step `k` with the active coordinate Gaussian, as a complex number:
Gaussian factors for `j ≤ k` and discrete characters for `j > k`. -/
def longCodePaperCoordinateGaussianPolyC
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℂ :=
  Finset.sum
    (Finset.univ.filter (fun β : LongCodePoint q R => longCodeDegree (q := q) β ≤ d))
    (fun β =>
    (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
        longCodeFourierCoeffReal (q := q) (R := R) h β) *
      (Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
        (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z)) *
      longCodePaperGaussianFactor (q := q) (R := R) β k z *
      (Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
        (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x)))

/-- The real part of `longCodePaperCoordinateDiscretePolyC`. -/
def longCodePaperCoordinateDiscretePoly
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℝ :=
  Complex.re (longCodePaperCoordinateDiscretePolyC (q := q) (R := R) γ d k h x z)

/-- The real part of `longCodePaperCoordinateGaussianPolyC`. -/
def longCodePaperCoordinateGaussianPoly
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) : ℝ :=
  Complex.re (longCodePaperCoordinateGaussianPolyC (q := q) (R := R) γ d k h x z)

theorem longCodePaperCoordinateDiscretePolyC_eq_base_add_block
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperCoordinateDiscretePolyC (q := q) (R := R) γ d k h x z
      =
    longCodePaperCoordinateBaseC (q := q) (R := R) γ d k h x z +
      longCodePaperCoordinateDiscreteBlockC (q := q) (R := R) γ d k h x z := by
  classical
  unfold longCodePaperCoordinateDiscretePolyC
    longCodePaperCoordinateBaseC longCodePaperCoordinateDiscreteBlockC
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ.filter
    (fun β : LongCodePoint q R => longCodeDegree (q := q) β ≤ d))
    (p := fun β : LongCodePoint q R => β k = 0)]
  apply congrArg₂ ((· + ·) : ℂ → ℂ → ℂ)
  · refine Finset.sum_congr ?_ ?_
    · ext β
      simp [and_comm]
    · intro β hβ
      have hk0 : β k = 0 := (Finset.mem_filter.mp hβ).2.1
      simp [longCodePaperDiscreteFactor, hk0]
  · refine Eq.symm ?_
    refine Finset.sum_congr ?_ ?_
    · ext β
      simp [and_comm, ne_eq]
    · intro β hβ
      simp

theorem longCodePaperCoordinateGaussianPolyC_eq_base_add_block
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperCoordinateGaussianPolyC (q := q) (R := R) γ d k h x z
      =
    longCodePaperCoordinateBaseC (q := q) (R := R) γ d k h x z +
      longCodePaperCoordinateGaussianBlockC (q := q) (R := R) γ d k h x z := by
  classical
  unfold longCodePaperCoordinateGaussianPolyC
    longCodePaperCoordinateBaseC longCodePaperCoordinateGaussianBlockC
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ.filter
    (fun β : LongCodePoint q R => longCodeDegree (q := q) β ≤ d))
    (p := fun β : LongCodePoint q R => β k = 0)]
  apply congrArg₂ ((· + ·) : ℂ → ℂ → ℂ)
  · refine Finset.sum_congr ?_ ?_
    · ext β
      simp [and_comm]
    · intro β hβ
      have hk0 : β k = 0 := (Finset.mem_filter.mp hβ).2.1
      simp [longCodePaperGaussianFactor, hk0]
  · refine Eq.symm ?_
    refine Finset.sum_congr ?_ ?_
    · ext β
      simp [and_comm, ne_eq]
    · intro β hβ
      simp

theorem longCodePaperCoordinateDiscretePoly_eq_base_add_block
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperCoordinateDiscretePoly (q := q) (R := R) γ d k h x z
      =
    longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z +
      longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h x z := by
  unfold longCodePaperCoordinateDiscretePoly longCodePaperCoordinateBase
    longCodePaperCoordinateDiscreteBlock
  rw [longCodePaperCoordinateDiscretePolyC_eq_base_add_block]
  simp

theorem longCodePaperCoordinateGaussianPoly_eq_base_add_block
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    longCodePaperCoordinateGaussianPoly (q := q) (R := R) γ d k h x z
      =
    longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z +
      longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z := by
  unfold longCodePaperCoordinateGaussianPoly longCodePaperCoordinateBase
    longCodePaperCoordinateGaussianBlock
  rw [longCodePaperCoordinateGaussianPolyC_eq_base_add_block]
  simp

theorem sum_longCodePaperCoordinateDiscreteBlockC_update_eq_zero
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    ∑ a : LongCodeValue q,
      longCodePaperCoordinateDiscreteBlockC (q := q) (R := R) γ d k h
        (Function.update x k a) z = 0 := by
  unfold longCodePaperCoordinateDiscreteBlockC
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero ?_
  intro β hβ
  have hk : β k ≠ 0 := (Finset.mem_filter.mp hβ).2.1
  have hconst :
      ∀ a : LongCodeValue q,
        (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
            longCodeFourierCoeffReal (q := q) (R := R) h β) *
          (Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
            (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z)) *
          longCodePaperDiscreteFactor (q := q) (R := R) β k (Function.update x k a) *
          (Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
            (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j (Function.update x k a)))
          =
        ((((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
            longCodeFourierCoeffReal (q := q) (R := R) h β) *
          (Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
            (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z)) *
          (Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
            (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x))) *
          ZMod.stdAddChar (N := q) (β k * a) := by
    intro a
    have hprod :
        Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
          (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j (Function.update x k a))
        =
        Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
          (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x) := by
      refine Finset.prod_congr rfl ?_
      intro j hj
      have hjne : j ≠ k := by
        have hklt : k.1 < j.1 := (Finset.mem_filter.mp hj).2
        intro hEq
        simp [hEq] at hklt
      simp [longCodePaperDiscreteFactor, Function.update, hjne]
    rw [hprod]
    simp [longCodePaperDiscreteFactor, Function.update]
    ring
  let c : ℂ :=
    ((((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
        longCodeFourierCoeffReal (q := q) (R := R) h β) *
      (Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
        (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z)) *
      (Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
        (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j x)))
  calc
    ∑ a : LongCodeValue q,
        (((1 - γ : ℂ) ^ longCodeDegree (q := q) β) *
            longCodeFourierCoeffReal (q := q) (R := R) h β) *
          (Finset.prod (Finset.univ.filter (fun j : Fin R => j.1 < k.1))
            (fun j => longCodePaperGaussianFactor (q := q) (R := R) β j z)) *
          longCodePaperDiscreteFactor (q := q) (R := R) β k (Function.update x k a) *
          (Finset.prod (Finset.univ.filter (fun j : Fin R => k.1 < j.1))
            (fun j => longCodePaperDiscreteFactor (q := q) (R := R) β j (Function.update x k a)))
        =
      ∑ a : LongCodeValue q, c * ZMod.stdAddChar (N := q) (β k * a) := by
      refine Finset.sum_congr rfl ?_
      intro a ha
      simpa [c] using hconst a
    _ = c * ∑ a : LongCodeValue q, ZMod.stdAddChar (N := q) (β k * a) := by
      rw [Finset.mul_sum]
    _ = c * (if β k = 0 then q else 0) := by
      rw [sum_stdAddChar_mul_eq_ite]
    _ = 0 := by
      simp [c, hk]

theorem avg_longCodePaperCoordinateDiscreteBlock_update_eq_zero
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    Probability.avg (fun a : LongCodeValue q =>
      longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
        (Function.update x k a) z) = 0 := by
  unfold Probability.avg longCodePaperCoordinateDiscreteBlock
  have hsum :
      ∑ a : LongCodeValue q,
        longCodePaperCoordinateDiscreteBlockC (q := q) (R := R) γ d k h
          (Function.update x k a) z = 0 :=
    sum_longCodePaperCoordinateDiscreteBlockC_update_eq_zero
      (q := q) (R := R) γ d k h x z
  have hre :
      (∑ a : LongCodeValue q,
        Complex.re
          (longCodePaperCoordinateDiscreteBlockC (q := q) (R := R) γ d k h
            (Function.update x k a) z)) = 0 := by
    simpa using congrArg Complex.re hsum
  rw [hre]
  simp

theorem avg_longCodePaperCoordinateLinearDiscrete_eq_zero
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    Probability.avg (fun a : LongCodeValue q =>
      deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h
        (Function.update x k a) z) *
      longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
        (Function.update x k a) z) = 0 := by
  have hbase :
      ∀ a : LongCodeValue q,
        deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h
          (Function.update x k a) z)
          =
        deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) := by
    intro a
    simp [longCodePaperCoordinateBase_update_discrete_active]
  simp_rw [hbase]
  let c :=
    deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z)
  let s : LongCodeValue q → ℝ := fun a =>
    longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
      (Function.update x k a) z
  calc
    Probability.avg (fun a : LongCodeValue q => c * s a)
      = c * Probability.avg s := by
          unfold Probability.avg
          simp_rw [div_eq_mul_inv]
          change (∑ a, c * s a) * ((Fintype.card (LongCodeValue q) : ℝ)⁻¹) =
            c * ((∑ a, s a) * ((Fintype.card (LongCodeValue q) : ℝ)⁻¹))
          calc
            (∑ a, c * s a) * ((Fintype.card (LongCodeValue q) : ℝ)⁻¹)
              = (c * ∑ a, s a) * ((Fintype.card (LongCodeValue q) : ℝ)⁻¹) := by
                  rw [Finset.mul_sum]
            _ = c * ((∑ a, s a) * ((Fintype.card (LongCodeValue q) : ℝ)⁻¹)) := by
                  ring
    _ = 0 := by
          rw [avg_longCodePaperCoordinateDiscreteBlock_update_eq_zero
            (q := q) (R := R) γ d k h x z]
          simp

theorem avg_longCodePaperCoordinateQuadraticDiscrete_eq_coeff_mul_avgSq
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    Probability.avg (fun a : LongCodeValue q =>
      (iteratedDeriv 2 Ψ
          (longCodePaperCoordinateBase (q := q) (R := R) γ d k h
            (Function.update x k a) z) / 2) *
        (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
          (Function.update x k a) z) ^ 2)
      =
    (iteratedDeriv 2 Ψ
        (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
      Probability.avg (fun a : LongCodeValue q =>
        (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
          (Function.update x k a) z) ^ 2) := by
  have hbase :
      ∀ a : LongCodeValue q,
        iteratedDeriv 2 Ψ
          (longCodePaperCoordinateBase (q := q) (R := R) γ d k h
            (Function.update x k a) z)
          =
        iteratedDeriv 2 Ψ
          (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) := by
    intro a
    simp [longCodePaperCoordinateBase_update_discrete_active]
  simp_rw [hbase]
  unfold Probability.avg
  simp_rw [div_eq_mul_inv]
  let c :=
    iteratedDeriv 2 Ψ
      (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) * (2 : ℝ)⁻¹
  let s : LongCodeValue q → ℝ := fun a =>
    (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h
      (Function.update x k a) z) ^ 2
  change (∑ a, c * s a) * ((Fintype.card (LongCodeValue q) : ℝ)⁻¹) =
    c * ((∑ a, s a) * ((Fintype.card (LongCodeValue q) : ℝ)⁻¹))
  calc
    (∑ a, c * s a) * ((Fintype.card (LongCodeValue q) : ℝ)⁻¹)
      = (c * ∑ a, s a) * ((Fintype.card (LongCodeValue q) : ℝ)⁻¹) := by
          rw [Finset.mul_sum]
    _ = c * ((∑ a, s a) * ((Fintype.card (LongCodeValue q) : ℝ)⁻¹)) := by
          ring

/-- Second-order Taylor expansion of `Ψ` at `Qtilde` with the discrete increment: if `|Ψ'''| ≤ M`,
the remainder is at most `(M / 6) |block|³`. -/
theorem abs_longCodePaperCoordinateDiscrete_remainder_le
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) (M : ℝ)
    (hΨ : MooUniformThirdDerivBound Ψ M)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    |Ψ (longCodePaperCoordinateDiscretePoly (q := q) (R := R) γ d k h x z) -
        (Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) +
          deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) *
            longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h x z +
          (iteratedDeriv 2 Ψ
              (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
            (longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h x z) ^ 2)|
      ≤
    M * ((1 : ℝ) / 6) *
      |longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h x z| ^ 3 := by
  rw [longCodePaperCoordinateDiscretePoly_eq_base_add_block]
  exact abs_sub_explicit_taylor_two_le_sixth
    (x := longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z)
    (δ := longCodePaperCoordinateDiscreteBlock (q := q) (R := R) γ d k h x z)
    (M := M) hΨ

/-- Second-order Taylor expansion of `Ψ` at `Qtilde` with the Gaussian increment: if `|Ψ'''| ≤ M`,
the remainder is at most `(M / 6) |block|³`. -/
theorem abs_longCodePaperCoordinateGaussian_remainder_le
    {q R : ℕ} [NeZero q]
    (γ : ℝ) (d : ℕ) (k : Fin R) (h : LongCodeRealFunc q R)
    (Ψ : ℝ → ℝ) (M : ℝ)
    (hΨ : MooUniformThirdDerivBound Ψ M)
    (x : LongCodePoint q R)
    (z : Fin (longCodePaperGaussianDim q R) → ℝ) :
    |Ψ (longCodePaperCoordinateGaussianPoly (q := q) (R := R) γ d k h x z) -
        (Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) +
          deriv Ψ (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) *
            longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z +
          (iteratedDeriv 2 Ψ
              (longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z) / 2) *
            (longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z) ^ 2)|
      ≤
    M * ((1 : ℝ) / 6) *
      |longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z| ^ 3 := by
  rw [longCodePaperCoordinateGaussianPoly_eq_base_add_block]
  exact abs_sub_explicit_taylor_two_le_sixth
    (x := longCodePaperCoordinateBase (q := q) (R := R) γ d k h x z)
    (δ := longCodePaperCoordinateGaussianBlock (q := q) (R := R) γ d k h x z)
    (M := M) hΨ

end

end
end UniqueGames
