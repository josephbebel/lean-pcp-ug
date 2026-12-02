import Invariance.Mossel.CJ.ExponentialAbsorption

/-!
# Exponential absorption of the invariance-principle prefactor

The invariance bounds used for Theorem 4.2 of Mossel, *Gaussian bounds for noise
correlation of functions* (the invariance principle of Theorem 4.1, called CJ in Lean names,
applied to smoothed truncations), have a prefactor of the form

`constant * d * propBddCjAlphaFactor α d`,

where `propBddCjAlphaFactor α d = (16 √2 / √α)^d` comes from the hypercontractivity bound for
random variables with finitely many atoms of probability at least `α`. This file bounds that
expression by a pure exponential `A^d`. It is the arithmetic step that turns the
ordered-hybrid invariance estimate into the `C₁ * A^d` low-degree hypotheses of the
smoothed-truncation theorems.
-/

namespace Invariance.Mossel

open scoped BigOperators


noncomputable section

/-- The base `16 √2 / √α` of the exponential factor `propBddCjAlphaFactor α d`. -/
def propBddCjAlphaBase (α : ℝ) : ℝ :=
  (16 * Real.sqrt 2) / Real.sqrt α

theorem propBddCjAlphaBase_nonneg {α : ℝ} :
    0 ≤ propBddCjAlphaBase α := by
  unfold propBddCjAlphaBase
  positivity

theorem propBddCjAlphaFactor_eq_base_pow (α : ℝ) (d : ℕ) :
    propBddCjAlphaFactor α d = propBddCjAlphaBase α ^ d := by
  rfl

/--
The linear-times-exponential prefactor `C * d * (16 √2 / √α)^d` is at most
`(2 max(C, 1) max(16 √2 / √α, 1))^d`.
-/
theorem cjLinearPrefactor_propBdd_le_absorbBase_pow
    {α C : ℝ} :
    ∀ d : ℕ,
      C * (d : ℝ) * propBddCjAlphaFactor α d
        ≤ (2 * max C 1 * max (propBddCjAlphaBase α) 1) ^ d := by
  intro d
  simpa [propBddCjAlphaFactor_eq_base_pow, mul_assoc] using
    (mul_nat_mul_pow_le_maxAbsorb_pow
      (C := C) (B := propBddCjAlphaBase α)
      propBddCjAlphaBase_nonneg d)

/--
The absorbed base is strictly larger than `1`, independently of the sign of the scalar
prefactor.
-/
theorem one_lt_cjAbsorbBase (α C : ℝ) :
    1 < 2 * max C 1 * max (propBddCjAlphaBase α) 1 := by
  have hC : 1 ≤ max C 1 := le_max_right C 1
  have hB : 1 ≤ max (propBddCjAlphaBase α) 1 :=
    le_max_right (propBddCjAlphaBase α) 1
  nlinarith

/-- The scalar prefactor `2 (Cline / 6) k³` in the invariance bound for the product
`truncProd` smoothed by `transitionSmoothClamp`. -/
def transitionClampProductCjPrefactor (Cline : ℝ) (k : ℕ) : ℝ :=
  2 * (Cline / 6) * (k : ℝ) ^ (3 : ℕ)

/-- The exponential base absorbing `transitionClampProductCjPrefactor Cline k` and the
hypercontractivity factor. -/
def transitionClampProductCjAbsorbBase (α Cline : ℝ) (k : ℕ) : ℝ :=
  2 * max (transitionClampProductCjPrefactor Cline k) 1 *
    max (propBddCjAlphaBase α) 1

theorem one_lt_transitionClampProductCjAbsorbBase
    (α Cline : ℝ) (k : ℕ) :
    1 < transitionClampProductCjAbsorbBase α Cline k := by
  exact one_lt_cjAbsorbBase α (transitionClampProductCjPrefactor Cline k)

/--
The full prefactor of the invariance bound for the smoothed product `truncProd` is at most
`transitionClampProductCjAbsorbBase α Cline k ^ d`. This is the arithmetic content behind the
`C₁ A^d λ^{-2} √τ` low-degree hypothesis for `χ = truncProd`.
-/
theorem transitionClampProductCjPrefactor_propBdd_le_absorbBase_pow
    (α Cline : ℝ) (k d : ℕ) :
    2 * (d : ℝ) * (Cline / 6) * (k : ℝ) ^ (3 : ℕ) *
        propBddCjAlphaFactor α d
      ≤ transitionClampProductCjAbsorbBase α Cline k ^ d := by
  have h :=
    cjLinearPrefactor_propBdd_le_absorbBase_pow
      (α := α) (C := transitionClampProductCjPrefactor Cline k) d
  calc
    2 * (d : ℝ) * (Cline / 6) * (k : ℝ) ^ (3 : ℕ) *
        propBddCjAlphaFactor α d
        =
      transitionClampProductCjPrefactor Cline k * (d : ℝ) *
        propBddCjAlphaFactor α d := by
        unfold transitionClampProductCjPrefactor
        ring
    _ ≤ transitionClampProductCjAbsorbBase α Cline k ^ d := by
        simpa [transitionClampProductCjAbsorbBase] using h

/-- The scalar prefactor `2 (40 / 6) k³` in the invariance bound for `trunc` with the explicit
smoothing `ζ`. -/
def explicitZetaCjPrefactor (k : ℕ) : ℝ :=
  2 * (40 / 6) * (k : ℝ) ^ (3 : ℕ)

/-- The exponential base absorbing `explicitZetaCjPrefactor k` and the hypercontractivity
factor. -/
def explicitZetaCjAbsorbBase (α : ℝ) (k : ℕ) : ℝ :=
  2 * max (explicitZetaCjPrefactor k) 1 * max (propBddCjAlphaBase α) 1

theorem one_lt_explicitZetaCjAbsorbBase (α : ℝ) (k : ℕ) :
    1 < explicitZetaCjAbsorbBase α k := by
  exact one_lt_cjAbsorbBase α (explicitZetaCjPrefactor k)

/--
The full prefactor of the invariance bound for the explicit smoothing of `trunc` is at most
`explicitZetaCjAbsorbBase α k ^ d`. This is the arithmetic content behind the
`C₁ A^d λ^{-1} √τ` low-degree hypothesis for `ζ = trunc`.
-/
theorem explicitZetaCjPrefactor_propBdd_le_absorbBase_pow
    (α : ℝ) (k d : ℕ) :
    2 * (d : ℝ) * (40 / 6) * (k : ℝ) ^ (3 : ℕ) *
        propBddCjAlphaFactor α d
      ≤ explicitZetaCjAbsorbBase α k ^ d := by
  have h :=
    cjLinearPrefactor_propBdd_le_absorbBase_pow
      (α := α) (C := explicitZetaCjPrefactor k) d
  calc
    2 * (d : ℝ) * (40 / 6) * (k : ℝ) ^ (3 : ℕ) *
        propBddCjAlphaFactor α d
        =
      explicitZetaCjPrefactor k * (d : ℝ) *
        propBddCjAlphaFactor α d := by
        unfold explicitZetaCjPrefactor
        ring
    _ ≤ explicitZetaCjAbsorbBase α k ^ d := by
        simpa [explicitZetaCjAbsorbBase] using h

end

end Invariance.Mossel
