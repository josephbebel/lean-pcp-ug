import Mathlib.Analysis.Complex.Exponential
import Grassmann.BilinearForms.ProjectionFromTail

/-!
# Derivative cocycles and unit phases

The algebraic identities (4.2) and (4.3) of Lemma 4.2 of "Boolean Degree-One Functions on Binary
Bilinear Forms Graphs". Additive derivatives `D_t a(z) = a(z + t) - a(z)` obey the cocycle law,
and over `F₂` translation by the derivative direction negates the derivative. Exponentiating by
`π i` turns these into the multiplicative cocycle law and the conjugate antisymmetry of the
phases `exp(π i D_t a(z))`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Additive directional derivative on a binary vector space. -/
def additiveDerivative {q : ℕ} (t : Fin q → F2) (a : (Fin q → F2) → ℝ)
    (z : Fin q → F2) : ℝ :=
  a (z + t) - a z

/-- The additive derivative cocycle `D_{s+t} a(z) = D_s a(z + t) + D_t a(z)`. -/
theorem additiveDerivative_add {q : ℕ} (s t : Fin q → F2)
    (a : (Fin q → F2) → ℝ) (z : Fin q → F2) :
    additiveDerivative (s + t) a z =
      additiveDerivative s a (z + t) + additiveDerivative t a z := by
  unfold additiveDerivative
  rw [show z + (s + t) = z + t + s by abel]
  ring

/-- Over `F₂`, translating by the derivative direction negates the derivative. -/
theorem additiveDerivative_translate_self {q : ℕ} (t : Fin q → F2)
    (a : (Fin q → F2) → ℝ) (z : Fin q → F2) :
    additiveDerivative t a (z + t) = -additiveDerivative t a z := by
  unfold additiveDerivative
  rw [show z + t + t = z by
    funext i
    simp [f2_add_self, add_assoc]]
  ring

/-- The unit phase `exp(π i D_t a(z))`. -/
def derivativePhase {q : ℕ} (a : (Fin q → F2) → ℝ) (t z : Fin q → F2) : ℂ :=
  Complex.exp (Real.pi * (additiveDerivative t a z : ℂ) * Complex.I)

/-- Derivative phases have complex norm one. -/
@[simp] theorem norm_derivativePhase {q : ℕ} (a : (Fin q → F2) → ℝ)
    (t z : Fin q → F2) :
    ‖derivativePhase a t z‖ = 1 := by
  rw [derivativePhase, Complex.norm_exp]
  simp

/-- Multiplicative phase cocycle induced by the additive derivative cocycle. -/
theorem derivativePhase_add {q : ℕ} (a : (Fin q → F2) → ℝ)
    (s t z : Fin q → F2) :
    derivativePhase a (s + t) z = derivativePhase a s (z + t) * derivativePhase a t z := by
  unfold derivativePhase
  rw [additiveDerivative_add]
  rw [show Real.pi * ((additiveDerivative s a (z + t) + additiveDerivative t a z : ℝ) : ℂ) *
      Complex.I =
      Real.pi * (additiveDerivative s a (z + t) : ℂ) * Complex.I +
        Real.pi * (additiveDerivative t a z : ℂ) * Complex.I by
    push_cast
    ring]
  rw [Complex.exp_add]

/-- Phase antisymmetry: translation by `t` complex-conjugates the phase. -/
theorem derivativePhase_translate_self {q : ℕ} (a : (Fin q → F2) → ℝ)
    (t z : Fin q → F2) :
    derivativePhase a t (z + t) = starRingEnd ℂ (derivativePhase a t z) := by
  unfold derivativePhase
  rw [additiveDerivative_translate_self]
  rw [← Complex.exp_conj]
  congr 1
  push_cast
  simp

end
end Grassmann.BilinearForms
