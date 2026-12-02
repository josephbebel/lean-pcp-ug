import Hardness.ThreeLin.Regular.Bundle

/-!
# Explicit numbering of the regularized instance

The variables and equations of the regularized instance are numbered by explicit equivalences
built from `finProdFinEquiv` and `finSumFinEquiv` along the sum/product shape of `RV` and `REq`;
`regOut E J` is the resulting `BundledThreeLin`. This is the instance that the polynomial-time
writer of `Hardness.ThreeLin.exists_fp_regularizeWriter` outputs.
-/

namespace Hardness.ThreeLin.Regular

open UniqueGames.DKKMS

variable (E : ExpanderFamily) (J : RawThreeLin)

/-- Numbering of a product: `(x, y) ↦ e₂ y + b · e₁ x` (first coordinate major). -/
def eqProd {α β : Type*} {a b : ℕ} (e₁ : α ≃ Fin a) (e₂ : β ≃ Fin b) : α × β ≃ Fin (a * b) :=
  (e₁.prodCongr e₂).trans finProdFinEquiv

/-- Numbering of a sum: the left summand gets `0, …, a - 1`, the right one `a, …, a + b - 1`. -/
def eqSum {α β : Type*} {a b : ℕ} (e₁ : α ≃ Fin a) (e₂ : β ≃ Fin b) : α ⊕ β ≃ Fin (a + b) :=
  (e₁.sumCongr e₂).trans finSumFinEquiv

/-- Occurrence `(k, p)` has number `3 k + p`. -/
def eOcc : Occ J ≃ Fin (J.length * 3) := finProdFinEquiv

/-- Number of core gadgets. -/
def nCore : ℕ := J.length * 3 * (E.degree + 1) + J.length * 3 * E.degree

/-- Number of pads. -/
def nPad : ℕ := J.length * 3 * (E.degree + 1) + (J.length * 3 + nCore E J * (5 * 3))

/-- Core gadget numbering: cycle edges first, then darts. -/
def eCore : CoreId E J ≃ Fin (nCore E J) :=
  eqSum (eqProd (eOcc J) (Equiv.refl _)) (eqProd (eOcc J) (Equiv.refl _))

/-- Pad numbering: cloud pads, extra main-variable pads, core-variable pads. -/
def ePad : PadId E J ≃ Fin (nPad E J) :=
  eqSum (eqProd (eOcc J) (Equiv.refl _))
    (eqSum (eOcc J) (eqProd (eCore E J) (eqProd (Equiv.refl (Fin 5)) (Equiv.refl (Fin 3)))))

/-- Number of variables. -/
def nRV : ℕ := J.length * 3 * (E.degree + 1) + (nCore E J * 5 + nPad E J * 13)

/-- Number of equations. -/
def nREq : ℕ := J.length + (nCore E J * 4 + nPad E J * 22)

/-- Variable numbering: cloud variables, core variables, pad variables. -/
def eRV : RV E J ≃ Fin (nRV E J) :=
  eqSum (eqProd (eOcc J) (Equiv.refl _))
    (eqSum (eqProd (eCore E J) (Equiv.refl _)) (eqProd (ePad E J) (Equiv.refl _)))

/-- Equation numbering: main equations, core equations, pad equations. -/
def eREq : REq E J ≃ Fin (nREq E J) :=
  eqSum (Equiv.refl _)
    (eqSum (eqProd (eCore E J) (Equiv.refl _)) (eqProd (ePad E J) (Equiv.refl _)))

/-- The regularized instance `eqn E J` as a `BundledThreeLin`, with variables numbered by `eRV`
and equations by `eREq`. -/
noncomputable def regOut : BundledThreeLin := bundleOf (eRV E J) (eREq E J)

/-- `regOut E J` is a relabelled copy of the regularized instance. -/
theorem regOut_presents : Presents (regOut E J) E J := presents_bundleOf _ _

end Hardness.ThreeLin.Regular
