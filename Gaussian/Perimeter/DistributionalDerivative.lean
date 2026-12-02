import Gaussian.Perimeter.Basic
import Gaussian.Perimeter.TestField.Functions
import Mathlib.MeasureTheory.VectorMeasure.Basic
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-!
# The functional `F ↦ ∫ 1_A · div_γ F dγ` of a set `A`

For a set `A ⊆ ℝⁿ`, the functional `L_A(F) = ∫ 1_A · div_γ F dγ` on compactly supported `C¹`
vector fields (`distDerivFunctional`) is, up to sign, the Gaussian distributional derivative of
the indicator `1_A`. This module proves its linearity on `C1cField n` and the bound
`|L_A(F)| ≤ Per_γ(A)` for test fields `F` with `‖F(x)‖₂ ≤ 1` (`GaussianTestField`, defined in
`Gaussian.Perimeter.Basic`). The representing measures are constructed from these estimates in
`Gaussian.Perimeter.CoordMeasure` and `Gaussian.Perimeter.GaussGreenFromCoord`.
-/

namespace Gaussian

open scoped BigOperators
open Real _root_.MeasureTheory ProbabilityTheory

noncomputable section

variable {n : ℕ}

local notation3 "γn" =>
  (MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1))

/-!
## Test fields

`GaussianTestField` (from `Gaussian.Perimeter.Basic`) is the class of compactly supported `C¹`
vector fields with pointwise Euclidean norm at most `1`.
-/


/-!
## Linearity on `C¹_c` fields

`GaussianTestField` is not closed under addition/scaling (because of the pointwise `l2Norm ≤ 1`
constraint), so for linear-functional arguments we use the ambient space `C1cField n`.
-/

namespace distDerivFunctional

open _root_.MeasureTheory

lemma add (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) (F G : C1cField n) :
    gaussianBoundaryFunctional (n := n) (A := A) (F := (F + G : C1cField n)) =
      gaussianBoundaryFunctional (n := n) (A := A) (F := (F : C1cField n)) +
        gaussianBoundaryFunctional (n := n) (A := A) (F := (G : C1cField n)) := by
  rw [show (F + G : C1cField n).toFun =
    (F : (Fin n → ℝ) → (Fin n → ℝ)) + (G : (Fin n → ℝ) → (Fin n → ℝ)) by rfl]
  exact
    gaussianBoundaryFunctional_add_of_measurable (n := n) (A := A) hA
      (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))
      (G := (G : (Fin n → ℝ) → (Fin n → ℝ)))
      F.contDiff G.contDiff F.hasCompactSupport G.hasCompactSupport

lemma smul (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) (c : ℝ) (F : C1cField n) :
    gaussianBoundaryFunctional (n := n) (A := A) (F := (c • F : C1cField n)) =
      c * gaussianBoundaryFunctional (n := n) (A := A) (F := (F : C1cField n)) := by
  rw [show (c • F : C1cField n).toFun = c • (F : (Fin n → ℝ) → (Fin n → ℝ)) by rfl]
  exact
    gaussianBoundaryFunctional_smul_of_measurable (n := n) (A := A) hA c
      (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) F.contDiff F.hasCompactSupport

end distDerivFunctional

/-!
## The distributional derivative functional
-/

/-- The functional `L_A(F) = ∫ 1_A · div_γ F dγ` on Gaussian test fields; it equals
`gaussianBoundaryFunctional A F`. -/
def distDerivFunctional (A : Set (Fin n → ℝ)) (F : GaussianTestField (n := n)) : ℝ :=
  gaussianBoundaryFunctional (n := n) (A := A) (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))

lemma distDerivFunctional_linear_left (A : Set (Fin n → ℝ)) :
    (distDerivFunctional (n := n) A) = fun F => distDerivFunctional (n := n) A F := rfl

/-!
## Boundedness by the perimeter

`gaussianPerimeter A` is the supremum of `L_A(F)` over test fields with `‖F(x)‖₂ ≤ 1`. Since this
class is closed under negation, `|L_A(F)| ≤ gaussianPerimeter A`.
-/
/-- `|L_A(F)| ≤ Per_γ(A)` for every Gaussian test field `F` (in `ENNReal`). -/

theorem abs_distDerivFunctional_le_gaussianPerimeter (A : Set (Fin n → ℝ)) (F : GaussianTestField (n := n)) :
    ENNReal.ofReal |distDerivFunctional (n := n) A F| ≤ gaussianPerimeter (n := n) A := by
  classical
  set L : ℝ := distDerivFunctional (n := n) A F
  -- The defining set for `gaussianPerimeter`.
  set S : Set ENNReal :=
    ({I : ENNReal |
        ∃ F : GaussianTestField n,
          I = ENNReal.ofReal
            (gaussianBoundaryFunctional (n := n) (A := A)
              (F := (F : (Fin n → ℝ) → (Fin n → ℝ))))} ∪ {0})
  have hS : gaussianPerimeter (n := n) A = sSup S := by
    rfl

  -- `ENNReal.ofReal L ∈ S`.
  have hmemL : ENNReal.ofReal L ∈ S := by
    left
    refine ⟨F, ?_⟩
    simp [distDerivFunctional, L]

  -- `ENNReal.ofReal (-L) ∈ S`, using the negated test field.
  have hmemNegL : ENNReal.ofReal (-L) ∈ S := by
    left
    refine ⟨GaussianTestField.neg F, ?_⟩
    have hneg : distDerivFunctional (n := n) A (GaussianTestField.neg F) = -L := by
      -- `gaussianDiv` is odd in the field, hence the integral is odd.
      have hpoint :
          (fun x : Fin n → ℝ =>
              (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
                gaussianDiv (n := n) (GaussianTestField.neg F).field x) =
            fun x : Fin n → ℝ =>
              -((A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
                gaussianDiv (n := n) F.field x) := by
        funext x
        simp [GaussianTestField.neg, gaussianDiv_neg, mul_comm]
      have :
          gaussianBoundaryFunctional (n := n) (A := A)
              (F := (GaussianTestField.neg F : (Fin n → ℝ) → (Fin n → ℝ))) =
            -gaussianBoundaryFunctional (n := n) (A := A) (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) := by
        have hnegInt :
            (∫ x : Fin n → ℝ,
                -((A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
                  gaussianDiv (n := n) F.field x) ∂γn) =
              -∫ x : Fin n → ℝ,
                  (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
                    gaussianDiv (n := n) F.field x ∂γn := by
          simpa using
            (MeasureTheory.integral_neg
              (f := fun x : Fin n → ℝ =>
                (A.indicator (fun _ : Fin n → ℝ => (1 : ℝ)) x) *
                  gaussianDiv (n := n) F.field x))
        simp [gaussianBoundaryFunctional, hpoint, hnegInt]
      simpa [distDerivFunctional, L] using this
    have hneg2 :
        gaussianBoundaryFunctional (n := n) (A := A)
            (F := (GaussianTestField.neg F : (Fin n → ℝ) → (Fin n → ℝ))) =
          -gaussianBoundaryFunctional (n := n) (A := A) (F := (F : (Fin n → ℝ) → (Fin n → ℝ))) := by
      simpa [distDerivFunctional, L] using hneg
    simp [hneg2, distDerivFunctional, L]

  -- `|L| = max L (-L)`, then use `ENNReal.ofReal_max`.
  have habs :
      ENNReal.ofReal |L| = max (ENNReal.ofReal L) (ENNReal.ofReal (-L)) := by
    calc
      ENNReal.ofReal |L| = ENNReal.ofReal (max L (-L)) := by simp [abs_eq_max_neg]
      _ = max (ENNReal.ofReal L) (ENNReal.ofReal (-L)) := by
            simp

  -- Each of the max components is ≤ `sSup S`.
  have hLeL : ENNReal.ofReal L ≤ sSup S := le_sSup hmemL
  have hLeNegL : ENNReal.ofReal (-L) ≤ sSup S := le_sSup hmemNegL
  have hLeMax : max (ENNReal.ofReal L) (ENNReal.ofReal (-L)) ≤ sSup S :=
    max_le_iff.2 ⟨hLeL, hLeNegL⟩

  simpa [hS, habs, L] using hLeMax

lemma ofReal_abs_gaussianBoundaryFunctional_le_gaussianPerimeter
    (A : Set (Fin n → ℝ)) (F : GaussianTestField n) :
    ENNReal.ofReal
        |gaussianBoundaryFunctional (n := n) (A := A)
            (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| ≤
      gaussianPerimeter (n := n) A := by
  simpa [distDerivFunctional] using
    (abs_distDerivFunctional_le_gaussianPerimeter (n := n) (A := A) (F := F))

lemma abs_gaussianBoundaryFunctional_le_gaussianPerimeter_toReal
    (A : Set (Fin n → ℝ)) (F : GaussianTestField n) (hfin : gaussianPerimeter (n := n) A ≠ ⊤) :
    |gaussianBoundaryFunctional (n := n) (A := A)
          (F := (F : (Fin n → ℝ) → (Fin n → ℝ)))| ≤
      (gaussianPerimeter (n := n) A).toReal := by
  have h :=
    ofReal_abs_gaussianBoundaryFunctional_le_gaussianPerimeter (n := n) (A := A) F
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).1 h

/-!
## From the functional to a vector measure

The representation `L_A(F) = ∫ ⟪F, d(Dχ_A)⟫` by an `ℝⁿ`-valued measure is constructed
coordinatewise: for each `i`, the functional `φ ↦ L_A(φ eᵢ)` on scalar `C¹_c` tests is bounded in
the sup norm, extends to `C₀`, and is represented by a signed measure via the
Riesz–Markov–Kakutani theorem (`Gaussian.Perimeter.CoordMeasure`); the coordinate measures are
then assembled in `Gaussian.Perimeter.GaussGreenFromCoord`.
-/

end

end Gaussian
