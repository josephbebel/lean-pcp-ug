import Invariance.FKMW.SmoothError.BoundCutoffPow4
import Invariance.FKMW.SmoothError.SecondMomentBounds

/-!
# Smooth-error second-moment budget

`SmoothErrorBudget` bundles `p`, `C` and a slice function `f`; its `value` is
`C² · (E_G[(Hf̃)²] + E_μp[(Hf̃)²])`, where `f̃ = f - avg f` and `H` is the harmonic extension
evaluated on the scaled Gaussian and on the `p`-biased cube. The file also names the
expressions `enSmoothCutoffPow4At`, `enChooseMSecondMomentBoundAt`, `enReducedCutoffPow4At` and
`enSmoothCutoffPow4NoB0At` that appear in the smooth-error bound when the mollification indices
are `kFromSigma σ` and `kFromSigmaPow4 σ` (the cutoffPow4 regime).
-/

open Finset

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section

open CubeGaussian

/-- The data of the smooth-error second-moment budget: a bias `p`, the Lipschitz constant `C` of
the test function, and a function `f` on the slice `Slice n r`. -/
structure SmoothErrorBudget (n r : ℕ) where
  p : ℝ
  C : ℝ
  f : Slice n r → ℝ

/-- The budget with the given `p`, `C` and `f`. -/
noncomputable def smoothErrorBudget
    (n r : ℕ) (p C : ℝ) (f : Slice n r → ℝ) : SmoothErrorBudget n r where
  p := p
  C := C
  f := f

namespace SmoothErrorBudget
open Probability Slice Boolean

/-- The centered function `f - avg f` on the slice. -/
noncomputable def centered {n r : ℕ} (budget : SmoothErrorBudget n r) : Slice n r → ℝ :=
  fun S => budget.f S - avg budget.f

/-- Unapplied (η-expanded) form of `centered`.  The auto-generated equation lemma only fires on
fully applied occurrences `budget.centered S`, so rewriting the bare function (as it appears
under `harmonicExtension`) needs this. -/
lemma centered_def {n r : ℕ} (budget : SmoothErrorBudget n r) :
    budget.centered = fun S => budget.f S - avg budget.f := rfl

/-- `E_G[(H f̃)²]`: the second moment of the harmonic extension of the centered function under
the Gaussian measure scaled by `√(p(1-p))`. -/
noncomputable def gaussianSecondMoment {n r : ℕ} (budget : SmoothErrorBudget n r) : ℝ :=
  Gaussian.gaussianMean n (fun z : Fin n → ℝ =>
    (harmonicExtension (n := n) (r := r) budget.centered
      (fun i => Real.sqrt (budget.p * (1 - budget.p)) * z i)) ^ (2 : ℕ))

/-- `E_{μ_p}[(H f̃)²]`: the second moment of the harmonic extension of the centered function under
the `p`-biased cube measure. -/
noncomputable def cubeSecondMoment {n r : ℕ} (budget : SmoothErrorBudget n r) : ℝ :=
  cubeMeanP n budget.p (fun x : Fin n → Bool =>
    (harmonicExtensionBool (n := n) (r := r) budget.centered x) ^ (2 : ℕ))

/-- The budget value `C² · (E_G[(H f̃)²] + E_{μ_p}[(H f̃)²])`. -/
noncomputable def value {n r : ℕ} (budget : SmoothErrorBudget n r) : ℝ :=
  budget.C ^ (2 : ℕ) * (budget.gaussianSecondMoment + budget.cubeSecondMoment)

lemma value_eq_nnreal {n r : ℕ} (budget : SmoothErrorBudget n r)
    (hC_pos : 0 < budget.C) :
    budget.value =
      (((⟨budget.C, le_of_lt hC_pos⟩ : NNReal) : ℝ) ^ (2 : ℕ)) *
        (budget.gaussianSecondMoment + budget.cubeSecondMoment) := by
  simp [value]

end SmoothErrorBudget

/-- The smooth-error term `EnSmooth` with `M = 1` and mollification indices `kFromSigma σ` and
`kFromSigmaPow4 σ`. -/
noncomputable def enSmoothCutoffPow4At (n : ℕ) (p : ℝ) (d : ℕ) (tau sigma : ℝ) : ℝ :=
  EnSmooth_prod_triBump_mollify n p d tau sigma 1 (kFromSigma sigma) (kFromSigmaPow4 sigma)

/-- The bound `2·C·rOut(kPsi) + (a if b = 0, else 6·C·√a)` on the error term
`EnBound_prod_triBump_chooseM_cutoffPow4` (the error after optimizing the truncation height `M`),
where `a` is the smooth-error term, `b` the budget value and `rOut(kPsi)` the outer radius of
the mollifier bump of index `kPsi`. -/
noncomputable def enChooseMSecondMomentBoundAt (C : ℝ) (kPsi : ℕ) (a b : ℝ) : ℝ :=
  (2 * (C * (LipschitzSmoothApprox1D.mollifierBump kPsi).rOut)) +
    (if b = 0 then a else (6 : ℝ) * C * Real.sqrt a)

/-- The reduced bound `Cσ/2 + 32a/σ` (if `b = 0`) or `Cσ/2 + 192·C·√a/σ` (otherwise) on
`En/(σ/32)`, where `a` is the smooth-error term and `b` the budget value. -/
noncomputable def enReducedCutoffPow4At (sigma C a b : ℝ) : ℝ :=
  (C * sigma) / 2 +
    (if b = 0 then (32 * a / sigma) else (192 * C * Real.sqrt a / sigma))

/-- `192·C·√a/σ`, replaced by `0` when the budget value `b` is `0`. -/
noncomputable def enSmoothCutoffPow4NoB0At (sigma C a b : ℝ) : ℝ :=
  if b = 0 then 0 else 192 * C * Real.sqrt a / sigma

end

end

end

end Invariance.FKMW
