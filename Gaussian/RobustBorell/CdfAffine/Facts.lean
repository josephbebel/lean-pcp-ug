import Gaussian.RobustBorell.CdfAffine.Basic
import Gaussian.RobustBorell.Base.L1Triangle

/-!
# Triangle inequality through `cdfAffine`

The Gaussian `L¹` triangle inequality `‖f - Φ(⟪a, ·⟫ - b)‖₁ ≤ ‖f - g‖₁ + ‖g - Φ(⟪a, ·⟫ - b)‖₁`
for measurable `[0,1]`-valued `f` and `g`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

noncomputable section

variable {n : ℕ}

lemma gaussianL1Distance'_triangle_of_range01_cdfAffine
    (f g : (Fin n → ℝ) → ℝ)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg01 : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (a : Fin n → ℝ) (b : ℝ) :
    gaussianL1Distance' n f (cdfAffine (n := n) a b) ≤
      gaussianL1Distance' n f g + gaussianL1Distance' n g (cdfAffine (n := n) a b) := by
  exact gaussianL1Distance'_triangle_of_range01 (n := n)
    (f := f) (g := g) (h := cdfAffine (n := n) a b)
    hf_meas hg_meas (measurable_cdfAffine (n := n) a b)
    hf01 hg01 (range01_cdfAffine (n := n) a b)

end
