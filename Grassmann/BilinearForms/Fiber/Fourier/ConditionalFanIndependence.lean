import Grassmann.BilinearForms.Fiber.Strip.CenteredStripWeighted

/-! Conditional independence for two arms of a frequency-space fan. -/

noncomputable section

namespace Grassmann.BilinearForms

open Grassmann.BilinearForms Boolean Classical

/-- Functions measurable in two frequency spaces are conditionally independent
over their exact intersection. -/
theorem tensorSubmoduleProjection_conditional_independent {p q r : ℕ}
    (U S T : Submodule F2 (TensorSpace p q r))
    (hUS : U ≤ S) (hinter : S ⊓ T = U)
    (v w : TensorSpace p q r → ℝ)
    (hv : ∀ x, tensorSubmoduleProjection S v x = v x)
    (hw : ∀ x, tensorSubmoduleProjection T w x = w x)
    (x : TensorSpace p q r) :
    tensorSubmoduleProjection U (fun y => v y * w y) x =
      tensorSubmoduleProjection U v x * tensorSubmoduleProjection U w x := by
  have hSw (y : TensorSpace p q r) :
      tensorSubmoduleProjection S w y = tensorSubmoduleProjection U w y := by
    calc
      tensorSubmoduleProjection S w y =
          tensorSubmoduleProjection S (tensorSubmoduleProjection T w) y := by
        congr 1
        funext z
        exact (hw z).symm
      _ = tensorSubmoduleProjection (S ⊓ T) w y :=
        tensorSubmoduleProjection_inter S T w y
      _ = tensorSubmoduleProjection U w y := by rw [hinter]
  calc
    tensorSubmoduleProjection U (fun y => v y * w y) x =
        tensorSubmoduleProjection U
          (fun y => tensorSubmoduleProjection S v y * w y) x := by
      congr 1
      funext y
      rw [hv]
    _ = tensorSubmoduleProjection U
          (fun y => tensorSubmoduleProjection S v y *
            tensorSubmoduleProjection S w y) x :=
      tensorSubmoduleProjection_conditional_product U S hUS v w x
    _ = tensorSubmoduleProjection U
          (fun y => tensorSubmoduleProjection U w y * v y) x := by
      congr 1
      funext y
      rw [hSw, hv]
      ring
    _ = tensorSubmoduleProjection U w x * tensorSubmoduleProjection U v x :=
      tensorSubmoduleProjection_pullout U w v x
    _ = tensorSubmoduleProjection U v x * tensorSubmoduleProjection U w x := by
      ring

/-- Squaring preserves measurability in a complete frequency subspace. -/
theorem tensorSubmoduleProjection_sq_fixed {p q r : ℕ}
    (S : Submodule F2 (TensorSpace p q r)) (v : TensorSpace p q r → ℝ)
    (hv : ∀ x, tensorSubmoduleProjection S v x = v x)
    (x : TensorSpace p q r) :
    tensorSubmoduleProjection S (fun y => v y ^ 2) x = v x ^ 2 := by
  calc
    tensorSubmoduleProjection S (fun y => v y ^ 2) x =
        tensorSubmoduleProjection S
          (fun y => tensorSubmoduleProjection S v y * v y) x := by
      congr 1
      funext y
      rw [hv]
      ring
    _ = tensorSubmoduleProjection S v x * tensorSubmoduleProjection S v x :=
      tensorSubmoduleProjection_pullout S v v x
    _ = v x ^ 2 := by rw [hv]; ring

end Grassmann.BilinearForms
