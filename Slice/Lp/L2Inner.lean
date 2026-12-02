import Probability.Average.Basic
import Slice.Basic
import Slice.Walk

/-!
# L² inner product on the slice

The uniform-measure inner product `l2Inner` (notation `⟨f, g⟩₂`), the squared norm `l2NormSq`
(notation `‖f‖₂²`) and the `variance` of a function on `Slice n m`.
-/

namespace Slice


variable {n m : ℕ}


/--
Standard L² inner product on functions over the slice.

⟨f, g⟩ := E[f · g] = (1/|Ω|) ∑_S f(S) · g(S)
-/
noncomputable def l2Inner (f g : Slice n m → ℝ) : ℝ :=
  Probability.avg (fun S => f S * g S)

notation "⟨" f ", " g "⟩₂" => l2Inner f g

/--
L² norm: ‖f‖₂² = ⟨f, f⟩ = E[f²]
-/
noncomputable def l2NormSq (f : Slice n m → ℝ) : ℝ :=
  l2Inner f f

notation "‖" f "‖₂²" => l2NormSq f

/--
Variance of a function: Var[f] = E[f²] - E[f]²
-/
noncomputable def variance (f : Slice n m → ℝ) : ℝ :=
  l2NormSq f - (mean f) ^ 2
end Slice
