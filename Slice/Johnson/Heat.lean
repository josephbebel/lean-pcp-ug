import Slice.Johnson.DegreeProj

/-!
# The slice heat operator

The noise operator `sliceHeat ρ` on functions on the slice, defined through the degree
projections `degreeProj`.
-/

namespace Slice

/--
The slice heat (noise) operator `T_ρ` with correlation parameter `ρ`, defined through the
spectral decomposition: `T_ρ f = ∑_{d ≤ t} ρ^d · f^{=d}` with `t = min(r, n - r)`.
-/
noncomputable def sliceHeat {n r : ℕ} (ρ : ℝ) (f : Slice n r → ℝ) : Slice n r → ℝ :=
  let t := Nat.min r (n - r)
  fun S => ∑ d ∈ Finset.range (t + 1), ρ^d * (degreeProj d f) S
end Slice
