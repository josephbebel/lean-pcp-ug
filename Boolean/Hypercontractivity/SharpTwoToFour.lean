import Boolean.Hypercontractivity.Bonami

/-!
# Sharp `2 → 4` hypercontractivity on the cube (Bonami–Beckner)

If `3ρ² ≤ 1` then `avg |T_ρ f|⁴ ≤ (avg |f|²)²` (`hypercontractive_2_4_sharp`). This restates
`hypercontractive_2_4` (`Boolean.Hypercontractivity.Bonami`), which is proved by tensorizing the
one-coordinate Bonami inequality in the Fourier basis.
-/

namespace Boolean.Cube

open scoped BigOperators

/-- **Sharp `2 → 4` hypercontractivity**: if `3ρ² ≤ 1`, then `E[|T_ρ f|⁴] ≤ (E[|f|²])²`. -/
theorem hypercontractive_2_4_sharp
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (hρ : 3 * ρ^2 ≤ 1) (f : Ω ι → ℝ) :
    avg (fun x => |Tρ ρ f x|^4) ≤ (avg (fun x => (|f x|)^2))^2 :=
  hypercontractive_2_4 (ι := ι) ρ hρ f

end Boolean.Cube

