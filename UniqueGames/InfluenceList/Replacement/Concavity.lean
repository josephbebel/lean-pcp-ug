import UniqueGames.InfluenceList.Replacement.Scalar.Taylor
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Strong

/-!
# Tangent-line bounds from strong concavity

The one-coordinate replacement argument uses pointwise inequalities of the form

`φ (x + a) - φ x ≤ φ' x * a - (c / 2) a²`.

This file derives them from `c`-strong concavity of `φ` on an interval (`StrongConcaveOn`), and
specializes them to the coordinate sections `z ↦ J z y` and `z ↦ J x z` of a two-variable
function `J`, such as Borell's function.
-/

namespace UniqueGames
section

noncomputable section

/--
A concave function on `[l, r]` that is differentiable at `x ∈ [l, r]` lies below its tangent line
at `x` on `[l, r]`: `φ z - φ x ≤ φ' x (z - x)`.
-/
theorem concaveOn_Icc_tangent_upper
    {φ : ℝ → ℝ} {l r x z : ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc l r) φ)
    (hx : x ∈ Set.Icc l r) (hz : z ∈ Set.Icc l r)
    (hdiff : DifferentiableAt ℝ φ x) :
    φ z - φ x ≤ deriv φ x * (z - x) := by
  by_cases hxz : x < z
  · have hslope :
        slope φ x z ≤ deriv φ x :=
      hconc.slope_le_deriv hx hz hxz hdiff
    have hpos : 0 < z - x := sub_pos.mpr hxz
    rw [slope_def_field] at hslope
    have hmul :
        φ z - φ x ≤ deriv φ x * (z - x) :=
      (div_le_iff₀ hpos).mp hslope
    exact hmul
  · by_cases hzx : z < x
    · have hslope :
          deriv φ x ≤ slope φ z x :=
        hconc.deriv_le_slope hz hx hzx hdiff
      have hpos : 0 < x - z := sub_pos.mpr hzx
      rw [slope_def_field] at hslope
      have hmul :
          deriv φ x * (x - z) ≤ φ x - φ z :=
        (le_div_iff₀ hpos).mp hslope
      nlinarith
    · have hzx_eq : z = x := le_antisymm (le_of_not_gt hxz) (le_of_not_gt hzx)
      rw [hzx_eq]
      simp

/--
If `φ` is `c`-strongly concave on `[l, r]` and differentiable at `x ∈ [l, r]`, then for
`z ∈ [l, r]`, `φ z - φ x ≤ φ' x (z - x) - (c / 2) (z - x)²`.
-/
theorem strongConcaveOn_Icc_tangent_upper
    {φ : ℝ → ℝ} {l r x z c : ℝ}
    (hstrong : StrongConcaveOn (Set.Icc l r) c φ)
    (hx : x ∈ Set.Icc l r) (hz : z ∈ Set.Icc l r)
    (hdiff : DifferentiableAt ℝ φ x) :
    φ z - φ x ≤ deriv φ x * (z - x) - (c / 2) * (z - x) ^ (2 : ℕ) := by
  let g : ℝ → ℝ := fun t => φ t + c / 2 * t ^ (2 : ℕ)
  have hconc_g : ConcaveOn ℝ (Set.Icc l r) g := by
    have h := (strongConcaveOn_iff_convex.mp hstrong)
    simpa [g, Real.norm_eq_abs, sq_abs] using h
  have hdiff_g : DifferentiableAt ℝ g x := by
    unfold g
    fun_prop
  have htangent :
      g z - g x ≤ deriv g x * (z - x) :=
    concaveOn_Icc_tangent_upper hconc_g hx hz hdiff_g
  have hderiv_g : deriv g x = deriv φ x + c * x := by
    unfold g
    change deriv (φ + fun t : ℝ => c / 2 * t ^ (2 : ℕ)) x =
      deriv φ x + c * x
    rw [deriv_add hdiff]
    · simp
      ring
    · fun_prop
  unfold g at htangent
  rw [hderiv_g] at htangent
  nlinarith

/--
If `z ↦ J z y` is `c`-strongly concave on `[l, r]` and differentiable at `x`, and
`x, x + a ∈ [l, r]`, then `J (x + a) y - J x y ≤ ∂ₓJ(x, y) a - (c / 2) a²`.
-/
theorem firstCoordinateStrongConcavityPointwise_le
    (J : ℝ → ℝ → ℝ) {l r x y a c : ℝ}
    (hstrong : StrongConcaveOn (Set.Icc l r) c (fun z : ℝ => J z y))
    (hx : x ∈ Set.Icc l r)
    (hxa : x + a ∈ Set.Icc l r)
    (hdiff : DifferentiableAt ℝ (fun z : ℝ => J z y) x) :
    J (x + a) y - J x y
      ≤ oneCoordJx J x y * a - (c / 2) * a ^ (2 : ℕ) := by
  have h :=
    strongConcaveOn_Icc_tangent_upper
      (φ := fun z : ℝ => J z y) (l := l) (r := r)
      (x := x) (z := x + a) (c := c)
      hstrong hx hxa hdiff
  simpa [oneCoordJx] using h

/--
If `z ↦ J x z` is `c`-strongly concave on `[l, r]` and differentiable at `y`, and
`y, y + b ∈ [l, r]`, then `J x (y + b) - J x y ≤ ∂_yJ(x, y) b - (c / 2) b²`.
-/
theorem secondCoordinateStrongConcavityPointwise_le
    (J : ℝ → ℝ → ℝ) {l r x y b c : ℝ}
    (hstrong : StrongConcaveOn (Set.Icc l r) c (fun z : ℝ => J x z))
    (hy : y ∈ Set.Icc l r)
    (hyb : y + b ∈ Set.Icc l r)
    (hdiff : DifferentiableAt ℝ (fun z : ℝ => J x z) y) :
    J x (y + b) - J x y
      ≤ oneCoordJy J x y * b - (c / 2) * b ^ (2 : ℕ) := by
  have h :=
    strongConcaveOn_Icc_tangent_upper
      (φ := fun z : ℝ => J x z) (l := l) (r := r)
      (x := y) (z := y + b) (c := c)
      hstrong hy hyb hdiff
  simpa [oneCoordJy] using h

end

end
end UniqueGames
