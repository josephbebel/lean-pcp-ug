import UniqueGames.InfluenceList.Replacement.Concavity

/-!
# Second-derivative criteria for one-coordinate strong concavity

In the separated-variance case of one-coordinate replacement, the analytic input is a Hessian
upper bound `J_xx ≤ -c₀` (resp. `J_yy ≤ -c₀`) on an interval, while the replacement theorem uses
the tangent-line inequality with quadratic loss
`J(x + a, y) - J(x, y) ≤ J_x(x, y) a - (c₀/2) a²`. This file derives the inequality from the
second-derivative bound, by first proving `c₀`-strong concavity on the interval.
-/

namespace UniqueGames
section

noncomputable section

/--
On an interval, a `C²` scalar function with second derivative bounded above by
`-c` is `c`-strongly concave.
-/
theorem strongConcaveOn_Icc_of_secondDeriv_le
    {φ : ℝ → ℝ} {l r c : ℝ}
    (hφ : ContDiff ℝ 2 φ)
    (hsecond :
      ∀ z : ℝ, z ∈ Set.Icc l r → iteratedDeriv 2 φ z ≤ -c) :
    StrongConcaveOn (Set.Icc l r) c φ := by
  rw [strongConcaveOn_iff_convex]
  let g : ℝ → ℝ := fun t => φ t + c / 2 * t ^ (2 : ℕ)
  have hg_cont : ContDiff ℝ 2 g := by
    unfold g
    fun_prop
  have hconc : ConcaveOn ℝ (Set.Icc l r) g := by
    refine concaveOn_of_deriv2_nonpos' (convex_Icc l r) ?_ ?_ ?_
    · exact (hg_cont.differentiable (by norm_num)).differentiableOn
    · exact (hg_cont.differentiable_deriv_two).differentiableOn
    · intro z hz
      have hiter_add :
          iteratedDeriv 2 g z = iteratedDeriv 2 φ z + c := by
        unfold g
        have hφ_at : ContDiffAt ℝ 2 φ z := hφ.contDiffAt
        have hquad_at :
            ContDiffAt ℝ 2 (fun t : ℝ => c / 2 * t ^ (2 : ℕ)) z := by
          fun_prop
        change iteratedDeriv 2 (φ + fun t : ℝ => c / 2 * t ^ (2 : ℕ)) z =
          iteratedDeriv 2 φ z + c
        rw [iteratedDeriv_add hφ_at hquad_at]
        have hquad :
            iteratedDeriv 2 (fun t : ℝ => c / 2 * t ^ (2 : ℕ)) z = c := by
          have htmp :=
            iteratedDeriv_const_mul (𝕜 := ℝ) (n := 2)
              (f := fun t : ℝ => t ^ (2 : ℕ)) (x := z) (c / 2)
              (by fun_prop : ContDiffAt ℝ 2 (fun t : ℝ => t ^ (2 : ℕ)) z)
          rw [htmp, iteratedDeriv_pow]
          norm_num
        rw [hquad]
      rw [← iteratedDeriv_eq_iterate, hiter_add]
      linarith [hsecond z hz]
  simpa [g, Real.norm_eq_abs, sq_abs] using hconc

/--
Tangent-line bound with quadratic loss in the first coordinate: if `z ↦ J z y` is `C²` with
second derivative at most `-c` on `[l, r]` and `x, x + a ∈ [l, r]`, then
`J (x + a) y - J x y ≤ J_x(x, y) a - (c/2) a²`.
-/
theorem firstCoordinateSecondDerivUpperPointwise_le
    (J : ℝ → ℝ → ℝ) {l r x y a c : ℝ}
    (hsec : ContDiff ℝ 2 (fun z : ℝ => J z y))
    (hsecond :
      ∀ z : ℝ, z ∈ Set.Icc l r →
        iteratedDeriv 2 (fun w : ℝ => J w y) z ≤ -c)
    (hx : x ∈ Set.Icc l r)
    (hxa : x + a ∈ Set.Icc l r) :
    J (x + a) y - J x y
      ≤ oneCoordJx J x y * a - (c / 2) * a ^ (2 : ℕ) := by
  have hstrong :
      StrongConcaveOn (Set.Icc l r) c (fun z : ℝ => J z y) :=
    strongConcaveOn_Icc_of_secondDeriv_le hsec hsecond
  have hdiff :
      DifferentiableAt ℝ (fun z : ℝ => J z y) x :=
    (hsec.differentiable (by norm_num)).differentiableAt
  exact firstCoordinateStrongConcavityPointwise_le
    (J := J) (x := x) (y := y) (a := a) (c := c)
    hstrong hx hxa hdiff

/--
Tangent-line bound with quadratic loss in the second coordinate, symmetric to
`firstCoordinateSecondDerivUpperPointwise_le`.
-/
theorem secondCoordinateSecondDerivUpperPointwise_le
    (J : ℝ → ℝ → ℝ) {l r x y b c : ℝ}
    (hsec : ContDiff ℝ 2 (fun z : ℝ => J x z))
    (hsecond :
      ∀ z : ℝ, z ∈ Set.Icc l r →
        iteratedDeriv 2 (fun w : ℝ => J x w) z ≤ -c)
    (hy : y ∈ Set.Icc l r)
    (hyb : y + b ∈ Set.Icc l r) :
    J x (y + b) - J x y
      ≤ oneCoordJy J x y * b - (c / 2) * b ^ (2 : ℕ) := by
  have hstrong :
      StrongConcaveOn (Set.Icc l r) c (fun z : ℝ => J x z) :=
    strongConcaveOn_Icc_of_secondDeriv_le hsec hsecond
  have hdiff :
      DifferentiableAt ℝ (fun z : ℝ => J x z) y :=
    (hsec.differentiable (by norm_num)).differentiableAt
  exact secondCoordinateStrongConcavityPointwise_le
    (J := J) (x := x) (y := y) (b := b) (c := c)
    hstrong hy hyb hdiff

end

end
end UniqueGames
