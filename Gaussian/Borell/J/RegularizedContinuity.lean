import Gaussian.Borell.J.ContinuousAtBoundary
import Gaussian.Borell.J.ProductDomination

/-!
# Uniform approximation by the regularized Borell function

The regularization `J_{ρ,δ}` (`borellJRegularized`) moves both arguments of `borellJ` from
`[0,1]` into `[δ, 1 - δ]`. Since `borellJ` is continuous, hence uniformly continuous, on the
compact unit square (for `0 < ρ < 1`), `J_{ρ,δ}` converges uniformly to `borellJ` on `[0,1]²` as
`δ → 0` (`exists_delta_borellJRegularized_uniform_close`).
-/

namespace Gaussian

noncomputable section

/-- The unit square in the two endpoint variables of `borellJ`. -/
def borellJUnitSquare : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

/-- `borellJ` is continuous on the closed unit square. -/
theorem borellJ_continuousOn_unitSquare
    {ρ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) :
    ContinuousOn (fun p : ℝ × ℝ => borellJ p.1 p.2 ρ) borellJUnitSquare := by
  intro p hp
  have hx : 0 ≤ p.1 ∧ p.1 ≤ 1 := by
    simpa [borellJUnitSquare] using hp.1
  have hy : 0 ≤ p.2 ∧ p.2 ≤ 1 := by
    simpa [borellJUnitSquare] using hp.2
  exact (borellJ_continuousAt_Icc p.1 p.2 ρ hx hy hρ).continuousWithinAt

/-- Uniform continuity of `borellJ` on `[0,1]²` for `0 < ρ < 1`: for every `ε > 0` there is
`0 < η ≤ 1/2` such that `|J(x', y'; ρ) - J(x, y; ρ)| ≤ ε` whenever all four points lie in
`[0,1]`, `|x' - x| ≤ η` and `|y' - y| ≤ η`.

The modulus is stated coordinatewise because the regularization moves the two coordinates
separately. -/
theorem exists_borellJ_coord_modulus_unitSquare
    {ρ ε : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
      ∀ x y x' y' : ℝ,
        (0 ≤ x ∧ x ≤ 1) →
        (0 ≤ y ∧ y ≤ 1) →
        (0 ≤ x' ∧ x' ≤ 1) →
        (0 ≤ y' ∧ y' ≤ 1) →
        |x' - x| ≤ η →
        |y' - y| ≤ η →
          |borellJ x' y' ρ - borellJ x y ρ| ≤ ε := by
  have hcompact : IsCompact borellJUnitSquare := by
    dsimp [borellJUnitSquare]
    exact (isCompact_Icc.prod isCompact_Icc)
  have hunif :
      UniformContinuousOn
        (fun p : ℝ × ℝ => borellJ p.1 p.2 ρ) borellJUnitSquare :=
    hcompact.uniformContinuousOn_of_continuous
      (borellJ_continuousOn_unitSquare hρ)
  rcases (Metric.uniformContinuousOn_iff.mp hunif) ε hε with
    ⟨r, hr_pos, hr⟩
  let η : ℝ := min (r / 2) (1 / 2)
  have hη_pos : 0 < η := by
    dsimp [η]
    exact lt_min (by linarith) (by norm_num)
  have hη_half : η ≤ 1 / 2 := by
    dsimp [η]
    exact min_le_right _ _
  have hη_r : η < r := by
    dsimp [η]
    have hη_le : min (r / 2) (1 / 2) ≤ r / 2 := min_le_left _ _
    linarith
  refine ⟨η, hη_pos, hη_half, ?_⟩
  intro x y x' y' hx hy hx' hy' hxd hyd
  have hp : (x, y) ∈ borellJUnitSquare := by
    exact ⟨hx, hy⟩
  have hp' : (x', y') ∈ borellJUnitSquare := by
    exact ⟨hx', hy'⟩
  have hxd_lt : |x' - x| < r := lt_of_le_of_lt hxd hη_r
  have hyd_lt : |y' - y| < r := lt_of_le_of_lt hyd hη_r
  have hdist : dist (x', y') (x, y) < r := by
    rw [Prod.dist_eq]
    simp only [Real.dist_eq]
    exact max_lt hxd_lt hyd_lt
  have hclose :
      dist (borellJ x' y' ρ) (borellJ x y ρ) < ε :=
    hr (x', y') hp' (x, y) hp hdist
  exact le_of_lt (by simpa [Real.dist_eq] using hclose)

/-- For `0 < ρ < 1` and `ε > 0` there is `0 < δ ≤ 1/2` with
`|J_{ρ,δ}(x, y) - J(x, y; ρ)| ≤ ε` for all `x, y ∈ [0,1]`. -/
theorem exists_delta_borellJRegularized_uniform_close
    {ρ ε : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ x y : ℝ,
        (0 ≤ x ∧ x ≤ 1) →
        (0 ≤ y ∧ y ≤ 1) →
          |borellJRegularized ρ δ x y - borellJ x y ρ| ≤ ε := by
  rcases exists_borellJ_coord_modulus_unitSquare hρ hε with
    ⟨δ, hδ_pos, hδ_half, hmod⟩
  refine ⟨δ, hδ_pos, hδ_half, ?_⟩
  intro x y hx hy
  exact borellJRegularized_close_of_coord_modulus
    (x := x) (y := y) (ρ := ρ) (δ := δ) (ε := ε)
    hx hy ⟨le_of_lt hδ_pos, hδ_half⟩
    (fun x' y' hx' hy' hxd hyd =>
      hmod x y x' y' hx hy hx' hy' hxd hyd)

end

end Gaussian
