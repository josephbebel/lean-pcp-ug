import UniqueGames.InfluenceList.BorellHessian.RegularizedMatrix

/-!
# Uniform strong concavity of the regularized Borell function along one coordinate

For `0 < ρ < 1` and `0 < δ < 1/2`, the second partial derivatives `∂²J/∂x²` and `∂²J/∂y²` of
the regularized Borell function `J_{ρ,δ}` (`borellJRegularized`) are strictly negative on
`[0,1]²`. This file upgrades strict negativity along a coordinate section to a uniform bound
`≤ -c` with `c > 0`, by compactness of `[0,1]`, assuming the section is continuous.
-/

namespace UniqueGames
section
open Gaussian

noncomputable section

/--
A continuous function that is strictly negative on a compact interval is
uniformly bounded above by `-c` for some `c > 0`.
-/
theorem exists_uniform_negative_upper_on_Icc
    {φ : ℝ → ℝ} {l r : ℝ}
    (hcont : ContinuousOn φ (Set.Icc l r))
    (hneg : ∀ z : ℝ, z ∈ Set.Icc l r → φ z < 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℝ, z ∈ Set.Icc l r → φ z ≤ -c := by
  have hnegCont : ContinuousOn (fun z : ℝ => -φ z) (Set.Icc l r) :=
    hcont.neg
  have hpos : ∀ z : ℝ, z ∈ Set.Icc l r → 0 < -φ z := by
    intro z hz
    exact neg_pos.mpr (hneg z hz)
  rcases isCompact_Icc.exists_forall_le' hnegCont hpos with
    ⟨c, hc_pos, hc_le⟩
  refine ⟨c, hc_pos, ?_⟩
  intro z hz
  have := hc_le z hz
  linarith

/--
For `0 < ρ < 1`, `0 < δ < 1/2` and `y ∈ [0,1]`, if `z ↦ ∂²J_{ρ,δ}/∂x² (z, y)` is continuous on
`[0,1]`, then it is bounded above by `-c` on `[0,1]` for some `c > 0`.
-/
theorem exists_borellJRegularized_xStrongConcavityConstant_of_continuousOn
    {ρ δ y : ℝ}
    (hρ_abs : |ρ| < 1)
    (hρ_pos : 0 < ρ)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hy : 0 ≤ y ∧ y ≤ 1)
    (hcont :
      ContinuousOn
        (fun z : ℝ =>
          oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) z y)
        (Set.Icc 0 1)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ z : ℝ, z ∈ Set.Icc 0 1 →
        oneCoordJxx (fun u v : ℝ => borellJRegularized ρ δ u v) z y ≤ -c := by
  exact exists_uniform_negative_upper_on_Icc hcont
    (fun z hz =>
      borellJRegularized_oneCoordJxx_neg
        hρ_abs hρ_pos hδ_pos hδ_lt
        ⟨hz.1, hz.2⟩ hy)

/--
For `0 < ρ < 1`, `0 < δ < 1/2` and `x ∈ [0,1]`, if `z ↦ ∂²J_{ρ,δ}/∂y² (x, z)` is continuous on
`[0,1]`, then it is bounded above by `-c` on `[0,1]` for some `c > 0`.
-/
theorem exists_borellJRegularized_yStrongConcavityConstant_of_continuousOn
    {ρ δ x : ℝ}
    (hρ_abs : |ρ| < 1)
    (hρ_pos : 0 < ρ)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1 / 2)
    (hx : 0 ≤ x ∧ x ≤ 1)
    (hcont :
      ContinuousOn
        (fun z : ℝ =>
          oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x z)
        (Set.Icc 0 1)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ z : ℝ, z ∈ Set.Icc 0 1 →
        oneCoordJyy (fun u v : ℝ => borellJRegularized ρ δ u v) x z ≤ -c := by
  exact exists_uniform_negative_upper_on_Icc hcont
    (fun z hz =>
      borellJRegularized_oneCoordJyy_neg
        hρ_abs hρ_pos hδ_pos hδ_lt
        hx ⟨hz.1, hz.2⟩)

end

end
end UniqueGames
