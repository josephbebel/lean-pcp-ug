import Mathlib.LinearAlgebra.Dual.Lemmas
import Grassmann.HGraph.PseudorandomRestriction
import Grassmann.BilinearForms.ConditionalRowAverage
import Probability.Average.Fubini

/-!
# Joint row-readout uniformity

Two distinct nonzero vectors `u, u'` over `F₂` are linearly independent, so there are dual vectors
`r, s` with `⟨u,r⟩ = ⟨u',s⟩ = 1` and `⟨u,s⟩ = ⟨u',r⟩ = 0`.  This file proves this and uses it to
show that the joint row readout `T ↦ (uᵀT, u'ᵀT)` is surjective, so that the two readouts of a
uniformly random matrix are independent and uniform (`avg_mul_comp_distinct_rowReadouts`).
-/

noncomputable section

namespace Grassmann.BilinearForms
section

open scoped BigOperators


/-- Dot product with a fixed binary vector, as a linear functional. -/
@[reducible] def dotFunctional {p : ℕ} (u : Fin p → F2) :
    (Fin p → F2) →ₗ[F2] F2 where
  toFun := dotProduct u
  map_add' x y := by
    simp [dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp [dotProduct, Finset.mul_sum, mul_left_comm]

@[simp] theorem dotFunctional_apply {p : ℕ} (u x : Fin p → F2) :
    dotFunctional u x = dotProduct u x := by
  rfl

/-- The map from a vector to its dot-product functional is injective. -/
theorem dotFunctional_injective {p : ℕ} :
    Function.Injective (dotFunctional : (Fin p → F2) → ((Fin p → F2) →ₗ[F2] F2)) := by
  classical
  intro u v huv
  funext i
  have hi := congrArg (fun L : (Fin p → F2) →ₗ[F2] F2 => L (Pi.single i 1)) huv
  change dotProduct u (Pi.single i 1) = dotProduct v (Pi.single i 1) at hi
  simp [dotProduct, Pi.single_apply] at hi
  exact hi

/-- The standard dot product identifies the binary coordinate space with its linear dual. -/
@[reducible] def dotFunctionalLinearMap {p : ℕ} :
    (Fin p → F2) →ₗ[F2] Module.Dual F2 (Fin p → F2) where
  toFun := dotFunctional
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change dotProduct (x + y) z = dotProduct x z + dotProduct y z
    simp [dotProduct, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    change dotProduct (c • x) z = c • dotProduct x z
    simp [dotProduct, Finset.mul_sum, mul_assoc]

/-- Every binary linear functional is dot product with a unique coordinate vector. -/
theorem dotFunctional_surjective {p : ℕ} :
    Function.Surjective
      (dotFunctional : (Fin p → F2) → Module.Dual F2 (Fin p → F2)) := by
  have hinjective : Function.Injective (dotFunctionalLinearMap (p := p)) := by
    intro x y hxy
    exact dotFunctional_injective hxy
  have hdim : Module.finrank F2 (Fin p → F2) =
      Module.finrank F2 (Module.Dual F2 (Fin p → F2)) := Subspace.dual_finrank_eq.symm
  have hsurjective : Function.Surjective (dotFunctionalLinearMap (p := p)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinjective
  intro φ
  obtain ⟨u, hu⟩ := hsurjective φ
  exact ⟨u, hu⟩

theorem dotFunctional_ne_zero {p : ℕ} {u : Fin p → F2} (hu : u ≠ 0) :
    dotFunctional u ≠ 0 := by
  intro hzero
  apply hu
  apply dotFunctional_injective
  rw [hzero]
  ext x
  change (0 : F2) = dotProduct 0 (Pi.single x 1)
  simp [dotProduct]

/-- Two distinct nonzero binary vectors `u, u'` have dual vectors `r, s`: `⟨u,r⟩ = 1`,
`⟨u',r⟩ = 0`, `⟨u,s⟩ = 0` and `⟨u',s⟩ = 1`. -/
theorem exists_dualVectors_of_ne {p : ℕ} {u u' : Fin p → F2}
    (hu : u ≠ 0) (hu' : u' ≠ 0) (hne : u ≠ u') :
    ∃ r s : Fin p → F2,
      dotProduct u r = 1 ∧ dotProduct u' r = 0 ∧
      dotProduct u s = 0 ∧ dotProduct u' s = 1 := by
  have hφ : dotFunctional u ≠ 0 := dotFunctional_ne_zero hu
  have hψ : dotFunctional u' ≠ 0 := dotFunctional_ne_zero hu'
  have hmaps : dotFunctional u ≠ dotFunctional u' := by
    intro h
    exact hne (dotFunctional_injective h)
  have hker₁ : ¬LinearMap.ker (dotFunctional u') ≤ LinearMap.ker (dotFunctional u) := by
    intro hker
    rcases linearMap_to_f2_eq_zero_or_eq_of_ker_le hψ hker with hzero | heq
    · exact hφ hzero
    · exact hmaps heq
  have hker₂ : ¬LinearMap.ker (dotFunctional u) ≤ LinearMap.ker (dotFunctional u') := by
    intro hker
    rcases linearMap_to_f2_eq_zero_or_eq_of_ker_le hφ hker with hzero | heq
    · exact hψ hzero
    · exact hmaps heq.symm
  rcases Set.not_subset.mp hker₁ with ⟨r, hr', hr⟩
  rcases Set.not_subset.mp hker₂ with ⟨s, hs, hs'⟩
  have hrOne : dotProduct u r = 1 := by
    rcases f2_eq_zero_or_one (dotProduct u r) with hzero | hone
    · exact False.elim (hr hzero)
    · exact hone
  have hsOne : dotProduct u' s = 1 := by
    rcases f2_eq_zero_or_one (dotProduct u' s) with hzero | hone
    · exact False.elim (hs' hzero)
    · exact hone
  exact ⟨r, s, hrOne, hr', hs, hsOne⟩

/-- Reading an outer product along its left direction scales its right factor. -/
theorem rowReadout_outerProduct {p q : ℕ} (u r : Fin p → F2) (z : Fin q → F2) :
    rowReadout u (outerProduct r z) = fun j => dotProduct u r * z j := by
  funext j
  simp only [rowReadout_apply, outerProduct, dotProduct]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- For distinct nonzero `u, u'`, the joint row readout `T ↦ (uᵀT, u'ᵀT)` is surjective. -/
theorem jointRowReadout_surjective {p q : ℕ} {u u' : Fin p → F2}
    (hu : u ≠ 0) (hu' : u' ≠ 0) (hne : u ≠ u') :
    Function.Surjective
      (fun T : MatrixSpace p q => (rowReadout u T, rowReadout u' T)) := by
  rcases exists_dualVectors_of_ne hu hu' hne with ⟨r, s, hur, hu'r, hus, hu's⟩
  rintro ⟨z, z'⟩
  refine ⟨outerProduct r z + outerProduct s z', ?_⟩
  apply Prod.ext
  · change rowReadout u (outerProduct r z + outerProduct s z') = z
    rw [← rowReadoutLinear_apply, map_add, rowReadoutLinear_apply, rowReadoutLinear_apply]
    rw [rowReadout_outerProduct, rowReadout_outerProduct]
    funext j
    simp [hur, hus]
  · change rowReadout u' (outerProduct r z + outerProduct s z') = z'
    rw [← rowReadoutLinear_apply, map_add, rowReadoutLinear_apply, rowReadoutLinear_apply]
    rw [rowReadout_outerProduct, rowReadout_outerProduct]
    funext j
    simp [hu'r, hu's]

/-- Functions of two distinct nonzero row readouts are independent under the uniform matrix
average. -/
theorem avg_mul_comp_distinct_rowReadouts {p q : ℕ}
    (u u' : NonzeroVector p) (hne : u.1 ≠ u'.1)
    (F G : (Fin q → F2) → ℝ) :
    Probability.avg (fun T : MatrixSpace p q => F (rowReadout u.1 T) * G (rowReadout u'.1 T)) =
      Probability.avg F * Probability.avg G := by
  let L : MatrixSpace p q →ₗ[F2] ((Fin q → F2) × (Fin q → F2)) :=
    { toFun := fun T => (rowReadout u.1 T, rowReadout u'.1 T)
      map_add' := by
        intro T S
        change (rowReadout u.1 (T + S), rowReadout u'.1 (T + S)) =
          (rowReadout u.1 T + rowReadout u.1 S,
            rowReadout u'.1 T + rowReadout u'.1 S)
        apply Prod.ext
        · exact (rowReadoutLinear u.1).map_add T S
        · exact (rowReadoutLinear u'.1).map_add T S
      map_smul' := by
        intro c T
        change (rowReadout u.1 (c • T), rowReadout u'.1 (c • T)) =
          (c • rowReadout u.1 T, c • rowReadout u'.1 T)
        apply Prod.ext
        · exact (rowReadoutLinear u.1).map_smul c T
        · exact (rowReadoutLinear u'.1).map_smul c T }
  have hL : Function.Surjective L := by
    exact jointRowReadout_surjective u.2 u'.2 hne
  calc
    Probability.avg (fun T : MatrixSpace p q =>
        F (rowReadout u.1 T) * G (rowReadout u'.1 T)) =
        Probability.avg (fun pair : (Fin q → F2) × (Fin q → F2) => F pair.1 * G pair.2) := by
      change Probability.avg (fun T : MatrixSpace p q => F (L T).1 * G (L T).2) = _
      exact Grassmann.avg_comp_surjective_linearMap L hL
        (fun pair => F pair.1 * G pair.2)
    _ = Probability.avg (fun z : Fin q → F2 =>
        Probability.avg (fun z' : Fin q → F2 => F z * G z')) := by
      exact Probability.avg_prod_eq_avg_avg (fun z z' => F z * G z')
    _ = Probability.avg (fun z : Fin q → F2 => F z * Probability.avg G) := by
      congr 1
      funext z
      rw [Probability.avg_mul_left]
    _ = Probability.avg F * Probability.avg G := by
      rw [show (fun z : Fin q → F2 => F z * Probability.avg G) =
          fun z => Probability.avg G * F z by
        funext z
        ring]
      rw [Probability.avg_mul_left]
      ring

end
end Grassmann.BilinearForms
