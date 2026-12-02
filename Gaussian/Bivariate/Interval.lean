import Gaussian.Bivariate.Defs

/-!
# Upper and lower orthants of the bivariate Gaussian

`P(X ≥ t, Y ≥ t) = P(X ≤ -t, Y ≤ -t)` under the bivariate Gaussian, by symmetry under
`(x, y) ↦ (-x, -y)`.
-/

namespace Gaussian
/-- For every `ρ` and `t`, `P(X ≥ t, Y ≥ t) = P(X ≤ -t, Y ≤ -t)` under `bivariateGaussian ρ`.
The law is invariant under `(x, y) ↦ (-x, -y)`: the product of standard Gaussians is, and the
coupling `(z₁, z₂) ↦ (z₁, ρz₁ + √(1-ρ²)z₂)` commutes with negation. -/
lemma bivariateGaussian_Ici_eq_Iic (ρ : ℝ) (t : ℝ) :
    (bivariateGaussian ρ).real (Set.Ici t ×ˢ Set.Ici t) =
    (bivariateGaussian ρ).real (Set.Iic (-t) ×ˢ Set.Iic (-t)) := by
  unfold bivariateGaussian
  let μ := ProbabilityTheory.gaussianReal 0 1
  let neg_pair : ℝ × ℝ → ℝ × ℝ := fun p => (-p.1, -p.2)
  have h_neg_meas : Measurable neg_pair := Measurable.prodMk measurable_fst.neg measurable_snd.neg
  -- The coupling commutes with negation
  have h_comm : ∀ z : ℝ × ℝ, neg_pair (gaussianCoupling ρ z) = gaussianCoupling ρ (neg_pair z) := by
    intro ⟨z₁, z₂⟩
    rw [gaussianCoupling_apply, gaussianCoupling_apply]
    unfold neg_pair
    simp only [Prod.mk.injEq, neg_add]
    constructor
    · trivial
    · ring
  -- The product Gaussian is symmetric under negation
  have h_prod_neg : (μ.prod μ).map neg_pair = μ.prod μ := by
    have h1 : neg_pair = Prod.map Neg.neg Neg.neg := by
      ext ⟨x, y⟩ <;> simp [neg_pair, Prod.map]
    rw [h1]
    -- μ.map Neg.neg = μ for μ = gaussianReal 0 1
    have h_neg : μ.map Neg.neg = μ := by
      have h := @ProbabilityTheory.gaussianReal_map_neg (0 : ℝ) 1
      simp only [neg_zero] at h
      have h_neg_eq : (fun x : ℝ => -x) = Neg.neg := rfl
      rw [← h_neg_eq]
      exact h
    have h_eq := MeasureTheory.Measure.map_prod_map μ μ measurable_neg measurable_neg
    simp only [h_neg] at h_eq
    exact h_eq.symm
  -- Hence the bivariate Gaussian is invariant under negation
  have h_biv_symm : ((μ.prod μ).map (gaussianCoupling ρ)).map neg_pair =
      (μ.prod μ).map (gaussianCoupling ρ) := by
    calc ((μ.prod μ).map (gaussianCoupling ρ)).map neg_pair
        = (μ.prod μ).map (neg_pair ∘ gaussianCoupling ρ) := by
            rw [MeasureTheory.Measure.map_map h_neg_meas (gaussianCoupling ρ).measurable]
      _ = (μ.prod μ).map (gaussianCoupling ρ ∘ neg_pair) := by
            congr 1; funext z; exact h_comm z
      _ = ((μ.prod μ).map neg_pair).map (gaussianCoupling ρ) := by
            rw [MeasureTheory.Measure.map_map (gaussianCoupling ρ).measurable h_neg_meas]
      _ = (μ.prod μ).map (gaussianCoupling ρ) := by rw [h_prod_neg]
  -- Convert Ici t ×ˢ Ici t to Iic (-t) ×ˢ Iic (-t) via the negation map
  have h_set_eq : Set.Iic (-t) ×ˢ Set.Iic (-t) = neg_pair ⁻¹' (Set.Ici t ×ˢ Set.Ici t) := by
    ext ⟨x, y⟩
    simp only [Set.mem_prod, Set.mem_Iic, Set.mem_preimage, neg_pair, Set.mem_Ici]
    constructor
    · intro ⟨hx, hy⟩
      constructor
      · linarith
      · linarith
    · intro ⟨hx, hy⟩
      constructor
      · linarith
      · linarith
  rw [h_set_eq, ← MeasureTheory.map_measureReal_apply h_neg_meas
      (measurableSet_Ici.prod measurableSet_Ici), h_biv_symm]
end Gaussian
