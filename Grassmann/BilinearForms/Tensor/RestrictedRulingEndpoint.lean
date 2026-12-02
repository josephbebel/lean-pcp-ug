import Grassmann.BilinearForms.Tensor.RestrictedRuling
import Grassmann.BilinearForms.Tensor.ScalarClassification

/-!
# Quantitative scalar tensor FKN theorem

This file proves the scalar tensor Friedgut–Kalai–Naor (FKN) theorem `robustScalarTensorFKN`: a
sign function on `F₂^{p×r×q}` with small non-pure Fourier tail is close to a sign function
measurable in a Segre frame. It combines the restricted-ruling theorem
`robustTensorRestrictedRuling`, which gives a nearby flattened generalized cross with zero
Segre-restricted tail, with the exact Segre-frame classification of
`Grassmann.BilinearForms.Tensor.ScalarClassification`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Hamming distance is preserved by pulling both functions back through an equivalence of finite
types. -/
theorem hammingDistance_comp_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (f g : Y → Sign) :
    hammingDistance (fun x => f (e x)) (fun x => g (e x)) =
      hammingDistance f g := by
  unfold hammingDistance
  exact Probability.avg_equiv e (fun y => if f y = g y then 0 else 1)

/-- A sign function on tensors with zero non-pure Fourier tail has pure-tensor degree one. -/
theorem isBooleanTensorDegreeOne_of_tensorNonPureTail_eq_zero
    {p r q : ℕ} (g : TensorSpace p r q → Sign)
    (htail : tensorNonPureTail (fun T => (g T : ℝ)) = 0) :
    IsBooleanTensorDegreeOne g := by
  classical
  intro A hA
  unfold tensorNonPureTail at htail
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun B _ => by
    by_cases hB : IsPureTensorFrequency B
    · rw [ite_eq_left hB]
    · rw [ite_eq_right hB]
      exact sq_nonneg _)).mp htail
  have hsquare : (tensorFourierCoeff (fun T => (g T : ℝ)) A) ^ 2 = 0 := by
    have hterm := hall A (Finset.mem_univ A)
    rw [ite_eq_right hA] at hterm
    exact hterm
  exact sq_eq_zero_iff.mp hsquare

/-- A generalized cross on `F₂^{(p·r)×q}` with zero Segre-restricted tail pulls back through the
`UV | W` flattening to a sign function of pure-tensor degree one. -/
theorem isBooleanTensorDegreeOne_comp_cross_of_segreRestrictedTail_eq_zero
    {p r q : ℕ} (H : Cross (p * r) q)
    (htail : segreRestrictedTail (fun M => (H M : ℝ)) = 0) :
    IsBooleanTensorDegreeOne
      (fun T : TensorSpace p r q => H (tensorFlattenUV p r q T)) := by
  apply isBooleanTensorDegreeOne_of_tensorNonPureTail_eq_zero
  rw [← segreRestrictedTail_flattenUV_eq_tensorNonPureTail]
  simpa using htail

/-- **Scalar tensor FKN theorem.**

For `p, r ≥ 1` there is `η > 0` such that for every `q ≥ 1`, every sign function `g` on
`F₂^{p×r×q}` and every `0 ≤ ε < η` with non-pure Fourier tail at most `ε`, there is a sign function
`h` whose selected set is measurable in some Segre frame and with Hamming distance from `g` at most
`2ε + 9 · fixedWidthGeneralizedCrossModulus (p·r) ε`. -/
theorem robustScalarTensorFKN
    (p r : ℕ) (hp : 1 ≤ p) (hr : 1 ≤ r) :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ (q : ℕ), 1 ≤ q → ∀ (g : TensorSpace p r q → Sign) (epsilon : ℝ),
        0 ≤ epsilon → epsilon < eta →
        tensorNonPureTail (fun T => (g T : ℝ)) ≤ epsilon →
          ∃ h : TensorSpace p r q → Sign,
            hammingDistance g h ≤
                2 * epsilon +
                  9 * fixedWidthGeneralizedCrossModulus (p * r) epsilon ∧
              ∃ frame : TensorCrossFrame p r q,
                frame.Measurable (tensorSelectedSet h) := by
  obtain ⟨eta, heta, hrestricted⟩ := robustTensorRestrictedRuling p r hp hr
  refine ⟨eta, heta, ?_⟩
  intro q hq g epsilon hepsilon hsmall htail
  obtain ⟨H, hdistance, hHtail⟩ :=
    hrestricted g epsilon hepsilon hsmall htail
  let h : TensorSpace p r q → Sign :=
    fun T => H (tensorFlattenUV p r q T)
  have hdegree : IsBooleanTensorDegreeOne h :=
    isBooleanTensorDegreeOne_comp_cross_of_segreRestrictedTail_eq_zero H hHtail
  obtain ⟨frame, hframe⟩ :=
    tensorSelectedSet_measurable p hp r hr q hq hdegree
  refine ⟨h, ?_, frame, hframe⟩
  calc
    hammingDistance g h =
        hammingDistance
          (fun M => g ((tensorFlattenUV p r q).symm M))
          (fun M => H M) := by
      simpa [h] using hammingDistance_comp_equiv
        (tensorFlattenUV p r q)
        (fun M => g ((tensorFlattenUV p r q).symm M))
        (fun M => H M)
    _ ≤ 2 * epsilon +
        9 * fixedWidthGeneralizedCrossModulus (p * r) epsilon := hdistance

end
end Grassmann.BilinearForms
