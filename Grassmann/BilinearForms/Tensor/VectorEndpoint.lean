import Grassmann.BilinearForms.Tensor.CommonFrame

/-!
# Vector-valued tensor maps with degree-one output characters

This file proves `tensorVectorCommonFrame_of_outputCharacters_degreeOne`: if every nonzero output
character `T ↦ (-1)^(θ · F T)` of a map `F : F₂^p ⊗ F₂^r ⊗ F₂^q → F₂^ell` has pure-tensor Fourier
degree one, then `F` itself is measurable in one common Segre frame. It also defines the sign
character `tensorF2Sign` of a bit and the output characters of `F`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The multiplicative sign character of one binary scalar. -/
def tensorF2Sign (s : F2) : Sign :=
  if s = 0 then 1 else -1

@[simp] theorem tensorF2Sign_zero : tensorF2Sign 0 = 1 := by
  simp [tensorF2Sign]

@[simp] theorem tensorF2Sign_one : tensorF2Sign 1 = -1 := by
  norm_num [tensorF2Sign]

/-- Binary addition becomes multiplication of signs. -/
theorem tensorF2Sign_add (s t : F2) :
    tensorF2Sign (s + t) = tensorF2Sign s * tensorF2Sign t := by
  rcases f2_eq_zero_or_one s with rfl | rfl
  · simp
  · rcases f2_eq_zero_or_one t with rfl | rfl
    · simp
    · rw [f2_add_self]
      simp [Sign.mul_self]

/-- The binary scalar sign character is injective. -/
theorem tensorF2Sign_injective : Function.Injective tensorF2Sign := by
  intro s t h
  rcases f2_eq_zero_or_one s with rfl | rfl <;>
    rcases f2_eq_zero_or_one t with rfl | rfl
  · rfl
  · exfalso
    have hcoe := congrArg Subtype.val h
    norm_num [tensorF2Sign] at hcoe
  · exfalso
    have hcoe := congrArg Subtype.val h
    norm_num [tensorF2Sign] at hcoe
  · rfl

/-- The sign-valued output character `T ↦ (-1)^(θ · F T)` of a binary vector-valued tensor map
`F`, for the frequency `θ`. -/
def tensorOutputCharacter {p r q ell : ℕ}
    (F : TensorSpace p r q → (Fin ell → F2)) (theta : Fin ell → F2) :
    TensorSpace p r q → Sign :=
  fun T => tensorF2Sign (dotProduct theta (F T))

/-- Output characters multiply according to addition of their frequencies. -/
theorem tensorOutputCharacter_add {p r q ell : ℕ}
    (F : TensorSpace p r q → (Fin ell → F2))
    (theta eta : Fin ell → F2) (T : TensorSpace p r q) :
    tensorOutputCharacter F (theta + eta) T =
      tensorOutputCharacter F theta T * tensorOutputCharacter F eta T := by
  have hdot : dotProduct (theta + eta) (F T) =
      dotProduct theta (F T) + dotProduct eta (F T) := by
    simp [dotProduct, add_mul, Finset.sum_add_distrib]
  change tensorF2Sign (dotProduct (theta + eta) (F T)) =
    tensorF2Sign (dotProduct theta (F T)) * tensorF2Sign (dotProduct eta (F T))
  rw [hdot, tensorF2Sign_add]

/-- The output characters form a pointwise-multiplicative subgroup. -/
def tensorOutputCharacterSubgroup {p r q ell : ℕ}
    (F : TensorSpace p r q → (Fin ell → F2)) :
    Subgroup (TensorSpace p r q → Sign) where
  carrier := Set.range (tensorOutputCharacter F)
  one_mem' := by
    refine ⟨0, ?_⟩
    funext T
    simp [tensorOutputCharacter, dotProduct]
  mul_mem' := by
    rintro g h ⟨theta, rfl⟩ ⟨eta, rfl⟩
    refine ⟨theta + eta, ?_⟩
    funext T
    exact tensorOutputCharacter_add F theta eta T
  inv_mem' := by
    rintro g ⟨theta, rfl⟩
    refine ⟨theta, ?_⟩
    rfl

/-- The zero output character has pure-tensor degree one. -/
theorem tensorOutputCharacter_zero_degreeOne
    {p r q ell : ℕ} (F : TensorSpace p r q → (Fin ell → F2)) :
    IsBooleanTensorDegreeOne (tensorOutputCharacter F 0) := by
  intro A hnot
  have hA : A ≠ 0 := by
    intro hzero
    apply hnot
    exact Or.inl hzero
  have hflat : tensorFlattenUV p r q A ≠ 0 := by
    intro hzero
    apply hA
    apply (tensorFlattenUV p r q).injective
    rw [hzero]
    rfl
  change matrixFourierCoeff
    (fun M : MatrixSpace (p * r) q =>
      ((tensorOutputCharacter F 0) ((tensorFlattenUV p r q).symm M) : ℝ))
      (tensorFlattenUV p r q A) = 0
  rw [show (fun M : MatrixSpace (p * r) q =>
      ((tensorOutputCharacter F 0) ((tensorFlattenUV p r q).symm M) : ℝ)) =
      fun M => 1 * matrixCharacter 0 M by
    funext M
    simp [tensorOutputCharacter, dotProduct]]
  rw [matrixFourierCoeff_const_mul, matrixFourierCoeff_character]
  have hflat' : (0 : MatrixSpace (p * r) q) ≠ tensorFlattenUV p r q A :=
    Ne.symm hflat
  simp [hflat']

/-- **Output-character separation.**

If every nonzero output character of a binary vector-valued tensor map `F` has pure-tensor
Fourier degree one, then `F` is measurable in one common Segre frame. -/
theorem tensorVectorCommonFrame_of_outputCharacters_degreeOne
    (p : ℕ) (hp : 1 ≤ p) (r : ℕ) (hr : 1 ≤ r)
    (q : ℕ) (hq : 1 ≤ q) (ell : ℕ)
    (F : TensorSpace p r q → (Fin ell → F2))
    (hdegree : ∀ theta : Fin ell → F2, theta ≠ 0 →
      IsBooleanTensorDegreeOne (tensorOutputCharacter F theta)) :
    ∃ frame : TensorCrossFrame p r q, frame.Measurable F := by
  let H := tensorOutputCharacterSubgroup F
  have hsubgroupDegree : ∀ h : H, IsBooleanTensorDegreeOne h.1 := by
    intro h
    obtain ⟨theta, htheta⟩ := h.2
    rw [← htheta]
    by_cases hzero : theta = 0
    · subst theta
      exact tensorOutputCharacter_zero_degreeOne F
    · exact hdegree theta hzero
  have hcommon : ∃ frame : TensorCrossFrame p r q,
      ∀ h : H, frame.Measurable (tensorSelectedSet h.1) :=
    tensorCommonFrame p hp r hr q hq H hsubgroupDegree
  rcases hcommon with ⟨frame, hframe⟩
  refine ⟨frame, ?_⟩
  apply (frame.measurable_iff_constant_on_atoms F).2
  intro atom hatom S hS T hT
  funext i
  let theta : Fin ell → F2 := Pi.single i 1
  let outputSign : H := ⟨tensorOutputCharacter F theta, ⟨theta, rfl⟩⟩
  have hsignMeasurable := hframe outputSign
  have hsignConstant :=
    (frame.measurable_iff_constant_on_atoms
      (tensorSelectedSet outputSign.1)).1 hsignMeasurable
  have hselectedEq := hsignConstant atom hatom S hS T hT
  have hsignEq : tensorOutputCharacter F theta S =
      tensorOutputCharacter F theta T :=
    boolSignEquiv.symm.injective hselectedEq
  have hdotEq : dotProduct theta (F S) = dotProduct theta (F T) :=
    tensorF2Sign_injective hsignEq
  simpa [theta, dotProduct, Pi.single_apply] using hdotEq

end
end Grassmann.BilinearForms
