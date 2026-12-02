import Grassmann.Pseudorandom.NormalForm.FourthCoordinate.CompleteA11Graph

/-!
# Clearing the A12 component from the normalized A11 family

After the A11 graph is split in the quotient by the A12-attainable `u_Gamma`
space, choose residual representatives and subtract the corresponding A12
vectors.  The image branch then has its canonical residual representative,
while the kernel branch has zero `u` coefficient, as required in Section 5.5.
-/

noncomputable section

namespace Grassmann.Pseudorandom.NormalForm.Generated

open Boolean

section

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
variable {removedBlock : Fin 4 → Submodule F2 (FourwiseQuotientAmbient A)}
variable {htriple : ∀ missing,
  complementaryIntersection (completeThreeWiseQuotientRows A removedBlock) missing = ⊥}
variable {complement : Submodule F2 (CompleteThreeWiseQuotientAmbient A removedBlock)}
variable {hdisjoint : Disjoint
  (completeThreeWiseQuotientRows A removedBlock 0 ⊔
    completeThreeWiseQuotientRows A removedBlock 1)
  complement}
variable (fourth : CompleteFourthNormalForm
  A removedBlock htriple complement hdisjoint)

/-- A linear choice of representatives for the residual `u/u_Gamma`
quotient. -/
noncomputable def completeA11ResidualSection :
    CompleteA11ResidualUSpace (A := A) (removedBlock := removedBlock)
        (htriple := htriple) (complement := complement) (hdisjoint := hdisjoint) →ₗ[F2]
      (CompleteForm18UIndex A removedBlock →₀ F2) := by
  let uGamma := completeA12USpace (A := A) (removedBlock := removedBlock)
    (htriple := htriple) (complement := complement) (hdisjoint := hdisjoint)
  let quotient := uGamma.mkQ
  letI : Module.Projective F2
      (CompleteA11ResidualUSpace (A := A) (removedBlock := removedBlock)
        (htriple := htriple) (complement := complement) (hdisjoint := hdisjoint)) :=
    Module.Projective.of_basis (Module.Basis.ofVectorSpace F2 _)
  exact Classical.choose
    (LinearMap.exists_rightInverse_of_surjective quotient
      (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective uGamma)))

/-- The chosen residual representative maps back to its original quotient
class. -/
theorem completeA11ResidualSection_rightInverse
    (x : CompleteA11ResidualUSpace (A := A) (removedBlock := removedBlock)
      (htriple := htriple) (complement := complement) (hdisjoint := hdisjoint)) :
    (completeA12USpace (A := A) (removedBlock := removedBlock)
        (htriple := htriple) (complement := complement) (hdisjoint := hdisjoint)).mkQ
      (completeA11ResidualSection (A := A) (removedBlock := removedBlock)
        (htriple := htriple) (complement := complement) (hdisjoint := hdisjoint) x) = x := by
  let uGamma := completeA12USpace (A := A) (removedBlock := removedBlock)
    (htriple := htriple) (complement := complement) (hdisjoint := hdisjoint)
  let quotient := uGamma.mkQ
  letI : Module.Projective F2
      (CompleteA11ResidualUSpace (A := A) (removedBlock := removedBlock)
        (htriple := htriple) (complement := complement) (hdisjoint := hdisjoint)) :=
    Module.Projective.of_basis (Module.Basis.ofVectorSpace F2 _)
  have hright := Classical.choose_spec
    (LinearMap.exists_rightInverse_of_surjective quotient
      (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective uGamma)))
  exact LinearMap.congr_fun hright x

/-- The location of an A12/`u_Gamma` row in the complete fourth-row basis. -/
def CompleteFourthNormalForm.a12BasisIndex
    (index : CompleteUImageIndex A removedBlock htriple complement hdisjoint) :
    AppendixA2.SevenBlockIndex (Fin fourth.n1) (Fin fourth.n2)
        (Fin fourth.n3) (Fin fourth.n4) (Fin fourth.n5) (Fin fourth.n6)
        (Fin fourth.n7) ⊕ fourth.core.Index :=
  Sum.inr (Sum.inr (Sum.inl index))

/-- The actual complete coefficient vector of one A12 row. -/
noncomputable def CompleteFourthNormalForm.a12Coefficient
    (index : CompleteUImageIndex A removedBlock htriple complement hdisjoint) :
    completeForm18Coefficients A removedBlock htriple complement hdisjoint :=
  fourth.basis (fourth.a12BasisIndex index)

/-- The A12 rows read out as the canonical basis of `u_Gamma`. -/
theorem CompleteFourthNormalForm.uProjection_a12Coefficient
    (index : CompleteUImageIndex A removedBlock htriple complement hdisjoint) :
    completeUProjection A removedBlock complement (fourth.a12Coefficient index) =
      (completeVUWRangeBasis A removedBlock htriple complement hdisjoint index :
        CompleteForm18UIndex A removedBlock →₀ F2) := by
  calc
    completeUProjection A removedBlock complement (fourth.a12Coefficient index) =
        completeUProjection A removedBlock complement
          (fourth.core.basis (Sum.inr (Sum.inl index))) := by
      exact congrArg (completeUProjection A removedBlock complement)
        (fourth.coreBasis (Sum.inr (Sum.inl index)))
    _ = _ := fourth.core.laws.2.2.1 index

/-- Reconstruct an A12 coefficient vector from an attained `u_Gamma`
coefficient. -/
noncomputable def CompleteFourthNormalForm.a12Lift :
    completeA12USpace (A := A) (removedBlock := removedBlock)
        (htriple := htriple) (complement := complement) (hdisjoint := hdisjoint) →ₗ[F2]
      completeForm18Coefficients A removedBlock htriple complement hdisjoint :=
  (completeVUWRangeBasis A removedBlock htriple complement hdisjoint).constr
      F2 fourth.a12Coefficient

/-- The constructed A12 lift is a section of the `u` projection. -/
theorem CompleteFourthNormalForm.uProjection_a12Lift
    (x : completeA12USpace (A := A) (removedBlock := removedBlock)
      (htriple := htriple) (complement := complement) (hdisjoint := hdisjoint)) :
    completeUProjection A removedBlock complement (fourth.a12Lift x) = x := by
  let coefficients :=
    completeForm18Coefficients A removedBlock htriple complement hdisjoint
  let rangeBasis := completeVUWRangeBasis A removedBlock htriple complement hdisjoint
  let left : completeA12USpace (A := A) (removedBlock := removedBlock)
        (htriple := htriple) (complement := complement) (hdisjoint := hdisjoint) →ₗ[F2]
      (CompleteForm18UIndex A removedBlock →₀ F2) :=
    (completeUProjection A removedBlock complement).comp
      (coefficients.subtype.comp fourth.a12Lift)
  let right : completeA12USpace (A := A) (removedBlock := removedBlock)
        (htriple := htriple) (complement := complement) (hdisjoint := hdisjoint) →ₗ[F2]
      (CompleteForm18UIndex A removedBlock →₀ F2) :=
    (completeA12USpace (A := A) (removedBlock := removedBlock)
      (htriple := htriple) (complement := complement) (hdisjoint := hdisjoint)).subtype
  change left x = right x
  apply LinearMap.congr_fun (rangeBasis.ext ?_) x
  intro index
  calc
    left (rangeBasis index) =
        completeUProjection A removedBlock complement (fourth.a12Coefficient index) := by
      apply congrArg (fun y : coefficients =>
        completeUProjection A removedBlock complement (y :
          CompleteForm18Index A removedBlock complement →₀ F2))
      exact rangeBasis.constr_basis F2 fourth.a12Coefficient index
    _ = (rangeBasis index : CompleteForm18UIndex A removedBlock →₀ F2) :=
      fourth.uProjection_a12Coefficient index
    _ = right (rangeBasis index) := rfl

/-- The A11 quotient graph is the quotient class of its actual `u`
projection. -/
theorem CompleteFourthNormalForm.a11GraphMap_eq_residualClass
    (x : fourth.a11Span) :
    fourth.a11GraphMap x =
      (completeA12USpace (A := A) (removedBlock := removedBlock)
        (htriple := htriple) (complement := complement) (hdisjoint := hdisjoint)).mkQ
        (completeUProjection A removedBlock complement
          ((x : fourth.a11Span) :
            CompleteForm18Index A removedBlock complement →₀ F2)) := rfl

/-- The linear A12-attainable part of an A11 vector after choosing its
residual representative. -/
noncomputable def CompleteFourthNormalForm.a11A12Component :
    fourth.a11Span →ₗ[F2]
      completeA12USpace (A := A) (removedBlock := removedBlock)
        (htriple := htriple) (complement := complement) (hdisjoint := hdisjoint) where
  toFun x := ⟨
    completeUProjection A removedBlock complement
        ((x : fourth.a11Span) : CompleteForm18Index A removedBlock complement →₀ F2) -
      completeA11ResidualSection (A := A) (removedBlock := removedBlock)
        (htriple := htriple) (complement := complement) (hdisjoint := hdisjoint)
        (fourth.a11GraphMap x), by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
      rw [completeA11ResidualSection_rightInverse]
      rw [fourth.a11GraphMap_eq_residualClass]
      exact sub_self _⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [map_add, Submodule.coe_add]
    abel
  map_smul' c x := by
    apply Subtype.ext
    simp only [map_smul, Submodule.coe_smul]
    exact (smul_sub c _ _).symm

/-- The A12 component is the difference between the original `u` readout and
the chosen representative of its residual class. -/
theorem CompleteFourthNormalForm.coe_a11A12Component
    (x : fourth.a11Span) :
    (fourth.a11A12Component x : CompleteForm18UIndex A removedBlock →₀ F2) =
      completeUProjection A removedBlock complement
          ((x : fourth.a11Span) : CompleteForm18Index A removedBlock complement →₀ F2) -
        completeA11ResidualSection (A := A) (removedBlock := removedBlock)
          (htriple := htriple) (complement := complement) (hdisjoint := hdisjoint)
          (fourth.a11GraphMap x) := rfl

/-- The normalized A11 row after clearing its A12-attainable `u` component. -/
noncomputable def CompleteFourthNormalForm.a11ClearedCoefficient
    (index : fourth.A11NormalizedIndex) :
    completeForm18Coefficients A removedBlock htriple complement hdisjoint :=
  (fourth.a11NormalizedBasis index : fourth.a11Span) -
    fourth.a12Lift (fourth.a11A12Component (fourth.a11NormalizedBasis index))

/-- Clearing leaves exactly the chosen representative of the residual A11
class. -/
theorem CompleteFourthNormalForm.uProjection_a11ClearedCoefficient
    (index : fourth.A11NormalizedIndex) :
    completeUProjection A removedBlock complement (fourth.a11ClearedCoefficient index) =
      completeA11ResidualSection (A := A) (removedBlock := removedBlock)
        (htriple := htriple) (complement := complement) (hdisjoint := hdisjoint)
        (fourth.a11GraphMap (fourth.a11NormalizedBasis index)) := by
  let coefficients :=
    completeForm18Coefficients A removedBlock htriple complement hdisjoint
  let uProjection : coefficients →ₗ[F2]
      (CompleteForm18UIndex A removedBlock →₀ F2) :=
    (completeUProjection A removedBlock complement).comp coefficients.subtype
  let x : ↥coefficients := (fourth.a11NormalizedBasis index : fourth.a11Span)
  let y := fourth.a11A12Component (fourth.a11NormalizedBasis index)
  calc
    _ = uProjection x - uProjection (fourth.a12Lift y) :=
      map_sub uProjection x (fourth.a12Lift y)
    _ = _ := by
      change completeUProjection A removedBlock complement x -
          completeUProjection A removedBlock complement (fourth.a12Lift y) = _
      rw [fourth.uProjection_a12Lift]
      dsimp only [x, y]
      rw [fourth.coe_a11A12Component]
      abel

/-- The cleared residual-image branch has the canonical representative used
when these rows are moved into the enlarged A12 block. -/
theorem CompleteFourthNormalForm.uProjection_a11ClearedCoefficient_image
    (index : Fin (Module.finrank F2 (LinearMap.range fourth.a11GraphMap))) :
    completeUProjection A removedBlock complement
        (fourth.a11ClearedCoefficient (Sum.inl index)) =
      completeA11ResidualSection (A := A) (removedBlock := removedBlock)
        (htriple := htriple) (complement := complement) (hdisjoint := hdisjoint)
        (fourth.a11ImageBasis index) := by
  calc
    completeUProjection A removedBlock complement
          (fourth.a11ClearedCoefficient (Sum.inl index)) =
        completeA11ResidualSection (A := A) (removedBlock := removedBlock)
          (htriple := htriple) (complement := complement) (hdisjoint := hdisjoint)
          (fourth.a11GraphMap (fourth.a11NormalizedBasis (Sum.inl index))) :=
      fourth.uProjection_a11ClearedCoefficient (Sum.inl index)
    _ = _ := congrArg
      (completeA11ResidualSection (A := A) (removedBlock := removedBlock)
        (htriple := htriple) (complement := complement) (hdisjoint := hdisjoint))
      (fourth.a11NormalizedBasis_image_readout index)

/-- The cleared kernel branch retained as the final A11 block has zero `u`
coefficient. -/
theorem CompleteFourthNormalForm.uProjection_a11ClearedCoefficient_kernel
    (index : Fin (Module.finrank F2 (LinearMap.ker fourth.a11GraphMap))) :
    completeUProjection A removedBlock complement
        (fourth.a11ClearedCoefficient (Sum.inr index)) = 0 := by
  calc
    completeUProjection A removedBlock complement
          (fourth.a11ClearedCoefficient (Sum.inr index)) =
        completeA11ResidualSection (A := A) (removedBlock := removedBlock)
          (htriple := htriple) (complement := complement) (hdisjoint := hdisjoint)
          (fourth.a11GraphMap (fourth.a11NormalizedBasis (Sum.inr index))) :=
      fourth.uProjection_a11ClearedCoefficient (Sum.inr index)
    _ = completeA11ResidualSection (A := A) (removedBlock := removedBlock)
        (htriple := htriple) (complement := complement) (hdisjoint := hdisjoint) 0 :=
      congrArg
        (completeA11ResidualSection (A := A) (removedBlock := removedBlock)
          (htriple := htriple) (complement := complement) (hdisjoint := hdisjoint))
        (fourth.a11NormalizedBasis_kernel_readout index)
    _ = 0 := map_zero _

end

end Grassmann.Pseudorandom.NormalForm.Generated
