import Grassmann.Pseudorandom.FinePartition.Step1Z.PivotSubmodule
import Grassmann.Pseudorandom.NormalForm.Pullback.Basis
import Grassmann.Pseudorandom.Basis26.FirstRow.Space
import Grassmann.Pseudorandom.Basis26.SecondRow.Space

/-!
# Step 1 of §5.5: re-coordinating the form-(18) basis by the `z`-pivot shear

In Step 1 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), the `z`-pivot variables are substituted `z_k ↦ z_k + σ_k(q)`.
On coefficient vectors this is the automorphism `Φ = id + N` given by `step1ZAmbientShear`
with the correction `step1ZSupportedCorrection`, which reads only `z`-tail coordinates (the `z`
variables, i.e. the `z` half of the `y,z` tail-pair block of the form-(18) index) and writes
only core-`q` coordinates (the matched `q` variables).  This file realizes `Φ` as a change of
the generated form-(18) basis, as `step1YRecoordinateBasis` does for the `y`-pivot shear.

The new basis `step1ZRecoordinateBasis` has coordinate map `Φ ∘ repr`.  Consequently its
fourth-row coefficient submodule is exactly `Φ(W₄)` (`step1ZRecoordinateFourthSubmodule_eq`),
the submodule `step1ZFourthSubmodule` in which `exists_qFree_mem_step1ZFourthSubmodule`
finds the paper's `q`-free `z`-pivot rows.

The substitution `z_k ↦ z_k + σ_k(q)` moves only the `M₂`
form-(18) variables, since eq. (18) has `M₁x = g, r(1), v, p, u, y` and
`M₂x = g, r(2), v, q, w, z`.  So the `M₁` and `M₃` families are fixed pointwise
(`step1ZRecoordinateFamily_eq_original_of_isFirstRowVariable`,
`step1ZRecoordinateThirdRowFamily_eq_original`) and the rowspace of `M₂` is preserved
(`step1ZRecoordinateFamily_secondRow_span`).  For the `y`-pivot shear the roles are
exchanged: `M₂` and `M₃` are fixed pointwise and the rowspace of `M₁` is preserved.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

namespace FinePartition.Step1

variable {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
  {hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}

/-- The generated form-(18) basis after the paper's `z`-pivot change of
variables.  Its coordinate map is, by definition, the original coordinate map
followed by the shear `step1ZAmbientShear` with correction `step1ZSupportedCorrection`. -/
noncomputable def step1ZRecoordinateBasis
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    Module.Basis
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
      F2 (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U) :=
  Module.Basis.ofRepr
    ((NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
        A hPairDis).repr.trans
      (step1ZAmbientShear A U (step1ZSupportedCorrection S H)))

/-- The exact coordinate identity for the re-coordinated basis. -/
@[simp] theorem step1ZRecoordinateBasis_repr
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (x : NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U) :
    (step1ZRecoordinateBasis S H).repr x =
      step1ZAmbientShear A U (step1ZSupportedCorrection S H)
        ((NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
          A hPairDis).repr x) :=
  rfl

/-- Evaluating coefficients in the new basis first applies the inverse shear
and then evaluates them in the original form-(18) basis. -/
theorem step1ZRecoordinateBasis_repr_symm
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (c : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
      F2) :
    (step1ZRecoordinateBasis S H).repr.symm c =
      (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
          A hPairDis).repr.symm
        ((step1ZAmbientShear A U (step1ZSupportedCorrection S H)).symm c) :=
  rfl

/-- The vectors of the re-coordinated basis, as a family in the generated quotient
ambient. -/
noncomputable def step1ZRecoordinateFamily
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →
      NormalForm.BlockCount.FirstThreeQuotientAmbient A :=
  fun j => (step1ZRecoordinateBasis S H j :
    NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U)

/-- The re-coordinated form-(18) family is linearly independent. -/
theorem step1ZRecoordinateFamily_linearIndependent
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    LinearIndependent F2 (step1ZRecoordinateFamily S H) := by
  exact LinearIndependent.map'
    (step1ZRecoordinateBasis S H).linearIndependent
    (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U).subtype
    (Submodule.ker_subtype _)

/-- The re-coordinated family spans exactly the original generated
first-three form-(18) ambient. -/
theorem step1ZRecoordinateFamily_span
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    Submodule.span F2 (Set.range (step1ZRecoordinateFamily S H)) =
      NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U := by
  exact submodule_span_subtype_basis_eq
    (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U)
    (step1ZRecoordinateBasis S H)

/-- The fourth quotient rowspace expressed in the re-coordinated
form-(18) basis. -/
def step1ZRecoordinateFourthSubmodule
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    Submodule F2
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
        F2) :=
  (NormalForm.Assembly.generatedFactorFourthInFirstThreeForm18Span A U).map
    (step1ZRecoordinateBasis S H).repr.toLinearMap

/-- In the re-coordinated basis the fourth-row coefficient submodule is the
Step-1 `z`-normalized submodule `Φ(W₄)` (`step1ZFourthSubmodule`). -/
theorem step1ZRecoordinateFourthSubmodule_eq
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    step1ZRecoordinateFourthSubmodule S H =
      step1ZFourthSubmodule A U (hPairDis := hPairDis)
        (step1ZSupportedCorrection S H) := by
  unfold step1ZRecoordinateFourthSubmodule step1ZFourthSubmodule
    NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
  rw [← Submodule.map_comp]
  rfl

/-! ### Preservation of the three displayed form-(18) rows -/

/-- The `z`-tail coordinates of the complete form-(18) variable index. -/
def isZVariable :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U → Prop
  | Sum.inr (Sum.inr (Sum.inr _)) => True
  | _ => False

/-- The Step-1 `z`-correction vanishes on every coordinate single outside the `z`-tail.
This is why the displayed `M₁` and `M₃` families stay pointwise fixed. -/
theorem step1ZSupportedCorrection_single_eq_zero_of_not_isZVariable
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (j : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    (hj : ¬ isZVariable j) :
    step1ZSupportedCorrection S H
        (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
          (Finsupp.single j 1)) = 0 := by
  have hZ :
      threeWayZ (R := F2)
          (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
            (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
              (Finsupp.single j 1))) = 0 := by
    ext z
    rcases j with a | j
    · simp [threeWayZ]
    rcases j with core | tail
    · simp [threeWayZ]
    rcases tail with y | z'
    · simp [threeWayZ]
    · exact (hj trivial).elim
  simp [step1ZSupportedCorrection, LinearMap.comp_apply, hZ]

/-- Re-coordinating the form-(18) basis fixes every family vector outside the `z`-tail
pointwise. -/
theorem step1ZRecoordinateFamily_eq_original_of_not_isZVariable
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (j : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    (hj : ¬ isZVariable j) :
    step1ZRecoordinateFamily S H j =
      NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U j := by
  have hcorrection :=
    step1ZSupportedCorrection_single_eq_zero_of_not_isZVariable S H j hj
  have hnilpotent :
      step1ZAmbientNilpotent A U (step1ZSupportedCorrection S H)
          (Finsupp.single j 1) = 0 := by
    simp [step1ZAmbientNilpotent, LinearMap.comp_apply, hcorrection]
  have hshear :
      step1ZAmbientShear A U (step1ZSupportedCorrection S H)
          (Finsupp.single j 1) = Finsupp.single j 1 := by
    change Finsupp.single j 1 +
        step1ZAmbientNilpotent A U (step1ZSupportedCorrection S H)
          (Finsupp.single j 1) = Finsupp.single j 1
    rw [hnilpotent, add_zero]
  have hbasis :
      step1ZRecoordinateBasis S H j =
        NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
          A hPairDis j := by
    apply (step1ZRecoordinateBasis S H).repr.injective
    rw [(step1ZRecoordinateBasis S H).repr_self,
      step1ZRecoordinateBasis_repr,
      (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
        A hPairDis).repr_self,
      hshear]
  change ((step1ZRecoordinateBasis S H j :
      NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U) :
        NormalForm.BlockCount.FirstThreeQuotientAmbient A) = _
  rw [hbasis]
  exact linearIndependentSpanBasis_coe_apply
    (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U)
    (NormalForm.Assembly.generatedFactor_firstThreeForm18FullVariableFamily_linearIndependent
      A hPairDis) j

/-- Every `M₁` form-(18) family vector is pointwise fixed by the `z`-pivot
re-coordination: eq. (18) has `M₁x = g, r(1), v, p, u, y`, and none of those is
a `z` variable. -/
theorem step1ZRecoordinateFamily_eq_original_of_isFirstRowVariable
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (j : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    (hj : Basis26.isFirstRowVariable (A := A) (U := U) j) :
    step1ZRecoordinateFamily S H j =
      NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U j := by
  apply step1ZRecoordinateFamily_eq_original_of_not_isZVariable S H j
  rcases j with a | (core | (y | z)) <;>
    simp [isZVariable, Basis26.isFirstRowVariable,
      NormalForm.FirstThree.coreTailFullVariableIsFirstRow] at hj ⊢

/-- **Form (18), `M₁` after the `z`-pivot shear.**  The change of
variables fixes the displayed `M₁` family and hence preserves its rowspace
exactly. -/
theorem step1ZRecoordinateFamily_firstRow_span
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    Submodule.span F2
        (step1ZRecoordinateFamily S H ''
          {j | Basis26.isFirstRowVariable (A := A) (U := U) j}) =
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 := by
  have hset :
      step1ZRecoordinateFamily S H ''
          {j | Basis26.isFirstRowVariable (A := A) (U := U) j} =
        NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U ''
          {j | Basis26.isFirstRowVariable (A := A) (U := U) j} := by
    apply Set.image_congr
    intro j hj
    exact step1ZRecoordinateFamily_eq_original_of_isFirstRowVariable S H j hj
  rw [hset]
  exact Basis26.span_firstRowForm18_eq_tripleQuotient A

/-- The displayed `M₃` family in the re-coordinated form-(18) basis.  Its mixed
part is the paper's paired `p_j + q_j`, not the larger span of separate `p` and
`q` axes. -/
noncomputable def step1ZRecoordinateThirdRowFamily
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18ThirdRowIndex A U →
      NormalForm.BlockCount.FirstThreeQuotientAmbient A :=
  Sum.elim
    (fun a => step1ZRecoordinateFamily S H (Sum.inl a))
    (Sum.elim
      (fun mi =>
        step1ZRecoordinateFamily S H
            (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mi) +
          step1ZRecoordinateFamily S H
            (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi))
      (Sum.elim
        (fun pl =>
          step1ZRecoordinateFamily S H
            (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable A U pl))
        (fun pr =>
          step1ZRecoordinateFamily S H
            (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable A U pr))))

/-- Every displayed `M₃` vector is pointwise unchanged by the `z`-pivot
re-coordination. -/
theorem step1ZRecoordinateThirdRowFamily_eq_original
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (j : NormalForm.Assembly.GeneratedFactorFirstThreeForm18ThirdRowIndex A U) :
    step1ZRecoordinateThirdRowFamily S H j =
      NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily A U j := by
  rcases j with a | (mi | (pl | pr))
  · change step1ZRecoordinateFamily S H (Sum.inl a) =
      NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U
        (Sum.inl a)
    exact step1ZRecoordinateFamily_eq_original_of_not_isZVariable S H _ (by
      simp [isZVariable])
  · change
      step1ZRecoordinateFamily S H
            (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mi) +
          step1ZRecoordinateFamily S H
            (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi) = _
    rw [NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_mixed_eq_fullVariable_add,
      step1ZRecoordinateFamily_eq_original_of_not_isZVariable S H
        (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mi) (by
          simp [isZVariable]),
      step1ZRecoordinateFamily_eq_original_of_not_isZVariable S H
        (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi) (by
          simp [isZVariable])]
  · change
      step1ZRecoordinateFamily S H
          (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable A U pl) = _
    rw [NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_pureLeft_eq_fullVariable]
    exact step1ZRecoordinateFamily_eq_original_of_not_isZVariable S H
      (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable A U pl) (by
        simp [isZVariable])
  · change
      step1ZRecoordinateFamily S H
          (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable A U pr) = _
    rw [NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_pureRight_eq_fullVariable]
    exact step1ZRecoordinateFamily_eq_original_of_not_isZVariable S H
      (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable A U pr) (by
        simp [isZVariable])

/-- **Form (18), `M₃` after the `z`-pivot shear.**  The displayed
family `{a, p+q, u, w}` remains pointwise fixed and spans the original `M₃`
rowspace. -/
theorem step1ZRecoordinateThirdRowFamily_span
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Submodule.span F2 (Set.range (step1ZRecoordinateThirdRowFamily S H)) =
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2 := by
  have hfamily :
      step1ZRecoordinateThirdRowFamily S H =
        NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily A U := by
    funext j
    exact step1ZRecoordinateThirdRowFamily_eq_original S H j
  rw [hfamily]
  exact NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_span_eq A hUsup

end FinePartition.Step1

end Grassmann.Pseudorandom
