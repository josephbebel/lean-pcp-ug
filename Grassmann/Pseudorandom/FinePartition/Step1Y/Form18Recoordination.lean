import Grassmann.Pseudorandom.FinePartition.Step1Y.PivotSubmodule
import Grassmann.Pseudorandom.NormalForm.Pullback.Basis
import Grassmann.Pseudorandom.Basis26.FirstRow.Space
import Grassmann.Pseudorandom.Basis26.SecondRow.Space

/-!
# Step 1 of §5.5: re-coordinating the form-(18) basis by the `y`-pivot shear

In Step 1 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), the `y`-pivot variables are substituted `y_j ↦ y_j + σ_j(v,p,u)`.
On coefficient vectors its `p`-part is the automorphism `Φ = id + N` given by `step1YAmbientShear`
with the correction `step1YSupportedCorrection`, which reads only `y`-tail coordinates (the `y`
variables, i.e. the `y` half of the `y,z` tail-pair block of the form-(18) index) and writes
only core-`p` coordinates (the matched `p` variables).  This file realizes `Φ` as a change of
the generated form-(18) basis.

The new basis `step1YRecoordinateBasis` has coordinate map `Φ ∘ repr`.  Consequently its
fourth-row coefficient submodule is exactly `Φ(W₄)` (`step1YRecoordinateFourthSubmodule_eq`),
the submodule `step1YFourthSubmodule` in which `exists_pFree_mem_step1YFourthSubmodule`
finds the paper's `p`-free `y`-pivot rows.  The second half of the file shows that the new
basis leaves the spans of the three displayed row families `M₁`, `M₂`, `M₃` of form (18)
unchanged (`step1YRecoordinateFamily_firstRow_span`, `..._secondRow_span`,
`step1YRecoordinateThirdRowFamily_span`).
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

/-- The generated form-(18) basis after the paper's `y`-pivot change of
variables.  Its coordinate map is, by definition, the original coordinate map
followed by the shear `step1YAmbientShear` with correction `step1YSupportedCorrection`. -/
noncomputable def step1YRecoordinateBasis
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    Module.Basis
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
      F2 (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U) :=
  Module.Basis.ofRepr
    ((NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
        A hPairDis).repr.trans
      (step1YAmbientShear A U (step1YSupportedCorrection S H)))

/-- The exact coordinate identity for the re-coordinated basis. -/
@[simp] theorem step1YRecoordinateBasis_repr
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (x : NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U) :
    (step1YRecoordinateBasis S H).repr x =
      step1YAmbientShear A U (step1YSupportedCorrection S H)
        ((NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
          A hPairDis).repr x) :=
  rfl

/-- Evaluating coefficients in the new basis first applies the inverse shear
and then evaluates them in the original form-(18) basis. -/
theorem step1YRecoordinateBasis_repr_symm
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (c : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
      F2) :
    (step1YRecoordinateBasis S H).repr.symm c =
      (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
          A hPairDis).repr.symm
        ((step1YAmbientShear A U (step1YSupportedCorrection S H)).symm c) :=
  rfl

/-- The vectors of the re-coordinated basis, as a family in the generated quotient
ambient. -/
noncomputable def step1YRecoordinateFamily
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →
      NormalForm.BlockCount.FirstThreeQuotientAmbient A :=
  fun j => (step1YRecoordinateBasis S H j :
    NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U)

/-- The re-coordinated form-(18) family is linearly independent. -/
theorem step1YRecoordinateFamily_linearIndependent
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    LinearIndependent F2 (step1YRecoordinateFamily S H) := by
  exact LinearIndependent.map'
    (step1YRecoordinateBasis S H).linearIndependent
    (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U).subtype
    (Submodule.ker_subtype _)

/-- The re-coordinated family spans exactly the original generated
first-three form-(18) ambient. -/
theorem step1YRecoordinateFamily_span
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    Submodule.span F2 (Set.range (step1YRecoordinateFamily S H)) =
      NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U := by
  exact submodule_span_subtype_basis_eq
    (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U)
    (step1YRecoordinateBasis S H)

/-- The fourth quotient rowspace expressed in the re-coordinated
form-(18) basis. -/
def step1YRecoordinateFourthSubmodule
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    Submodule F2
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
        F2) :=
  (NormalForm.Assembly.generatedFactorFourthInFirstThreeForm18Span A U).map
    (step1YRecoordinateBasis S H).repr.toLinearMap

/-- In the re-coordinated basis the fourth-row coefficient submodule is the
Step-1 normalized submodule `Φ(W₄)` (`step1YFourthSubmodule`). -/
theorem step1YRecoordinateFourthSubmodule_eq
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    step1YRecoordinateFourthSubmodule S H =
      step1YFourthSubmodule A U (hPairDis := hPairDis)
        (step1YSupportedCorrection S H) := by
  unfold step1YRecoordinateFourthSubmodule step1YFourthSubmodule
    NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
  rw [← Submodule.map_comp]
  rfl

/-! ### Preservation of the three displayed form-(18) rows -/

/-- The `y`-tail coordinates of the complete form-(18) variable index. -/
def isYVariable :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U → Prop
  | Sum.inr (Sum.inr (Sum.inl _)) => True
  | _ => False

/-- The Step-1 `y`-correction vanishes on every coordinate single outside the `y`-tail.
This is why the `M₂` family and the displayed `M₃` family stay pointwise fixed. -/
theorem step1YSupportedCorrection_single_eq_zero_of_not_isYVariable
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (j : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    (hj : ¬ isYVariable j) :
    step1YSupportedCorrection S H
        (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
          (Finsupp.single j 1)) = 0 := by
  have hY :
      threeWayY (R := F2)
          (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U
            (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
              (Finsupp.single j 1))) = 0 := by
    ext y
    rcases j with a | j
    · simp [threeWayY]
    rcases j with core | tail
    · simp [threeWayY]
    rcases tail with y' | z
    · exact (hj trivial).elim
    · simp [threeWayY]
  simp [step1YSupportedCorrection, LinearMap.comp_apply, hY]

/-- Re-coordinating the form-(18) basis fixes every family vector outside the `y`-tail
pointwise. -/
theorem step1YRecoordinateFamily_eq_original_of_not_isYVariable
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (j : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    (hj : ¬ isYVariable j) :
    step1YRecoordinateFamily S H j =
      NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U j := by
  have hcorrection :=
    step1YSupportedCorrection_single_eq_zero_of_not_isYVariable S H j hj
  have hnilpotent :
      step1YAmbientNilpotent A U (step1YSupportedCorrection S H)
          (Finsupp.single j 1) = 0 := by
    simp [step1YAmbientNilpotent, LinearMap.comp_apply, hcorrection]
  have hshear :
      step1YAmbientShear A U (step1YSupportedCorrection S H)
          (Finsupp.single j 1) = Finsupp.single j 1 := by
    change Finsupp.single j 1 +
        step1YAmbientNilpotent A U (step1YSupportedCorrection S H)
          (Finsupp.single j 1) = Finsupp.single j 1
    rw [hnilpotent, add_zero]
  have hbasis :
      step1YRecoordinateBasis S H j =
        NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
          A hPairDis j := by
    apply (step1YRecoordinateBasis S H).repr.injective
    rw [(step1YRecoordinateBasis S H).repr_self,
      step1YRecoordinateBasis_repr,
      (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
        A hPairDis).repr_self,
      hshear]
  change ((step1YRecoordinateBasis S H j :
      NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U) :
        NormalForm.BlockCount.FirstThreeQuotientAmbient A) = _
  rw [hbasis]
  exact linearIndependentSpanBasis_coe_apply
    (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U)
    (NormalForm.Assembly.generatedFactor_firstThreeForm18FullVariableFamily_linearIndependent
      A hPairDis) j

/-- Every core-`p` axis coefficient is supported on the `M₁` form-(18) variables.
This is the support fact behind preservation of the first displayed
row under the `y`-pivot shear. -/
theorem corePAxisMap_support_subset_isFirstRowVariable
    (x : NormalForm.BlockCount.CoreP A) :
    ↑((corePAxisMap A U x).support) ⊆
      {j | Basis26.isFirstRowVariable (A := A) (U := U) j} := by
  classical
  intro j hj
  change j ∈ (Finsupp.mapDomain (corePVariableIncl A U) x).support at hj
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hj)
  trivial

/-- The inverse `y`-pivot shear preserves support on the `M₁` coordinate block. -/
theorem step1YAmbientShear_symm_single_support_isFirstRowVariable
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (j : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    (hj : Basis26.isFirstRowVariable (A := A) (U := U) j) :
    ↑((step1YAmbientShear A U (step1YSupportedCorrection S H)).symm
        (Finsupp.single j 1)).support ⊆
      {j | Basis26.isFirstRowVariable (A := A) (U := U) j} := by
  intro k hk
  by_contra hkFirst
  have hjk : j ≠ k := by
    intro h
    subst k
    exact hkFirst hj
  have hsingle : Finsupp.single j (1 : F2) k = 0 := Finsupp.single_eq_of_ne hjk.symm
  have hnilpotent :
      step1YAmbientNilpotent A U (step1YSupportedCorrection S H)
          (Finsupp.single j 1) k = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hmem
    exact hkFirst
      (corePAxisMap_support_subset_isFirstRowVariable
        (step1YSupportedCorrection S H
          (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
            (Finsupp.single j 1))) hmem)
  have hne := Finsupp.mem_support_iff.mp hk
  change Finsupp.single j 1 k -
      step1YAmbientNilpotent A U (step1YSupportedCorrection S H)
        (Finsupp.single j 1) k ≠ 0 at hne
  simp only [hnilpotent, sub_zero] at hne
  exact hne hsingle

/-- The forward `y`-pivot shear preserves support on the `M₁` coordinate block. -/
theorem step1YAmbientShear_single_support_isFirstRowVariable
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (j : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    (hj : Basis26.isFirstRowVariable (A := A) (U := U) j) :
    ↑((step1YAmbientShear A U (step1YSupportedCorrection S H)
        (Finsupp.single j 1)).support) ⊆
      {j | Basis26.isFirstRowVariable (A := A) (U := U) j} := by
  intro k hk
  by_contra hkFirst
  have hjk : j ≠ k := by
    intro h
    subst k
    exact hkFirst hj
  have hsingle : Finsupp.single j (1 : F2) k = 0 := Finsupp.single_eq_of_ne hjk.symm
  have hnilpotent :
      step1YAmbientNilpotent A U (step1YSupportedCorrection S H)
          (Finsupp.single j 1) k = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hmem
    exact hkFirst
      (corePAxisMap_support_subset_isFirstRowVariable
        (step1YSupportedCorrection S H
          (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
            (Finsupp.single j 1))) hmem)
  have hne := Finsupp.mem_support_iff.mp hk
  change Finsupp.single j 1 k +
      step1YAmbientNilpotent A U (step1YSupportedCorrection S H)
        (Finsupp.single j 1) k ≠ 0 at hne
  simp only [hnilpotent, add_zero] at hne
  exact hne hsingle

/-- **Form (18), `M₁` after Step 1.**  Replacing each `y` variable by
itself plus a core-`p` combination preserves the displayed `M₁` rowspace exactly. -/
theorem step1YRecoordinateFamily_firstRow_span
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    Submodule.span F2
        (step1YRecoordinateFamily S H ''
          {j | Basis26.isFirstRowVariable (A := A) (U := U) j}) =
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 := by
  have oldBasisMem
      (x : NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U)
      (hx :
        ↑((NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
            A hPairDis).repr x).support ⊆
          {j | Basis26.isFirstRowVariable (A := A) (U := U) j}) :
      (x : NormalForm.BlockCount.FirstThreeQuotientAmbient A) ∈
        Submodule.span F2
          (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U ''
            {j | Basis26.isFirstRowVariable (A := A) (U := U) j}) := by
    have hxSpan :
        x ∈ Submodule.span F2
          (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
              A hPairDis ''
            {j | Basis26.isFirstRowVariable (A := A) (U := U) j}) :=
      ((NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
        A hPairDis).mem_span_image).2 hx
    have hmap :
        (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U).subtype x ∈
          (Submodule.span F2
            (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
                A hPairDis ''
              {j | Basis26.isFirstRowVariable (A := A) (U := U) j})).map
            (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U).subtype :=
      Submodule.mem_map_of_mem hxSpan
    rw [Submodule.map_span] at hmap
    have hset :
        (fun j =>
            (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U).subtype
              (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
                A hPairDis j)) ''
            {j | Basis26.isFirstRowVariable (A := A) (U := U) j} =
          NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U ''
            {j | Basis26.isFirstRowVariable (A := A) (U := U) j} := by
      apply Set.image_congr
      intro j _
      exact linearIndependentSpanBasis_coe_apply
        (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U)
        (NormalForm.Assembly.generatedFactor_firstThreeForm18FullVariableFamily_linearIndependent
          A hPairDis) j
    rw [Set.image_image, hset] at hmap
    exact hmap
  have newBasisMem
      (x : NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U)
      (hx : ↑((step1YRecoordinateBasis S H).repr x).support ⊆
        {j | Basis26.isFirstRowVariable (A := A) (U := U) j}) :
      (x : NormalForm.BlockCount.FirstThreeQuotientAmbient A) ∈
        Submodule.span F2
          (step1YRecoordinateFamily S H ''
            {j | Basis26.isFirstRowVariable (A := A) (U := U) j}) := by
    have hxSpan :
        x ∈ Submodule.span F2
          (step1YRecoordinateBasis S H ''
            {j | Basis26.isFirstRowVariable (A := A) (U := U) j}) :=
      ((step1YRecoordinateBasis S H).mem_span_image).2 hx
    have hmap :
        (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U).subtype x ∈
          (Submodule.span F2
            (step1YRecoordinateBasis S H ''
              {j | Basis26.isFirstRowVariable (A := A) (U := U) j})).map
            (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U).subtype :=
      Submodule.mem_map_of_mem hxSpan
    rw [Submodule.map_span, Set.image_image] at hmap
    exact hmap
  have hspan :
      Submodule.span F2
          (step1YRecoordinateFamily S H ''
            {j | Basis26.isFirstRowVariable (A := A) (U := U) j}) =
        Submodule.span F2
          (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U ''
            {j | Basis26.isFirstRowVariable (A := A) (U := U) j}) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      apply oldBasisMem (x := step1YRecoordinateBasis S H j)
      have hrepr :
          (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
              A hPairDis).repr (step1YRecoordinateBasis S H j) =
            (step1YAmbientShear A U (step1YSupportedCorrection S H)).symm
              (Finsupp.single j 1) := by
        apply (step1YAmbientShear A U (step1YSupportedCorrection S H)).injective
        rw [(step1YAmbientShear A U
            (step1YSupportedCorrection S H)).apply_symm_apply]
        rw [← step1YRecoordinateBasis_repr]
        exact (step1YRecoordinateBasis S H).repr_self j
      rw [hrepr]
      exact step1YAmbientShear_symm_single_support_isFirstRowVariable S H j hj
    · rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      have hmem :
          ((NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
              A hPairDis j :
            NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U) :
              NormalForm.BlockCount.FirstThreeQuotientAmbient A) ∈
            Submodule.span F2
              (step1YRecoordinateFamily S H ''
                {j | Basis26.isFirstRowVariable (A := A) (U := U) j}) := by
        apply newBasisMem
        rw [step1YRecoordinateBasis_repr,
          (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
            A hPairDis).repr_self]
        exact step1YAmbientShear_single_support_isFirstRowVariable S H j hj
      have hcoe :
          ((NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
              A hPairDis j :
            NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U) :
              NormalForm.BlockCount.FirstThreeQuotientAmbient A) =
            NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U j := by
        exact linearIndependentSpanBasis_coe_apply
          (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U)
          (NormalForm.Assembly.generatedFactor_firstThreeForm18FullVariableFamily_linearIndependent
            A hPairDis) j
      rw [hcoe] at hmem
      exact hmem
  rw [hspan]
  exact Basis26.span_firstRowForm18_eq_tripleQuotient A

/-- Every `M₂` form-(18) family vector is pointwise fixed by the `y`-pivot
re-coordination. -/
theorem step1YRecoordinateFamily_eq_original_of_isSecondRowVariable
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (j : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    (hj : Basis26.isSecondRowVariable (A := A) (U := U) j) :
    step1YRecoordinateFamily S H j =
      NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U j := by
  apply step1YRecoordinateFamily_eq_original_of_not_isYVariable S H j
  rcases j with a | (core | (y | z)) <;>
    simp [isYVariable, Basis26.isSecondRowVariable,
      NormalForm.FirstThree.coreTailFullVariableIsSecondRow] at hj ⊢

/-- **Form (18), `M₂` after Step 1.**  The `y`-pivot change fixes the
displayed `M₂` family and hence preserves its rowspace exactly. -/
theorem step1YRecoordinateFamily_secondRow_span
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    Submodule.span F2
        (step1YRecoordinateFamily S H ''
          {j | Basis26.isSecondRowVariable (A := A) (U := U) j}) =
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1 := by
  have hset :
      step1YRecoordinateFamily S H ''
          {j | Basis26.isSecondRowVariable (A := A) (U := U) j} =
        NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U ''
          {j | Basis26.isSecondRowVariable (A := A) (U := U) j} := by
    apply Set.image_congr
    intro j hj
    exact step1YRecoordinateFamily_eq_original_of_isSecondRowVariable S H j hj
  rw [hset]
  exact Basis26.span_secondRowForm18_eq_tripleQuotient A

/-- The displayed `M₃` family in the re-coordinated form-(18) basis.  Its mixed
part is the paper's paired `p_j + q_j`, not the larger span of separate `p` and
`q` axes. -/
noncomputable def step1YRecoordinateThirdRowFamily
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    NormalForm.Assembly.GeneratedFactorFirstThreeForm18ThirdRowIndex A U →
      NormalForm.BlockCount.FirstThreeQuotientAmbient A :=
  Sum.elim
    (fun a => step1YRecoordinateFamily S H (Sum.inl a))
    (Sum.elim
      (fun mi =>
        step1YRecoordinateFamily S H
            (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mi) +
          step1YRecoordinateFamily S H
            (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi))
      (Sum.elim
        (fun pl =>
          step1YRecoordinateFamily S H
            (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable A U pl))
        (fun pr =>
          step1YRecoordinateFamily S H
            (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable A U pr))))

/-- Every displayed `M₃` vector is pointwise unchanged by the `y`-pivot
re-coordination. -/
theorem step1YRecoordinateThirdRowFamily_eq_original
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (j : NormalForm.Assembly.GeneratedFactorFirstThreeForm18ThirdRowIndex A U) :
    step1YRecoordinateThirdRowFamily S H j =
      NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily A U j := by
  rcases j with a | (mi | (pl | pr))
  · change step1YRecoordinateFamily S H (Sum.inl a) =
      NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U
        (Sum.inl a)
    exact step1YRecoordinateFamily_eq_original_of_not_isYVariable S H _ (by
      simp [isYVariable])
  · change
      step1YRecoordinateFamily S H
            (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mi) +
          step1YRecoordinateFamily S H
            (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi) = _
    rw [NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_mixed_eq_fullVariable_add,
      step1YRecoordinateFamily_eq_original_of_not_isYVariable S H
        (NormalForm.Assembly.GeneratedFactorFirstThreeMixedPVariable A U mi) (by
          simp [isYVariable]),
      step1YRecoordinateFamily_eq_original_of_not_isYVariable S H
        (NormalForm.Assembly.GeneratedFactorFirstThreeMixedQVariable A U mi) (by
          simp [isYVariable])]
  · change
      step1YRecoordinateFamily S H
          (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable A U pl) = _
    rw [NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_pureLeft_eq_fullVariable]
    exact step1YRecoordinateFamily_eq_original_of_not_isYVariable S H
      (NormalForm.Assembly.GeneratedFactorFirstThreePureLeftVariable A U pl) (by
        simp [isYVariable])
  · change
      step1YRecoordinateFamily S H
          (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable A U pr) = _
    rw [NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_pureRight_eq_fullVariable]
    exact step1YRecoordinateFamily_eq_original_of_not_isYVariable S H
      (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable A U pr) (by
        simp [isYVariable])

/-- **Form (18), `M₃` after Step 1.**  The displayed family
`{a, p+q, u, w}` remains pointwise fixed and spans the original `M₃` rowspace. -/
theorem step1YRecoordinateThirdRowFamily_span
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Submodule.span F2 (Set.range (step1YRecoordinateThirdRowFamily S H)) =
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2 := by
  have hfamily :
      step1YRecoordinateThirdRowFamily S H =
        NormalForm.Assembly.generatedFactorFirstThreeForm18ThirdRowFamily A U := by
    funext j
    exact step1YRecoordinateThirdRowFamily_eq_original S H j
  rw [hfamily]
  exact NormalForm.Assembly.generatedFactor_firstThreeForm18ThirdRowFamily_span_eq A hUsup

end FinePartition.Step1

end Grassmann.Pseudorandom
