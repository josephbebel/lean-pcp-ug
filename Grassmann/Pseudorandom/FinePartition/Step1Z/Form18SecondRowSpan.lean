import Grassmann.Pseudorandom.FinePartition.Step1Z.Form18Recoordination

/-!
# Step 1 of §5.5: the `z`-pivot shear preserves the `M₂` rowspace

For Step 1 of §5.5 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), the module
`Grassmann.Pseudorandom.FinePartition.Step1Z.Form18Recoordination` shows that the substitution
`z_k ↦ z_k + σ_k(q)` fixes the displayed `M₁` and `M₃` form-(18) families
pointwise.  The substitution does move the `M₂` family (it moves precisely its `z` members);
this file proves that its span is unchanged (`step1ZRecoordinateFamily_secondRow_span`).

That holds because eq. (18) reads `M₂x = g, r(2), v, q, w, z`: the correction
written by the shear is a core-`q` coefficient vector, and `q` is itself an `M₂`
variable (`coreQAxisMap_support_subset_isSecondRowVariable`).  So both the
forward and the inverse shear preserve support inside the `M₂` coordinate block,
and the two spans agree.

The `y`-pivot analogue is `step1YRecoordinateFamily_firstRow_span`, where the
`y`-shear writes a core-`p` vector and `p` is an `M₁` variable.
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

/-- Every core-`q` axis coefficient is supported on the `M₂` form-(18) variables.
This is the support fact behind preservation of the second displayed
row under the `z`-pivot shear. -/
theorem coreQAxisMap_support_subset_isSecondRowVariable
    (x : NormalForm.BlockCount.CoreQ A) :
    ↑((coreQAxisMap A U x).support) ⊆
      {j | Basis26.isSecondRowVariable (A := A) (U := U) j} := by
  classical
  intro j hj
  change j ∈ (Finsupp.mapDomain (coreQVariableIncl A U) x).support at hj
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hj)
  trivial

/-- The inverse `z`-pivot shear preserves support on the `M₂` coordinate block. -/
theorem step1ZAmbientShear_symm_single_support_isSecondRowVariable
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (j : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    (hj : Basis26.isSecondRowVariable (A := A) (U := U) j) :
    ↑((step1ZAmbientShear A U (step1ZSupportedCorrection S H)).symm
        (Finsupp.single j 1)).support ⊆
      {j | Basis26.isSecondRowVariable (A := A) (U := U) j} := by
  intro k hk
  by_contra hkSecond
  have hjk : j ≠ k := by
    intro h
    subst k
    exact hkSecond hj
  have hsingle : Finsupp.single j (1 : F2) k = 0 := Finsupp.single_eq_of_ne hjk.symm
  have hnilpotent :
      step1ZAmbientNilpotent A U (step1ZSupportedCorrection S H)
          (Finsupp.single j 1) k = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hmem
    exact hkSecond
      (coreQAxisMap_support_subset_isSecondRowVariable
        (step1ZSupportedCorrection S H
          (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
            (Finsupp.single j 1))) hmem)
  have hne := Finsupp.mem_support_iff.mp hk
  change Finsupp.single j 1 k -
      step1ZAmbientNilpotent A U (step1ZSupportedCorrection S H)
        (Finsupp.single j 1) k ≠ 0 at hne
  simp only [hnilpotent, sub_zero] at hne
  exact hne hsingle

/-- The forward `z`-pivot shear preserves support on the `M₂` coordinate block. -/
theorem step1ZAmbientShear_single_support_isSecondRowVariable
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis)
    (j : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    (hj : Basis26.isSecondRowVariable (A := A) (U := U) j) :
    ↑((step1ZAmbientShear A U (step1ZSupportedCorrection S H)
        (Finsupp.single j 1)).support) ⊆
      {j | Basis26.isSecondRowVariable (A := A) (U := U) j} := by
  intro k hk
  by_contra hkSecond
  have hjk : j ≠ k := by
    intro h
    subst k
    exact hkSecond hj
  have hsingle : Finsupp.single j (1 : F2) k = 0 := Finsupp.single_eq_of_ne hjk.symm
  have hnilpotent :
      step1ZAmbientNilpotent A U (step1ZSupportedCorrection S H)
          (Finsupp.single j 1) k = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro hmem
    exact hkSecond
      (coreQAxisMap_support_subset_isSecondRowVariable
        (step1ZSupportedCorrection S H
          (NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
            (Finsupp.single j 1))) hmem)
  have hne := Finsupp.mem_support_iff.mp hk
  change Finsupp.single j 1 k +
      step1ZAmbientNilpotent A U (step1ZSupportedCorrection S H)
        (Finsupp.single j 1) k ≠ 0 at hne
  simp only [hnilpotent, add_zero] at hne
  exact hne hsingle

/-- **Form (18), `M₂` after the `z`-pivot shear.**  Replacing each `z`
variable by itself plus a core-`q` combination preserves the displayed `M₂` rowspace
exactly. -/
theorem step1ZRecoordinateFamily_secondRow_span
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : FinePartition.A8.FourthPartition A hPairDis) :
    Submodule.span F2
        (step1ZRecoordinateFamily S H ''
          {j | Basis26.isSecondRowVariable (A := A) (U := U) j}) =
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1 := by
  have oldBasisMem
      (x : NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U)
      (hx :
        ↑((NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
            A hPairDis).repr x).support ⊆
          {j | Basis26.isSecondRowVariable (A := A) (U := U) j}) :
      (x : NormalForm.BlockCount.FirstThreeQuotientAmbient A) ∈
        Submodule.span F2
          (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U ''
            {j | Basis26.isSecondRowVariable (A := A) (U := U) j}) := by
    have hxSpan :
        x ∈ Submodule.span F2
          (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
              A hPairDis ''
            {j | Basis26.isSecondRowVariable (A := A) (U := U) j}) :=
      ((NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
        A hPairDis).mem_span_image).2 hx
    have hmap :
        (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U).subtype x ∈
          (Submodule.span F2
            (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
                A hPairDis ''
              {j | Basis26.isSecondRowVariable (A := A) (U := U) j})).map
            (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U).subtype :=
      Submodule.mem_map_of_mem hxSpan
    rw [Submodule.map_span] at hmap
    have hset :
        (fun j =>
            (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U).subtype
              (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
                A hPairDis j)) ''
            {j | Basis26.isSecondRowVariable (A := A) (U := U) j} =
          NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U ''
            {j | Basis26.isSecondRowVariable (A := A) (U := U) j} := by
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
      (hx : ↑((step1ZRecoordinateBasis S H).repr x).support ⊆
        {j | Basis26.isSecondRowVariable (A := A) (U := U) j}) :
      (x : NormalForm.BlockCount.FirstThreeQuotientAmbient A) ∈
        Submodule.span F2
          (step1ZRecoordinateFamily S H ''
            {j | Basis26.isSecondRowVariable (A := A) (U := U) j}) := by
    have hxSpan :
        x ∈ Submodule.span F2
          (step1ZRecoordinateBasis S H ''
            {j | Basis26.isSecondRowVariable (A := A) (U := U) j}) :=
      ((step1ZRecoordinateBasis S H).mem_span_image).2 hx
    have hmap :
        (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U).subtype x ∈
          (Submodule.span F2
            (step1ZRecoordinateBasis S H ''
              {j | Basis26.isSecondRowVariable (A := A) (U := U) j})).map
            (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U).subtype :=
      Submodule.mem_map_of_mem hxSpan
    rw [Submodule.map_span, Set.image_image] at hmap
    exact hmap
  have hspan :
      Submodule.span F2
          (step1ZRecoordinateFamily S H ''
            {j | Basis26.isSecondRowVariable (A := A) (U := U) j}) =
        Submodule.span F2
          (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableFamily A U ''
            {j | Basis26.isSecondRowVariable (A := A) (U := U) j}) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      apply oldBasisMem (x := step1ZRecoordinateBasis S H j)
      have hrepr :
          (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
              A hPairDis).repr (step1ZRecoordinateBasis S H j) =
            (step1ZAmbientShear A U (step1ZSupportedCorrection S H)).symm
              (Finsupp.single j 1) := by
        apply (step1ZAmbientShear A U (step1ZSupportedCorrection S H)).injective
        rw [(step1ZAmbientShear A U
            (step1ZSupportedCorrection S H)).apply_symm_apply]
        rw [← step1ZRecoordinateBasis_repr]
        exact (step1ZRecoordinateBasis S H).repr_self j
      rw [hrepr]
      exact step1ZAmbientShear_symm_single_support_isSecondRowVariable S H j hj
    · rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      have hmem :
          ((NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
              A hPairDis j :
            NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableSpan A U) :
              NormalForm.BlockCount.FirstThreeQuotientAmbient A) ∈
            Submodule.span F2
              (step1ZRecoordinateFamily S H ''
                {j | Basis26.isSecondRowVariable (A := A) (U := U) j}) := by
        apply newBasisMem
        rw [step1ZRecoordinateBasis_repr,
          (NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableBasis
            A hPairDis).repr_self]
        exact step1ZAmbientShear_single_support_isSecondRowVariable S H j hj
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
  exact Basis26.span_secondRowForm18_eq_tripleQuotient A

end FinePartition.Step1

end Grassmann.Pseudorandom
