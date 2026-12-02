import Grassmann.Pseudorandom.NormalForm.FirstThree

/-!
# Row laws for the form-(18) variable family

This file records the semantic M1/M2/M3 membership laws of the complete
core/tail variable family before it is pulled back across the H3 quotient.
-/

namespace Grassmann.Pseudorandom.NormalForm.FirstThree

variable {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]

/-- The eight form-(18) blocks obey their paper row-membership pattern. -/
def CoreTailFullVariableRowLaws
    {Q : Type*} [AddCommGroup Q] [Module K Q]
    (indexA indexB indexC : Submodule K Q) (rowA rowB rowM3 : Submodule K E)
    {α : Type*} (family : CoreTailFullVariableIndex indexA indexB indexC α → E) : Prop :=
  ∀ index,
    match index with
    | Sum.inl a => family (Sum.inl a) ∈ rowM3
    | Sum.inr (Sum.inl (Sum.inl v)) =>
        family (Sum.inr (Sum.inl (Sum.inl v))) ∈ rowA ∧
          family (Sum.inr (Sum.inl (Sum.inl v))) ∈ rowB
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl p)))) =>
        family (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl p))))) ∈ rowA ∧
          family (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl p))))) +
              family (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl p))))) ∈ rowM3
    | Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr u)))) =>
        family (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr u))))) ∈ rowA ∧
          family (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr u))))) ∈ rowM3
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl q)))) =>
        family (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl q))))) ∈ rowB
    | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr w)))) =>
        family (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr w))))) ∈ rowB ∧
          family (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr w))))) ∈ rowM3
    | Sum.inr (Sum.inr (Sum.inl y)) =>
        family (Sum.inr (Sum.inr (Sum.inl y))) ∈ rowA
    | Sum.inr (Sum.inr (Sum.inr z)) =>
        family (Sum.inr (Sum.inr (Sum.inr z))) ∈ rowB

/--
The complete core/tail family produced by the Section 5.2 construction obeys
the exact form-(18) row laws.
-/
theorem coreTailFullVariableFamily_rowLaws
    {A B C M3 U : Submodule K E} {α : Type*}
    (hC : C ≤ A ⊔ B) (hABC : A ⊓ B ⊓ C = ⊥)
    (hCM3 : C ≤ M3) (hUM3 : U ≤ M3) (a : Module.Basis α K U) :
    CoreTailFullVariableRowLaws A B C A B M3
      (coreTailFullVariableFamily hC hABC a) := by
  let family := coreTailFullVariableFamily hC hABC a
  let Acore := firstInteractiveCore A B C
  let Bcore := secondInteractiveCore A B C
  have hAcore : Acore ≤ Bcore ⊔ C :=
    firstInteractiveCore_le_secondCore_sup_third
  have hBcore : Bcore ≤ Acore ⊔ C :=
    secondInteractiveCore_le_firstCore_sup_third
  have hCcore : C ≤ Acore ⊔ Bcore :=
    third_le_firstCore_sup_secondCore hC
  have hABCcore : Acore ⊓ Bcore ⊓ C = ⊥ :=
    interactiveCores_inf_third_eq_bot hABC
  have hfirst : ∀ index,
      coreTailFullVariableIsFirstRow index → family index ∈ A := by
    intro index hindex
    rw [← coreTailFullVariableFamily_image_isFirstRow_span hC hABC a]
    exact Submodule.subset_span ⟨index, hindex, rfl⟩
  have hsecond : ∀ index,
      coreTailFullVariableIsSecondRow index → family index ∈ B := by
    intro index hindex
    cases index with
    | inl ai => simp [coreTailFullVariableIsSecondRow] at hindex
    | inr rest =>
      cases rest with
      | inl core =>
        cases core with
        | inl vi =>
          change
            ((ThreeRowNormalForm.sharedBasis Acore Bcore vi : ↥(Acore ⊓ Bcore)) : E) ∈ B
          apply secondInteractiveCore_le A B C
          exact (show
            ((ThreeRowNormalForm.sharedBasis Acore Bcore vi : ↥(Acore ⊓ Bcore)) : E) ∈
              Acore ⊓ Bcore from Submodule.coe_mem _).2
        | inr side =>
          cases side with
          | inl firstPrivate =>
            simp [coreTailFullVariableIsSecondRow] at hindex
          | inr secondPrivate =>
            cases secondPrivate with
            | inl qi =>
              change
                ((ThreeRowNormalForm.secondRowBasis (A := Acore) (B := Bcore) (C := C)
                    hBcore (Sum.inr (Sum.inl qi)) : Bcore) : E) ∈ B
              exact secondInteractiveCore_le A B C (Submodule.coe_mem _)
            | inr wi =>
              change
                ((ThreeRowNormalForm.thirdRowBasis_pureRightSharedCorrection
                      hAcore hBcore hCcore hABCcore wi : ↥(Acore ⊓ Bcore)) : E) +
                    ((ThreeRowNormalForm.secondRowBasis
                      (A := Acore) (B := Bcore) (C := C) hBcore
                        (Sum.inr (Sum.inr wi)) : Bcore) : E) ∈ B
              apply B.add_mem
              · apply secondInteractiveCore_le A B C
                exact (show
                  ((ThreeRowNormalForm.thirdRowBasis_pureRightSharedCorrection
                    hAcore hBcore hCcore hABCcore wi : ↥(Acore ⊓ Bcore)) : E) ∈
                      Acore ⊓ Bcore from Submodule.coe_mem _).2
              · exact secondInteractiveCore_le A B C (Submodule.coe_mem _)
      | inr tail =>
        cases tail with
        | inl yi => simp [coreTailFullVariableIsSecondRow] at hindex
        | inr zi =>
          change
            ((Module.Basis.ofVectorSpace K (secondTailComplement A B C) zi :
                secondTailComplement A B C) : E) ∈ B
          exact (secondTailComplement_spec A B C).1 (Submodule.coe_mem _)
  intro index
  cases index with
  | inl ai =>
    exact hUM3 (a ai).property
  | inr rest =>
    cases rest with
    | inl core =>
      cases core with
      | inl vi =>
        exact ⟨hfirst _ trivial, hsecond _ trivial⟩
      | inr side =>
        cases side with
        | inl firstPrivate =>
          cases firstPrivate with
          | inl pi =>
            refine ⟨hfirst _ trivial, ?_⟩
            rw [← coreTailThirdRowForm18Family_mixed_eq_fullVariable_add hC hABC a pi]
            exact hCM3 (Submodule.coe_mem _)
          | inr ui =>
            refine ⟨hfirst _ trivial, ?_⟩
            change
              ((ThreeRowNormalForm.correctedFirstVariableFamily
                (A := Acore) (B := Bcore) (C := C)
                hAcore hBcore hCcore hABCcore (Sum.inr (Sum.inr ui)) : Acore) : E) ∈ M3
            have hmem :
                ((ThreeRowNormalForm.thirdRowBasis (A := Acore) (B := Bcore) (C := C)
                  hCcore hABCcore (Sum.inr (Sum.inl ui)) : C) : E) ∈ M3 :=
              hCM3 (Submodule.coe_mem _)
            rw [ThreeRowNormalForm.thirdRowBasis_pureLeft_eq_correctedVariable_yPure
              hAcore hBcore hCcore hABCcore ui] at hmem
            simpa [ThreeRowNormalForm.correctedVariableFamily] using hmem
        | inr secondPrivate =>
          cases secondPrivate with
          | inl qi =>
            exact hsecond _ trivial
          | inr wi =>
            refine ⟨hsecond _ trivial, ?_⟩
            change
              ((ThreeRowNormalForm.thirdRowBasis_pureRightSharedCorrection
                    hAcore hBcore hCcore hABCcore wi : ↥(Acore ⊓ Bcore)) : E) +
                  ((ThreeRowNormalForm.secondRowBasis
                    (A := Acore) (B := Bcore) (C := C) hBcore
                      (Sum.inr (Sum.inr wi)) : Bcore) : E) ∈ M3
            have hmem :
                ((ThreeRowNormalForm.thirdRowBasis (A := Acore) (B := Bcore) (C := C)
                  hCcore hABCcore (Sum.inr (Sum.inr wi)) : C) : E) ∈ M3 :=
              hCM3 (Submodule.coe_mem _)
            rw [ThreeRowNormalForm.thirdRowBasis_pureRight_eq_correctedVariable_zPure
              hAcore hBcore hCcore hABCcore wi] at hmem
            simpa [ThreeRowNormalForm.correctedVariableFamily] using hmem
    | inr tail =>
      cases tail with
      | inl yi => exact hfirst _ trivial
      | inr zi => exact hsecond _ trivial

/--
Pulling a form-(18) family across a quotient preserves all row laws when the
quotient kernel lies in each of the three rowspaces.
-/
theorem coreTailFullVariableRowLaws_of_quotient
    {Q : Type*} [AddCommGroup Q] [Module K Q]
    (indexA indexB indexC : Submodule K Q)
    (rowA rowB rowM3 kernel : Submodule K E)
    (hkernelA : kernel ≤ rowA) (hkernelB : kernel ≤ rowB)
    (hkernelM3 : kernel ≤ rowM3) {α : Type*}
    {family : CoreTailFullVariableIndex indexA indexB indexC α → E}
    {quotientFamily : CoreTailFullVariableIndex indexA indexB indexC α → E ⧸ kernel}
    (hfamily : ∀ index, kernel.mkQ (family index) = quotientFamily index)
    (hlaws : CoreTailFullVariableRowLaws indexA indexB indexC
      (rowA.map kernel.mkQ) (rowB.map kernel.mkQ) (rowM3.map kernel.mkQ)
      quotientFamily) :
    CoreTailFullVariableRowLaws indexA indexB indexC rowA rowB rowM3 family := by
  have mem_of_map : ∀ (row : Submodule K E), kernel ≤ row → ∀ {x : E},
      kernel.mkQ x ∈ row.map kernel.mkQ → x ∈ row := by
    intro row hkernel x hx
    rcases hx with ⟨rowRep, hrowRep, hclass⟩
    have hdiff : x - rowRep ∈ kernel := by
      exact (Submodule.Quotient.eq kernel).mp hclass.symm
    have hxEq : x = (x - rowRep) + rowRep := by abel
    rw [hxEq]
    exact row.add_mem (hkernel hdiff) hrowRep
  intro index
  cases index with
  | inl ai =>
    apply mem_of_map rowM3 hkernelM3
    rw [hfamily]
    exact hlaws (Sum.inl ai)
  | inr rest =>
    cases rest with
    | inl core =>
      cases core with
      | inl vi =>
        constructor
        · apply mem_of_map rowA hkernelA
          rw [hfamily]
          exact (hlaws (Sum.inr (Sum.inl (Sum.inl vi)))).1
        · apply mem_of_map rowB hkernelB
          rw [hfamily]
          exact (hlaws (Sum.inr (Sum.inl (Sum.inl vi)))).2
      | inr side =>
        cases side with
        | inl firstSide =>
          cases firstSide with
          | inl pi =>
            constructor
            · apply mem_of_map rowA hkernelA
              rw [hfamily]
              exact (hlaws
                (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl pi)))))).1
            · apply mem_of_map rowM3 hkernelM3
              rw [map_add, hfamily, hfamily]
              exact (hlaws
                (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl pi)))))).2
          | inr ui =>
            constructor
            · apply mem_of_map rowA hkernelA
              rw [hfamily]
              exact (hlaws
                (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ui)))))).1
            · apply mem_of_map rowM3 hkernelM3
              rw [hfamily]
              exact (hlaws
                (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ui)))))).2
        | inr secondSide =>
          cases secondSide with
          | inl qi =>
            apply mem_of_map rowB hkernelB
            rw [hfamily]
            exact hlaws (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl qi)))))
          | inr wi =>
            constructor
            · apply mem_of_map rowB hkernelB
              rw [hfamily]
              exact (hlaws
                (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr wi)))))).1
            · apply mem_of_map rowM3 hkernelM3
              rw [hfamily]
              exact (hlaws
                (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr wi)))))).2
    | inr tail =>
      cases tail with
      | inl yi =>
        apply mem_of_map rowA hkernelA
        rw [hfamily]
        exact hlaws (Sum.inr (Sum.inr (Sum.inl yi)))
      | inr zi =>
        apply mem_of_map rowB hkernelB
        rw [hfamily]
        exact hlaws (Sum.inr (Sum.inr (Sum.inr zi)))

end Grassmann.Pseudorandom.NormalForm.FirstThree
