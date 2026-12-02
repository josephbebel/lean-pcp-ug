import Grassmann.Pseudorandom.NormalForm.RowLaws
import Grassmann.Pseudorandom.NormalForm.SecondCoordinate.RowCompatibleRepresentatives

/-!
# Row-compatible pullback of form (18)

This file pulls the complete form-(18) quotient family across the H3 quotient
while retaining its exact M1/M2/M3 row-membership pattern.
-/

namespace Grassmann.Pseudorandom.NormalForm.FirstThree

/--
The form-(18) quotient family admits representatives obeying the same semantic
row laws in the original ambient.
-/
theorem exists_coreTailFullVariableFamily_rowCompatibleLift {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (rowSpace removedBlock : Fin 4 → Submodule K E)
    (hpresent : ∀ missing present, missing ≠ present →
      removedBlock missing ≤ rowSpace present)
    (C U : Submodule K (E ⧸ threeWiseRemovedSpace removedBlock))
    (hC : C ≤
      (rowSpace 0).map (threeWiseRemovedSpace removedBlock).mkQ ⊔
        (rowSpace 1).map (threeWiseRemovedSpace removedBlock).mkQ)
    (hABC :
      ((rowSpace 0).map (threeWiseRemovedSpace removedBlock).mkQ ⊓
          (rowSpace 1).map (threeWiseRemovedSpace removedBlock).mkQ) ⊓ C = ⊥)
    (hCM3 : C ≤ (rowSpace 2).map (threeWiseRemovedSpace removedBlock).mkQ)
    (hUM3 : U ≤ (rowSpace 2).map (threeWiseRemovedSpace removedBlock).mkQ)
    {α : Type*} (a : Module.Basis α K U) :
    ∃ lift : CoreTailFullVariableIndex
        ((rowSpace 0).map (threeWiseRemovedSpace removedBlock).mkQ)
        ((rowSpace 1).map (threeWiseRemovedSpace removedBlock).mkQ) C α → E,
      (threeWiseRemovedSpace removedBlock).mkQ ∘ lift =
          coreTailFullVariableFamily hC hABC a ∧
        CoreTailFullVariableRowLaws
          ((rowSpace 0).map (threeWiseRemovedSpace removedBlock).mkQ)
          ((rowSpace 1).map (threeWiseRemovedSpace removedBlock).mkQ) C
          (rowSpace 0) (rowSpace 1) (rowSpace 2) lift := by
  let removedSpace := threeWiseRemovedSpace removedBlock
  let quotientRow : Fin 4 → Submodule K (E ⧸ removedSpace) :=
    fun s ↦ (rowSpace s).map removedSpace.mkQ
  let family := coreTailFullVariableFamily hC hABC a
  have hrowLaws : CoreTailFullVariableRowLaws
      (quotientRow 0) (quotientRow 1) C
      (quotientRow 0) (quotientRow 1) (quotientRow 2) family := by
    exact coreTailFullVariableFamily_rowLaws hC hABC hCM3 hUM3 a
  have singleRepresentative : ∀ s {x : E ⧸ removedSpace}, x ∈ quotientRow s →
      ∃ representative : E,
        removedSpace.mkQ representative = x ∧ representative ∈ rowSpace s := by
    intro s x hx
    rcases hx with ⟨representative, hrow, hclass⟩
    exact ⟨representative, hclass, hrow⟩
  have commonRepresentative : ∀ {first second : Fin 4}, first ≠ second →
      ∀ {x : E ⧸ removedSpace}, x ∈ quotientRow first → x ∈ quotientRow second →
        ∃ representative : E,
          removedSpace.mkQ representative = x ∧
            representative ∈ rowSpace first ∧ representative ∈ rowSpace second := by
    intro first second hne x hfirst hsecond
    rcases hfirst with ⟨firstRep, hfirstRow, hfirstClass⟩
    rcases hsecond with ⟨secondRep, hsecondRow, hsecondClass⟩
    have hsame : removedSpace.mkQ firstRep = removedSpace.mkQ secondRep := by
      rw [hfirstClass, hsecondClass]
    obtain ⟨adjustment, _, hadjustedClass, hadjustedFirst, hadjustedSecond⟩ :=
      exists_removedBlockAdjustment rowSpace removedBlock hpresent hne.symm
        hfirstRow hsecondRow hsame
    exact ⟨firstRep - adjustment, hadjustedClass.trans hfirstClass,
      hadjustedFirst, hadjustedSecond⟩
  have haExists : ∀ ai, ∃ representative : E,
      removedSpace.mkQ representative = family (Sum.inl ai) ∧
        representative ∈ rowSpace 2 := by
    intro ai
    exact singleRepresentative 2 (hrowLaws (Sum.inl ai))
  choose aLift haClass haRow using haExists
  have hvExists : ∀ vi, ∃ representative : E,
      removedSpace.mkQ representative =
          family (Sum.inr (Sum.inl (Sum.inl vi))) ∧
        representative ∈ rowSpace 0 ∧ representative ∈ rowSpace 1 := by
    intro vi
    exact commonRepresentative (by decide)
      (hrowLaws (Sum.inr (Sum.inl (Sum.inl vi)))).1
      (hrowLaws (Sum.inr (Sum.inl (Sum.inl vi)))).2
  choose vLift hvClass hvFirst hvSecond using hvExists
  have hpqExists : ∀ pi, ∃ pRep qRep : E,
      removedSpace.mkQ pRep =
          family (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl pi))))) ∧
        removedSpace.mkQ qRep =
          family (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl pi))))) ∧
        pRep ∈ rowSpace 0 ∧ qRep ∈ rowSpace 1 ∧ pRep + qRep ∈ rowSpace 2 := by
    intro pi
    have hp := hrowLaws (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl pi)))))
    have hq := hrowLaws (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl pi)))))
    exact exists_pairRepresentatives_add_mem_row rowSpace removedBlock hpresent
      (by decide) hp.1 hq hp.2
  choose pLift qLift hpClass hqClass hpRow hqRow hpqRow using hpqExists
  have huExists : ∀ ui, ∃ representative : E,
      removedSpace.mkQ representative =
          family (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ui))))) ∧
        representative ∈ rowSpace 0 ∧ representative ∈ rowSpace 2 := by
    intro ui
    have hu := hrowLaws (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ui)))))
    exact commonRepresentative (by decide) hu.1 hu.2
  choose uLift huClass huFirst huThird using huExists
  have hwExists : ∀ wi, ∃ representative : E,
      removedSpace.mkQ representative =
          family (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr wi))))) ∧
        representative ∈ rowSpace 1 ∧ representative ∈ rowSpace 2 := by
    intro wi
    have hw := hrowLaws (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr wi)))))
    exact commonRepresentative (by decide) hw.1 hw.2
  choose wLift hwClass hwSecond hwThird using hwExists
  have hyExists : ∀ yi, ∃ representative : E,
      removedSpace.mkQ representative = family (Sum.inr (Sum.inr (Sum.inl yi))) ∧
        representative ∈ rowSpace 0 := by
    intro yi
    exact singleRepresentative 0 (hrowLaws (Sum.inr (Sum.inr (Sum.inl yi))))
  choose yLift hyClass hyRow using hyExists
  have hzExists : ∀ zi, ∃ representative : E,
      removedSpace.mkQ representative = family (Sum.inr (Sum.inr (Sum.inr zi))) ∧
        representative ∈ rowSpace 1 := by
    intro zi
    exact singleRepresentative 1 (hrowLaws (Sum.inr (Sum.inr (Sum.inr zi))))
  choose zLift hzClass hzRow using hzExists
  let lift : CoreTailFullVariableIndex (quotientRow 0) (quotientRow 1) C α → E :=
    fun index ↦
      match index with
      | Sum.inl ai => aLift ai
      | Sum.inr (Sum.inl (Sum.inl vi)) => vLift vi
      | Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl pi)))) => pLift pi
      | Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr ui)))) => uLift ui
      | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl qi)))) => qLift qi
      | Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr wi)))) => wLift wi
      | Sum.inr (Sum.inr (Sum.inl yi)) => yLift yi
      | Sum.inr (Sum.inr (Sum.inr zi)) => zLift zi
  refine ⟨lift, ?_, ?_⟩
  · funext index
    cases index with
    | inl ai => exact haClass ai
    | inr rest =>
      cases rest with
      | inl core =>
        cases core with
        | inl vi => exact hvClass vi
        | inr side =>
          cases side with
          | inl firstSide =>
            cases firstSide with
            | inl pi => exact hpClass pi
            | inr ui => exact huClass ui
          | inr secondSide =>
            cases secondSide with
            | inl qi => exact hqClass qi
            | inr wi => exact hwClass wi
      | inr tail =>
        cases tail with
        | inl yi => exact hyClass yi
        | inr zi => exact hzClass zi
  · intro index
    cases index with
    | inl ai => exact haRow ai
    | inr rest =>
      cases rest with
      | inl core =>
        cases core with
        | inl vi => exact ⟨hvFirst vi, hvSecond vi⟩
        | inr side =>
          cases side with
          | inl firstSide =>
            cases firstSide with
            | inl pi => exact ⟨hpRow pi, hpqRow pi⟩
            | inr ui => exact ⟨huFirst ui, huThird ui⟩
          | inr secondSide =>
            cases secondSide with
            | inl qi => exact hqRow qi
            | inr wi => exact ⟨hwSecond wi, hwThird wi⟩
      | inr tail =>
        cases tail with
        | inl yi => exact hyRow yi
        | inr zi => exact hzRow zi

end Grassmann.Pseudorandom.NormalForm.FirstThree
