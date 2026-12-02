import Grassmann.Pseudorandom.NormalForm.SecondCoordinate.ThreeWiseReduction

/-!
# Row-compatible representatives after three-wise removal

This file contains the representative adjustment used to pull the mixed
`p/q` variables of form (18) back across the complete H3 quotient.
-/

namespace Grassmann.Pseudorandom.NormalForm

/--
Choose representatives of two quotient classes in their respective rowspaces
so that their sum lies in a third rowspace whenever the quotient sum does.

The proof splits the discrepancy into the block omitted from the first row and
the three removed blocks present there.  The omitted block may be absorbed by
the second representative, while the remaining blocks may be absorbed by the
first representative.
-/
theorem exists_pairRepresentatives_add_mem_row {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (rowSpace removedBlock : Fin 4 → Submodule K E)
    (hpresent : ∀ missing present, missing ≠ present →
      removedBlock missing ≤ rowSpace present)
    {first second third : Fin 4} (hfirstSecond : first ≠ second)
    {x y : E ⧸ threeWiseRemovedSpace removedBlock}
    (hx : x ∈ (rowSpace first).map (threeWiseRemovedSpace removedBlock).mkQ)
    (hy : y ∈ (rowSpace second).map (threeWiseRemovedSpace removedBlock).mkQ)
    (hxy : x + y ∈ (rowSpace third).map (threeWiseRemovedSpace removedBlock).mkQ) :
    ∃ firstRep secondRep : E,
      (threeWiseRemovedSpace removedBlock).mkQ firstRep = x ∧
        (threeWiseRemovedSpace removedBlock).mkQ secondRep = y ∧
        firstRep ∈ rowSpace first ∧
        secondRep ∈ rowSpace second ∧
        firstRep + secondRep ∈ rowSpace third := by
  let removedSpace := threeWiseRemovedSpace removedBlock
  rcases hx with ⟨a, ha, hax⟩
  rcases hy with ⟨b, hb, hby⟩
  rcases hxy with ⟨c, hc, hcxy⟩
  have habcClass : removedSpace.mkQ (a + b) = removedSpace.mkQ c := calc
    removedSpace.mkQ (a + b) = removedSpace.mkQ a + removedSpace.mkQ b := map_add _ _ _
    _ = x + y := by rw [hax, hby]
    _ = removedSpace.mkQ c := hcxy.symm
  have habc : a + b - c ∈ removedSpace := by
    rw [Submodule.mkQ_apply] at habcClass
    exact (Submodule.Quotient.eq removedSpace).mp habcClass
  change a + b - c ∈ threeWiseRemovedSpace removedBlock at habc
  rw [threeWiseRemovedSpace_eq_sup_inRow removedBlock first] at habc
  rcases Submodule.mem_sup.mp habc with
    ⟨firstOmitted, hfirstOmitted, firstPresent, hfirstPresent, hsplit⟩
  have hfirstPresentRow : firstPresent ∈ rowSpace first := by
    have hle : threeWiseRemovedSpaceInRow removedBlock first ≤ rowSpace first := by
      refine iSup_le fun missing ↦ ?_
      refine iSup_le fun hmissing ↦ ?_
      exact hpresent missing first hmissing
    exact hle hfirstPresent
  have hfirstOmittedSecond : firstOmitted ∈ rowSpace second :=
    hpresent first second hfirstSecond hfirstOmitted
  have hfirstOmittedRemoved : firstOmitted ∈ removedSpace :=
    (le_iSup removedBlock first) hfirstOmitted
  have hfirstPresentRemoved : firstPresent ∈ removedSpace := by
    change firstPresent ∈ threeWiseRemovedSpace removedBlock
    rw [threeWiseRemovedSpace_eq_sup_inRow removedBlock first]
    exact Submodule.mem_sup_right hfirstPresent
  have hfirstOmittedZero : removedSpace.mkQ firstOmitted = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hfirstOmittedRemoved
  have hfirstPresentZero : removedSpace.mkQ firstPresent = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hfirstPresentRemoved
  let firstRep := a - firstPresent
  let secondRep := b - firstOmitted
  have hsum : firstRep + secondRep = c := calc
    firstRep + secondRep =
        (a + b - c) - (firstOmitted + firstPresent) + c := by
      simp only [firstRep, secondRep]
      abel
    _ = c := by rw [hsplit]; simp
  refine ⟨firstRep, secondRep, ?_, ?_, ?_, ?_, ?_⟩
  · change removedSpace.mkQ (a - firstPresent) = x
    rw [map_sub, hfirstPresentZero, sub_zero]
    exact hax
  · change removedSpace.mkQ (b - firstOmitted) = y
    rw [map_sub, hfirstOmittedZero, sub_zero]
    exact hby
  · exact (rowSpace first).sub_mem ha hfirstPresentRow
  · exact (rowSpace second).sub_mem hb hfirstOmittedSecond
  · rw [hsum]
    exact hc

end Grassmann.Pseudorandom.NormalForm
