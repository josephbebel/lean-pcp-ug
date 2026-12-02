import Grassmann.Pseudorandom.NormalForm.SecondCoordinate.ThreeWiseRemovedBasis

/-!
# Row sets of the complete three-wise removal

This file formalizes the two removed-row differences used in TR18-006 Lemmas 7.2 and 7.3.
The outer `Fin 4` index of an H3 basis row records its uniquely omitted matrix.
-/

namespace Grassmann.Pseudorandom.NormalForm

/-- The paper set difference `r(present) \ r(absent)` on semantic H3 coordinates. -/
abbrev ThreeWiseRowDifferenceIndex {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (removedBlock : Fin 4 → Submodule K E) (present absent : Fin 4) :=
  { index : ThreeWiseRemovedBasisIndex removedBlock //
    present ≠ index.1 ∧ ¬ absent ≠ index.1 }

/--
If `present` and `absent` are distinct, `r(present) \ r(absent)` is exactly the block omitted
from `absent`.
-/
def threeWiseRowDifferenceEquiv {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (removedBlock : Fin 4 → Submodule K E) {present absent : Fin 4}
    (hne : present ≠ absent) :
    ThreeWiseRowDifferenceIndex removedBlock present absent ≃
      Fin (threeWiseRemovedCount removedBlock absent) where
  toFun index := by
    have hmissing : index.1.1 = absent := (not_ne_iff.mp index.2.2).symm
    exact hmissing ▸ index.1.2
  invFun index := ⟨⟨absent, index⟩, hne, by simp⟩
  left_inv index := by
    rcases index with ⟨⟨missing, coordinate⟩, hpresent, habsent⟩
    have hmissing : absent = missing := not_ne_iff.mp habsent
    subst missing
    rfl
  right_inv index := by
    rfl

/-- Cardinality of a semantic removed-row difference. -/
theorem card_threeWiseRowDifferenceIndex {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (removedBlock : Fin 4 → Submodule K E) {present absent : Fin 4}
    (hne : present ≠ absent) :
    Fintype.card (ThreeWiseRowDifferenceIndex removedBlock present absent) =
      threeWiseRemovedCount removedBlock absent := by
  rw [Fintype.card_congr (threeWiseRowDifferenceEquiv removedBlock hne), Fintype.card_fin]

/-- The paper carrier `r(1) \ r(3)` in zero-based Lean row indices. -/
abbrev FirstNotThirdRemovedIndex {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (removedBlock : Fin 4 → Submodule K E) :=
  ThreeWiseRowDifferenceIndex removedBlock 0 2

/-- The paper carrier `r(4) \ r(2)` in zero-based Lean row indices. -/
abbrev FourthNotSecondRemovedIndex {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E]
    (removedBlock : Fin 4 → Submodule K E) :=
  ThreeWiseRowDifferenceIndex removedBlock 3 1

/-- The paper identity `|H3| = |r(3)| + |r(1) \ r(3)|`. -/
theorem card_threeWiseRemovedIndex_eq_third_add_firstNotThird {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (removedBlock : Fin 4 → Submodule K E) :
    Fintype.card (ThreeWiseRemovedBasisIndex removedBlock) =
      Fintype.card (ThreeWisePresentIndex removedBlock 2) +
        Fintype.card (FirstNotThirdRemovedIndex removedBlock) := by
  rw [card_threeWiseRowDifferenceIndex removedBlock (present := 0) (absent := 2) (by decide)]
  exact card_threeWiseRemovedIndex_eq_present_add_omitted removedBlock 2

/-- The paper identity `|H3| = |r(2)| + |r(4) \ r(2)|`. -/
theorem card_threeWiseRemovedIndex_eq_second_add_fourthNotSecond {K E : Type*}
    [DivisionRing K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    (removedBlock : Fin 4 → Submodule K E) :
    Fintype.card (ThreeWiseRemovedBasisIndex removedBlock) =
      Fintype.card (ThreeWisePresentIndex removedBlock 1) +
        Fintype.card (FourthNotSecondRemovedIndex removedBlock) := by
  rw [card_threeWiseRowDifferenceIndex removedBlock (present := 3) (absent := 1) (by decide)]
  exact card_threeWiseRemovedIndex_eq_present_add_omitted removedBlock 1

end Grassmann.Pseudorandom.NormalForm
