import Grassmann.Pseudorandom.NormalForm.ThreewiseFinrank

/-!
# Generated-coordinate factor rowspaces

Definitions and basic quotient facts for §5.1–5.2 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006). For a four-tuple `A` of
full-row-rank maps, the *generated coordinates* are those of `F2^d`, `d = fourRowSpaceDim A`
the dimension of the span of the four row spaces, and the *generated factor rowspaces* are the
row spaces of the factor maps `fourRowSpaceFactorMap A s` there.

The file defines these rowspaces, the four-wise intersection and the quotient by it, the
first-three intersection and the quotient by it, the Section 5.2 form-(18) pair-core with its
interactive cores and tails, and the §5.1 three-wise blocks. It proves that the quotients have
trivial four-wise (respectively first-three) intersection, still span the whole quotient space,
and have the expected ambient dimensions.
-/

namespace Grassmann.Pseudorandom


open FullRowRankMap
open Module Boolean

noncomputable section

/-- The rowspace of the `s`-th generated-coordinate factor map. -/
def NormalForm.Assembly.generatedFactorRowSpace {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    Submodule F2 (Fin (fourRowSpaceDim A) → F2) :=
  (fourRowSpaceFactorMap A s).rowSpace

/-- The common four-wise intersection block in generated coordinates. -/
def NormalForm.Assembly.generatedFactorFourwiseIntersection {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Submodule F2 (Fin (fourRowSpaceDim A) → F2) :=
  (((NormalForm.Assembly.generatedFactorRowSpace A 0 ⊓
      NormalForm.Assembly.generatedFactorRowSpace A 1) ⊓
    NormalForm.Assembly.generatedFactorRowSpace A 2) ⊓
      NormalForm.Assembly.generatedFactorRowSpace A 3)

/-- The generated-factor rowspace after quotienting by the common four-wise block. -/
def NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    Submodule F2
      ((Fin (fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) :=
  (NormalForm.Assembly.generatedFactorRowSpace A s).map
    (NormalForm.Assembly.generatedFactorFourwiseIntersection A).mkQ

/-- The first-three triple intersection after quotienting by the common four-wise block. -/
def NormalForm.Assembly.generatedFactorFirstThreeIntersection {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Submodule F2
      ((Fin (fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) :=
  (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0 ⊓
      NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1) ⊓
    NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2

/--
The generated-factor rowspace after quotienting first by the common four-wise
block and then by the first-three triple intersection.
-/
def NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) (s : Fin 4) :
    Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A) :=
  (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A s).map
    (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ

/-- The Section 5.2 pair-core `C = M₃ ∩ (M₁ ⊔ M₂)` after Section 5.1 quotients. -/
def NormalForm.Assembly.generatedFactorFirstThreeForm18Core {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A) :=
  NormalForm.FirstThree.thirdRowInPairSpan
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)

/-- The first-row interactive core in the generated Section 5.2 form-(18) quotient. -/
def NormalForm.Assembly.generatedFactorFirstThreeForm18FirstCore {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A) :=
  NormalForm.FirstThree.firstInteractiveCore
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
    (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)

/-- The second-row interactive core in the generated Section 5.2 form-(18) quotient. -/
def NormalForm.Assembly.generatedFactorFirstThreeForm18SecondCore {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A) :=
  NormalForm.FirstThree.secondInteractiveCore
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
    (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)

/-- The generated Section 5.2 first-row `y` tail complement. -/
def NormalForm.Assembly.generatedFactorFirstThreeForm18FirstTail {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A) :=
  NormalForm.FirstThree.firstTailComplement
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
    (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)

/-- The generated Section 5.2 second-row `z` tail complement. -/
def NormalForm.Assembly.generatedFactorFirstThreeForm18SecondTail {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Submodule F2
      (((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A) :=
  NormalForm.FirstThree.secondTailComplement
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
    (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)

/-- The generated quotient block common to rows `1,2,3`, hence omitted from row `0`. -/
def NormalForm.Assembly.generatedFactorThreewiseBlock0 {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Submodule F2
      ((Fin (fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) :=
  NormalForm.Assembly.threewiseBlock0
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1)
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2)
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3)

/-- The generated quotient block common to rows `0,2,3`, hence omitted from row `1`. -/
def NormalForm.Assembly.generatedFactorThreewiseBlock1 {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Submodule F2
      ((Fin (fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) :=
  NormalForm.Assembly.threewiseBlock1
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0)
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2)
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3)

/-- The generated quotient block common to rows `0,1,3`, hence omitted from row `2`. -/
def NormalForm.Assembly.generatedFactorThreewiseBlock2 {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Submodule F2
      ((Fin (fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) :=
  NormalForm.Assembly.threewiseBlock2
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0)
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1)
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3)

/-- The generated quotient block common to rows `0,1,2`, hence omitted from row `3`. -/
def NormalForm.Assembly.generatedFactorThreewiseBlock3 {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Submodule F2
      ((Fin (fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) :=
  NormalForm.Assembly.threewiseBlock3
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0)
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1)
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2)

/-- The total three-wise removed subspace for generated-factor quotient rowspaces. -/
def NormalForm.Assembly.generatedFactorThreewiseRemovedSup {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Submodule F2
      ((Fin (fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) :=
  NormalForm.Assembly.threewiseRemovedSup
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0)
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1)
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2)
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3)

/-- The generated three-wise removed blocks lying in quotient row `0`. -/
def NormalForm.Assembly.generatedFactorThreewiseRow0Part {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Submodule F2
      ((Fin (fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) :=
  NormalForm.Assembly.threewiseRow0Part
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0)
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1)
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2)
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3)

/-- The generated three-wise removed blocks lying in quotient row `1`. -/
def NormalForm.Assembly.generatedFactorThreewiseRow1Part {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Submodule F2
      ((Fin (fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) :=
  NormalForm.Assembly.threewiseRow1Part
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0)
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1)
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2)
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3)

/-- The generated three-wise removed blocks lying in quotient row `2`. -/
def NormalForm.Assembly.generatedFactorThreewiseRow2Part {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Submodule F2
      ((Fin (fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) :=
  NormalForm.Assembly.threewiseRow2Part
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0)
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1)
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2)
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3)

/-- The generated three-wise removed blocks lying in quotient row `3`. -/
def NormalForm.Assembly.generatedFactorThreewiseRow3Part {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Submodule F2
      ((Fin (fourRowSpaceDim A) → F2) ⧸
        NormalForm.Assembly.generatedFactorFourwiseIntersection A) :=
  NormalForm.Assembly.threewiseRow3Part
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0)
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1)
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2)
    (NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3)

/-- The generated-factor quotient rowspaces have trivial four-wise intersection. -/
theorem NormalForm.Assembly.generatedFactor_fourwiseQuotient_fourfold_eq_bot {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    (((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0 ⊓
        NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1) ⊓
      NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2) ⊓
        NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3 = ⊥) := by
  have h :=
    submodule_fourfold_map_mkQ_inf_eq_bot
      (NormalForm.Assembly.generatedFactorRowSpace A 0)
      (NormalForm.Assembly.generatedFactorRowSpace A 1)
      (NormalForm.Assembly.generatedFactorRowSpace A 2)
      (NormalForm.Assembly.generatedFactorRowSpace A 3)
  dsimp [NormalForm.Assembly.generatedFactorFourwiseIntersection,
    NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace] at h
  exact h

/--
The generated-factor rowspaces still span the full quotient ambient after
removing the common four-wise intersection.
-/
theorem NormalForm.Assembly.generatedFactor_fourwiseQuotient_sup_eq_top {i l : ℕ}
    (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    (((NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1) ⊔
        NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2) ⊔
      NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3) = ⊤ := by
  have htop : (((NormalForm.Assembly.generatedFactorRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorRowSpace A 1) ⊔
        NormalForm.Assembly.generatedFactorRowSpace A 2) ⊔
      NormalForm.Assembly.generatedFactorRowSpace A 3) = ⊤ := by
    simpa [FullRowRankMap.fourRowSpaceSpan, NormalForm.Assembly.generatedFactorRowSpace] using
      FullRowRankMap.fourRowSpaceSpan_factorMap_eq_top A
  simpa [NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace] using
    submodule_four_sup_map_mkQ_eq_top_of_sup_eq_top
      (N := NormalForm.Assembly.generatedFactorFourwiseIntersection A) htop

/--
Ambient dimension after quotienting by the common generated-coordinate
four-wise intersection.
-/
theorem NormalForm.Assembly.generatedFactor_fourwiseQuotient_ambient_finrank_add_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Module.finrank F2
        ((Fin (fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) +
      Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
        fourRowSpaceDim A := by
  simpa using
    submodule_quotient_finrank_add_finrank_eq
      (N := NormalForm.Assembly.generatedFactorFourwiseIntersection A)

/--
§5.1 in generated coordinates: after quotienting by the first-three intersection, the first
three quotient rowspaces have trivial triple intersection, and the quotient map is injective on
the fourth row (taken modulo the four-wise intersection).
-/
theorem
    NormalForm.Assembly.firstThreeQuotient_coreTail
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊓
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1 ⊓
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2 =
      ⊥ ∧
      Function.Injective
        (fun x : NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3 =>
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A).mkQ (x : _)) := by
  have hfour := NormalForm.Assembly.generatedFactor_fourwiseQuotient_fourfold_eq_bot A
  have h :=
    NormalForm.TripleQuotient.tripleIntersectionQuotient_coreTail_hypotheses_with_fourth_injective
      (K := F2)
      (A := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 0)
      (B := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 1)
      (M3 := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 2)
      (D := NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3)
      hfour
  constructor
  · exact h.1
  · change Function.Injective
      fun x : NormalForm.Assembly.generatedFactorFourwiseQuotientRowSpace A 3 =>
        Submodule.Quotient.mk
          (x : ((Fin (fourRowSpaceDim A) → F2) ⧸
            NormalForm.Assembly.generatedFactorFourwiseIntersection A))
    exact h.2

/--
The generated-factor rowspaces still span the full quotient ambient after
quotienting the first three rows by their triple intersection.
-/
theorem NormalForm.Assembly.generatedFactor_firstThreeTripleQuotient_sup_eq_top
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    (((NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) ⊔
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 3) = ⊤ := by
  simpa [NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace] using
    submodule_four_sup_map_mkQ_eq_top_of_sup_eq_top
      (N := NormalForm.Assembly.generatedFactorFirstThreeIntersection A)
      (NormalForm.Assembly.generatedFactor_fourwiseQuotient_sup_eq_top A)

/--
Ambient dimension after quotienting by the common four-wise intersection and
then by the first-three triple intersection.
-/
theorem
    NormalForm.Assembly.firstThreeQuotient_finrank_add
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    Module.finrank F2
          (((Fin (fourRowSpaceDim A) → F2) ⧸
              NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
            NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
        Module.finrank F2 (NormalForm.Assembly.generatedFactorFirstThreeIntersection A) +
      Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A) =
        fourRowSpaceDim A := by
  have hfirst :=
    submodule_quotient_finrank_add_finrank_eq
      (N := NormalForm.Assembly.generatedFactorFirstThreeIntersection A)
  have hfour :=
    NormalForm.Assembly.generatedFactor_fourwiseQuotient_ambient_finrank_add_eq A
  omega

/-- The first three generated quotient rowspaces have trivial triple intersection. -/
theorem NormalForm.Assembly.generatedFactor_firstThreeTripleQuotient_triple_eq_bot
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊓
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1 ⊓
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2 =
      ⊥ :=
  (NormalForm.Assembly.firstThreeQuotient_coreTail A).1

/-- The generated Section 5.2 pair-core lies in the span of the first two rows. -/
theorem NormalForm.Assembly.generatedFactor_firstThreeForm18Core_le_pairSpan
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ≤
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1 := by
  simpa [NormalForm.Assembly.generatedFactorFirstThreeForm18Core] using
    NormalForm.FirstThree.thirdRowInPairSpan_le_pairSpan
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)

/-- The generated Section 5.2 pair-core has trivial triple intersection with rows 0 and 1. -/
theorem NormalForm.Assembly.generatedFactor_firstThreeForm18Core_inf_eq_bot
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊓
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1 ⊓
        NormalForm.Assembly.generatedFactorFirstThreeForm18Core A =
      ⊥ := by
  simpa [NormalForm.Assembly.generatedFactorFirstThreeForm18Core] using
    NormalForm.FirstThree.pair_thirdRowInPairSpan_inf_eq_bot
      (NormalForm.Assembly.generatedFactor_firstThreeTripleQuotient_triple_eq_bot A)


end

end Grassmann.Pseudorandom
