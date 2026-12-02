import Grassmann.Pseudorandom.Eq29.Renaming.Construction

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

/-!
# The matched-copies factor of the eq. (29) renaming on `A`, `Y`, `Z` variables

The eq. (29) ambient renaming `Eq29.AmbientRenaming.eq29AmbientRenamingOfSplitsWithRouting`
of Khot–Minzer–Safra (§5.5) begins with the matched-copies equivalence
`NormalForm.BlockCount.matchedAYZCopies_withIntersections`. This file computes that factor on
the form-(18) variables that `NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv`
classifies as `A₁`–`A₄`, `Y₁, Y₂, Y₅, Y₆` or `Z₁, Z₃, Z₅` (each goes to its slot of
`CleanKAYZCopiesIndex`) and as `Z₇` (which goes to the residual `Z`-tail).
`blockRenamingComposite_tail_ayz` computes the remaining factors on an `A,Y,Z` copy value.
Combined, they give the element-wise routing proved in
`Grassmann.Pseudorandom.Eq29.Renaming.ARouting`, `YRouting` and `ZRouting`.

## Implementation notes

Each of the twelve `matchedAYZ_apply_*` lemmas raises `maxHeartbeats` to 2000000: at the
default, the `isDefEq` check that matches the fully instantiated `namedBlockEquiv` composite (a
nested `Sum`/`Equiv.sumCongr` term) against the target slot times out. -/

set_option maxHeartbeats 2000000 in
/-- `matchedAYZCopies_withIntersections` sends an `A₁`-classified form-(18) variable to its
`A₁` copy slot `Sum.inr (cleanKAYZ_A1Index …)`. -/
theorem Eq29.AmbientRenaming.matchedAYZ_apply_A1
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (m :
      NormalForm.BlockBridge.MatchedPartition
        (Module.Basis.ofVectorSpaceIndex F2 U)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    (a : Fin m.toSigma.sigma1)
    (hx :
      NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
          m.toSigma m.toPhi m.toPsi x =
        Sum.inl (Sum.inl (Sum.inl (Sum.inl a)))) :
    NormalForm.BlockCount.matchedAYZCopies_withIntersections
        (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
        (cleanKAYZMatchedSourceToCopiesEquiv m.toSigma.sigma1 m.toSigma.sigma2
          m.toSigma.sigma3 m.toSigma.sigma4 m.toPhi.phi5 m.toPhi.phi6)
        (Sum.inl (Sum.inl x) :
          (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) =
      Sum.inr (cleanKAYZ_A1Index (sigma2 := m.toSigma.sigma2) (sigma3 := m.toSigma.sigma3)
        (sigma4 := m.toSigma.sigma4) (phi5 := m.toPhi.phi5) (phi6 := m.toPhi.phi6) a) := by
  rw [matchedAYZCopies_apply_A1
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
      x a hx]

set_option maxHeartbeats 2000000 in
/-- `matchedAYZCopies_withIntersections` sends an `A₂`-classified form-(18) variable to its
`A₂` copy slot `Sum.inr (cleanKAYZ_A2Index …)`. -/
theorem Eq29.AmbientRenaming.matchedAYZ_apply_A2
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (m :
      NormalForm.BlockBridge.MatchedPartition
        (Module.Basis.ofVectorSpaceIndex F2 U)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    (a : Fin m.toSigma.sigma2)
    (hx :
      NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
          m.toSigma m.toPhi m.toPsi x =
        Sum.inl (Sum.inl (Sum.inl (Sum.inr a)))) :
    NormalForm.BlockCount.matchedAYZCopies_withIntersections
        (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
        (cleanKAYZMatchedSourceToCopiesEquiv m.toSigma.sigma1 m.toSigma.sigma2
          m.toSigma.sigma3 m.toSigma.sigma4 m.toPhi.phi5 m.toPhi.phi6)
        (Sum.inl (Sum.inl x) :
          (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) =
      Sum.inr (cleanKAYZ_A2Index (sigma1 := m.toSigma.sigma1) (sigma3 := m.toSigma.sigma3)
        (sigma4 := m.toSigma.sigma4) (phi5 := m.toPhi.phi5) (phi6 := m.toPhi.phi6) a) := by
  rw [matchedAYZCopies_apply_A2
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
      x a hx]

set_option maxHeartbeats 2000000 in
/-- `matchedAYZCopies_withIntersections` sends an `A₃`-classified form-(18) variable to its
`A₃` copy slot `Sum.inr (cleanKAYZ_A3Index …)`. -/
theorem Eq29.AmbientRenaming.matchedAYZ_apply_A3
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (m :
      NormalForm.BlockBridge.MatchedPartition
        (Module.Basis.ofVectorSpaceIndex F2 U)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    (a : Fin m.toSigma.sigma3)
    (hx :
      NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
          m.toSigma m.toPhi m.toPsi x =
        Sum.inl (Sum.inl (Sum.inr a))) :
    NormalForm.BlockCount.matchedAYZCopies_withIntersections
        (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
        (cleanKAYZMatchedSourceToCopiesEquiv m.toSigma.sigma1 m.toSigma.sigma2
          m.toSigma.sigma3 m.toSigma.sigma4 m.toPhi.phi5 m.toPhi.phi6)
        (Sum.inl (Sum.inl x) :
          (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) =
      Sum.inr (cleanKAYZ_A3Index (sigma1 := m.toSigma.sigma1) (sigma2 := m.toSigma.sigma2)
        (sigma4 := m.toSigma.sigma4) (phi5 := m.toPhi.phi5) (phi6 := m.toPhi.phi6) a) := by
  rw [matchedAYZCopies_apply_A3
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
      x a hx]

set_option maxHeartbeats 2000000 in
/-- `matchedAYZCopies_withIntersections` sends an `A₄`-classified form-(18) variable to its
`A₄` copy slot `Sum.inr (cleanKAYZ_A4Index …)`. -/
theorem Eq29.AmbientRenaming.matchedAYZ_apply_A4
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (m :
      NormalForm.BlockBridge.MatchedPartition
        (Module.Basis.ofVectorSpaceIndex F2 U)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    (a : Fin m.toSigma.sigma4)
    (hx :
      NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
          m.toSigma m.toPhi m.toPsi x =
        Sum.inl (Sum.inr a)) :
    NormalForm.BlockCount.matchedAYZCopies_withIntersections
        (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
        (cleanKAYZMatchedSourceToCopiesEquiv m.toSigma.sigma1 m.toSigma.sigma2
          m.toSigma.sigma3 m.toSigma.sigma4 m.toPhi.phi5 m.toPhi.phi6)
        (Sum.inl (Sum.inl x) :
          (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) =
      Sum.inr (cleanKAYZ_A4Index (sigma1 := m.toSigma.sigma1) (sigma2 := m.toSigma.sigma2)
        (sigma3 := m.toSigma.sigma3) (phi5 := m.toPhi.phi5) (phi6 := m.toPhi.phi6) a) := by
  rw [matchedAYZCopies_apply_A4
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
      x a hx]

set_option maxHeartbeats 2000000 in
/-- `matchedAYZCopies_withIntersections` sends a `Y₁`-classified form-(18) variable to its
`Y₁` copy slot `Sum.inr (cleanKAYZ_Y1Index …)`. -/
theorem Eq29.AmbientRenaming.matchedAYZ_apply_Y1
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (m :
      NormalForm.BlockBridge.MatchedPartition
        (Module.Basis.ofVectorSpaceIndex F2 U)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    (y : Fin m.toSigma.sigma1)
    (hx :
      NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
          m.toSigma m.toPhi m.toPsi x =
        Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl y)))))) :
    NormalForm.BlockCount.matchedAYZCopies_withIntersections
        (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
        (cleanKAYZMatchedSourceToCopiesEquiv m.toSigma.sigma1 m.toSigma.sigma2
          m.toSigma.sigma3 m.toSigma.sigma4 m.toPhi.phi5 m.toPhi.phi6)
        (Sum.inl (Sum.inl x) :
          (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) =
      Sum.inr (cleanKAYZ_Y1Index (sigma2 := m.toSigma.sigma2) (sigma3 := m.toSigma.sigma3)
        (sigma4 := m.toSigma.sigma4) (phi5 := m.toPhi.phi5) (phi6 := m.toPhi.phi6) y) := by
  rw [matchedAYZCopies_apply_Y1
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
      x y hx]

set_option maxHeartbeats 2000000 in
/-- `matchedAYZCopies_withIntersections` sends a `Y₂`-classified form-(18) variable to its
`Y₂` copy slot `Sum.inr (cleanKAYZ_Y2Index …)`. -/
theorem Eq29.AmbientRenaming.matchedAYZ_apply_Y2
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (m :
      NormalForm.BlockBridge.MatchedPartition
        (Module.Basis.ofVectorSpaceIndex F2 U)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    (y : Fin m.toSigma.sigma2)
    (hx :
      NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
          m.toSigma m.toPhi m.toPsi x =
        Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr y)))))) :
    NormalForm.BlockCount.matchedAYZCopies_withIntersections
        (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
        (cleanKAYZMatchedSourceToCopiesEquiv m.toSigma.sigma1 m.toSigma.sigma2
          m.toSigma.sigma3 m.toSigma.sigma4 m.toPhi.phi5 m.toPhi.phi6)
        (Sum.inl (Sum.inl x) :
          (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) =
      Sum.inr (cleanKAYZ_Y2Index (sigma1 := m.toSigma.sigma1) (sigma3 := m.toSigma.sigma3)
        (sigma4 := m.toSigma.sigma4) (phi5 := m.toPhi.phi5) (phi6 := m.toPhi.phi6) y) := by
  rw [matchedAYZCopies_apply_Y2
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
      x y hx]

set_option maxHeartbeats 2000000 in
/-- `matchedAYZCopies_withIntersections` sends a `Y₅`-classified form-(18) variable to its
`Y₅` copy slot `Sum.inr (cleanKAYZ_Y5Index …)`. -/
theorem Eq29.AmbientRenaming.matchedAYZ_apply_Y5
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (m :
      NormalForm.BlockBridge.MatchedPartition
        (Module.Basis.ofVectorSpaceIndex F2 U)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    (y : Fin m.toPhi.phi5)
    (hx :
      NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
          m.toSigma m.toPhi m.toPsi x =
        Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr y))))) :
    NormalForm.BlockCount.matchedAYZCopies_withIntersections
        (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
        (cleanKAYZMatchedSourceToCopiesEquiv m.toSigma.sigma1 m.toSigma.sigma2
          m.toSigma.sigma3 m.toSigma.sigma4 m.toPhi.phi5 m.toPhi.phi6)
        (Sum.inl (Sum.inl x) :
          (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) =
      Sum.inr (cleanKAYZ_Y5Index (sigma1 := m.toSigma.sigma1) (sigma2 := m.toSigma.sigma2)
        (sigma3 := m.toSigma.sigma3) (sigma4 := m.toSigma.sigma4) (phi6 := m.toPhi.phi6) y) := by
  rw [matchedAYZCopies_apply_Y5
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
      x y hx]

set_option maxHeartbeats 2000000 in
/-- `matchedAYZCopies_withIntersections` sends a `Y₆`-classified form-(18) variable to its
`Y₆` copy slot `Sum.inr (cleanKAYZ_Y6Index …)`. -/
theorem Eq29.AmbientRenaming.matchedAYZ_apply_Y6
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (m :
      NormalForm.BlockBridge.MatchedPartition
        (Module.Basis.ofVectorSpaceIndex F2 U)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    (y : Fin m.toPhi.phi6)
    (hx :
      NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
          m.toSigma m.toPhi m.toPsi x =
        Sum.inr (Sum.inr (Sum.inl (Sum.inr y)))) :
    NormalForm.BlockCount.matchedAYZCopies_withIntersections
        (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
        (cleanKAYZMatchedSourceToCopiesEquiv m.toSigma.sigma1 m.toSigma.sigma2
          m.toSigma.sigma3 m.toSigma.sigma4 m.toPhi.phi5 m.toPhi.phi6)
        (Sum.inl (Sum.inl x) :
          (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) =
      Sum.inr (cleanKAYZ_Y6Index (sigma1 := m.toSigma.sigma1) (sigma2 := m.toSigma.sigma2)
        (sigma3 := m.toSigma.sigma3) (sigma4 := m.toSigma.sigma4) (phi5 := m.toPhi.phi5) y) := by
  rw [matchedAYZCopies_apply_Y6
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
      x y hx]

set_option maxHeartbeats 2000000 in
/-- `matchedAYZCopies_withIntersections` sends a `Z₁`-classified form-(18) variable to its
`Z₁` copy slot `Sum.inr (cleanKAYZ_Z1Index …)`. -/
theorem Eq29.AmbientRenaming.matchedAYZ_apply_Z1
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (m :
      NormalForm.BlockBridge.MatchedPartition
        (Module.Basis.ofVectorSpaceIndex F2 U)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    (z : Fin m.toSigma.sigma1)
    (hx :
      NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
          m.toSigma m.toPhi m.toPsi x =
        Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl z)))))) :
    NormalForm.BlockCount.matchedAYZCopies_withIntersections
        (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
        (cleanKAYZMatchedSourceToCopiesEquiv m.toSigma.sigma1 m.toSigma.sigma2
          m.toSigma.sigma3 m.toSigma.sigma4 m.toPhi.phi5 m.toPhi.phi6)
        (Sum.inl (Sum.inl x) :
          (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) =
      Sum.inr (cleanKAYZ_Z1Index (sigma2 := m.toSigma.sigma2) (sigma3 := m.toSigma.sigma3)
        (sigma4 := m.toSigma.sigma4) (phi5 := m.toPhi.phi5) (phi6 := m.toPhi.phi6) z) := by
  rw [matchedAYZCopies_apply_Z1
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
      x z hx]

set_option maxHeartbeats 2000000 in
/-- `matchedAYZCopies_withIntersections` sends a `Z₃`-classified form-(18) variable to its
`Z₃` copy slot `Sum.inr (cleanKAYZ_Z3Index …)`. -/
theorem Eq29.AmbientRenaming.matchedAYZ_apply_Z3
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (m :
      NormalForm.BlockBridge.MatchedPartition
        (Module.Basis.ofVectorSpaceIndex F2 U)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    (z : Fin m.toSigma.sigma3)
    (hx :
      NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
          m.toSigma m.toPhi m.toPsi x =
        Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr z)))))) :
    NormalForm.BlockCount.matchedAYZCopies_withIntersections
        (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
        (cleanKAYZMatchedSourceToCopiesEquiv m.toSigma.sigma1 m.toSigma.sigma2
          m.toSigma.sigma3 m.toSigma.sigma4 m.toPhi.phi5 m.toPhi.phi6)
        (Sum.inl (Sum.inl x) :
          (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) =
      Sum.inr (cleanKAYZ_Z3Index (sigma1 := m.toSigma.sigma1) (sigma2 := m.toSigma.sigma2)
        (sigma4 := m.toSigma.sigma4) (phi5 := m.toPhi.phi5) (phi6 := m.toPhi.phi6) z) := by
  rw [matchedAYZCopies_apply_Z3
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
      x z hx]

set_option maxHeartbeats 2000000 in
/-- `matchedAYZCopies_withIntersections` sends a `Z₅`-classified form-(18) variable to its
`Z₅` copy slot `Sum.inr (cleanKAYZ_Z5Index …)`. -/
theorem Eq29.AmbientRenaming.matchedAYZ_apply_Z5
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (m :
      NormalForm.BlockBridge.MatchedPartition
        (Module.Basis.ofVectorSpaceIndex F2 U)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    (z : Fin m.toPhi.phi5)
    (hx :
      NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
          m.toSigma m.toPhi m.toPsi x =
        Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr z))))) :
    NormalForm.BlockCount.matchedAYZCopies_withIntersections
        (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
        (cleanKAYZMatchedSourceToCopiesEquiv m.toSigma.sigma1 m.toSigma.sigma2
          m.toSigma.sigma3 m.toSigma.sigma4 m.toPhi.phi5 m.toPhi.phi6)
        (Sum.inl (Sum.inl x) :
          (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) =
      Sum.inr (cleanKAYZ_Z5Index (sigma1 := m.toSigma.sigma1) (sigma2 := m.toSigma.sigma2)
        (sigma3 := m.toSigma.sigma3) (sigma4 := m.toSigma.sigma4) (phi6 := m.toPhi.phi6) z) := by
  rw [matchedAYZCopies_apply_Z5
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
      x z hx]

set_option maxHeartbeats 2000000 in
/-- `matchedAYZCopies_withIntersections` sends a `Z₇`-classified form-(18) variable to the residual
`Z`-tail slot `Sum.inl (Sum.inl (Sum.inr z))`. -/
theorem Eq29.AmbientRenaming.matchedAYZ_apply_Z7
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (m :
      NormalForm.BlockBridge.MatchedPartition
        (Module.Basis.ofVectorSpaceIndex F2 U)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U)
    (z : Fin m.n7)
    (hx :
      NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U
          m.toSigma m.toPhi m.toPsi x =
        Sum.inr (Sum.inr (Sum.inr (Sum.inr z)))) :
    NormalForm.BlockCount.matchedAYZCopies_withIntersections
        (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
        (cleanKAYZMatchedSourceToCopiesEquiv m.toSigma.sigma1 m.toSigma.sigma2
          m.toSigma.sigma3 m.toSigma.sigma4 m.toPhi.phi5 m.toPhi.phi6)
        (Sum.inl (Sum.inl x) :
          (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) =
      Sum.inl (Sum.inl (Sum.inr z)) := by
  rw [matchedAYZCopies_withIntersections_apply_Z7block
      (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi m.toPsi)
      (cleanKAYZMatchedSourceToCopiesEquiv m.toSigma.sigma1 m.toSigma.sigma2
        m.toSigma.sigma3 m.toSigma.sigma4 m.toPhi.phi5 m.toPhi.phi6)
      x z hx]
  rfl

/-- **Tail of the eq. (29) renaming composite on `A,Y,Z` copies.**
Once the matched-copies factor has produced an `A,Y,Z` copy value `Sum.inr a`, the
remaining factors (`sumCongr eres refl`, then `staticPqAyzSwap`, then
`cleanKAmbientCopiesToSplitEquiv` and `replicatedEquiv.symm`) send it to the
`Sum.inr (Sum.inl a)` slot of `CleanKAmbientSplitIndex`.

The residual source type `SI` is abstract because the concrete composite type-checks only at
`default` transparency (the matched-partition identities between the `phi`/`psi` and `sigma`
counts do not reduce at `instances` transparency, which blocks a direct `rw`); the lemma is
applied in term mode. -/
theorem Eq29.AmbientRenaming.blockRenamingComposite_tail_ayz
    {SI : Type*}
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (eres : SI ≃ (CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2
        gamma gammaBar w psi7b ⊕ CleanKPQCopiesIndex psi7a d0Right delta1))
    (t : SI ⊕ CleanKAYZCopiesIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6)
    (a : CleanKAYZCopiesIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6)
    (ht : t = Sum.inr a) :
    (NormalForm.BlockCount.cleanKAmbientSplitIndex_replicatedEquiv g rRows v deltaTail omega1
        omega2 gamma gammaBar w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
        d0Right delta1).symm
      (cleanKAmbientCopiesToSplitEquiv g rRows v deltaTail omega1 omega2 gamma gammaBar
        w psi7b sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1
        (Eq29.staticPqAyzSwap _ _ _
          ((Equiv.sumCongr eres
              (Equiv.refl (CleanKAYZCopiesIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6)))
            t))) =
      Sum.inr (Sum.inl a) := by
  subst ht
  rw [Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply,
    Eq29.staticPqAyzSwap_apply_ayz, Eq29.copiesSplitTail_ayz]


end

end Grassmann.Pseudorandom
