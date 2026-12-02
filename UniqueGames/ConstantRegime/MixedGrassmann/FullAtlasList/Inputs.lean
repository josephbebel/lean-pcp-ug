import UniqueGames.ConstantRegime.MixedGrassmann.FullAtlasList.Cover

/-!
# Per-vertex cover-style input constructors for auxiliary full-atlas lists

Given decoded auxiliary candidate lists and explicit cover-style inter/fiber agreement
inequalities at each vertex, this file constructs `AuxiliaryFullAtlasPerVertexListInputs`.

Ordinary existential pair-list compatibility does not imply
cover-style agreement: a list can contain one compatible candidate and one spurious candidate.
Deriving cover agreement therefore needs either a cover-style local decoder or a
core/pruning theorem that removes unsupported candidates while controlling projection mass.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannAuxiliaryFullAtlasListInputs :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannAuxiliaryFullAtlasListInputs : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

/--
Build per-vertex cover-style full-atlas inputs from explicit vertexwise agreement inequalities.

This is the explicit-input interface: it does not try to derive cover-style
agreement from ordinary existential pair-list compatibility.
-/
def auxiliaryFullAtlasPerVertexListInputs_of_coverAgreements
    {Labeling : Type*} {K τP : ℝ}
    {leftConsistencyValue rightConsistencyValue projectionValue : Labeling → ℝ}
    {Split :
      (mixedGrassmannUGChosenWeights K
        leftConsistencyValue rightConsistencyValue projectionValue).ConsistencySplit}
    {ℓ : Labeling}
    (input : AuxiliaryFullAtlasListDecodedInput (G := G) (r := r) (K := K) (τP := τP)
      leftConsistencyValue rightConsistencyValue projectionValue Split ℓ)
    (ξL ζL : G.U → ℝ)
    (ξR ζR : G.V → ℝ)
    (hleftInter :
      ∀ u,
        1 - ξL u ≤
          fullAtlasListInterCoverAgreement
            (leftAuxiliaryFullAtlasListDecoded (G := G) (r := r) input.lists u))
    (hleftFiber :
      ∀ u,
        1 - ζL u ≤
          fullAtlasListFiberCoverAgreement
            (leftAuxiliaryFullAtlasListDecoded (G := G) (r := r) input.lists u))
    (hrightInter :
      ∀ v,
        1 - ξR v ≤
          fullAtlasListInterCoverAgreement
            (rightAuxiliaryFullAtlasListDecoded (G := G) (r := r) input.lists v))
    (hrightFiber :
      ∀ v,
        1 - ζR v ≤
          fullAtlasListFiberCoverAgreement
            (rightAuxiliaryFullAtlasListDecoded (G := G) (r := r) input.lists v)) :
    AuxiliaryFullAtlasPerVertexListInputs G r input.M input.lists where
  leftInput := fun u =>
    { candidates := input.leftFullAtlasPatchCandidateLists u
      ξ := ξL u
      ζ := ζL u
      inter_cover_agreement := hleftInter u
      fiber_cover_agreement := hleftFiber u }
  rightInput := fun v =>
    { candidates := input.rightFullAtlasPatchCandidateLists v
      ξ := ξR v
      ζ := ζR v
      inter_cover_agreement := hrightInter v
      fiber_cover_agreement := hrightFiber v }
  leftInput_lists := by
    intro u
    rfl
  rightInput_lists := by
    intro v
    rfl

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
