import Grassmann.Pseudorandom.NormalForm.Blocks.Count

/-!
# Block counts of the §5.2 normal form

Named cardinalities of the §5.2 blocks of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006): the core intersection, the pure-left and
pure-right blocks, and the first, second and third core form-(18) indices. The file identifies
them with cardinalities of basis indices and proves the additive decompositions of the core
counts used when the ambient blocks are regrouped in §5.5.
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean

noncomputable section

/-- If `Vblk` is equivalent to the block index `core ⊕ (mixedL ⊕ pureL) ⊕ mixedR ⊕ pureR`,
its cardinality is the sum of the five block cardinalities. It is stated for arbitrary finite
block index types so that `Fintype.card_congr` elaborates in a small context rather than
inside the §5.5 regrouping theorem. -/
theorem NormalForm.BlockCounts.vblk_card_fiveBlock
    {V I0 I1 I2 I3 I4 : Type*} [Fintype V]
    [Fintype I0] [Fintype I1] [Fintype I2] [Fintype I3] [Fintype I4]
    (e : V ≃ I0 ⊕ (I1 ⊕ I2) ⊕ I3 ⊕ I4) :
    Fintype.card V =
      Fintype.card I0 + (Fintype.card I1 + Fintype.card I2) +
        (Fintype.card I3 + Fintype.card I4) := by
  rw [Fintype.card_congr e]
  simp only [Fintype.card_sum]
  ring

/-- The dimension of the first-three intersection block, used as the static row count in
eq. (29). -/
abbrev NormalForm.BlockCounts.firstThreeIntersectionCount
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : ℕ :=
  Module.finrank F2 (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)

/-- The dimension of the fourwise intersection block, the static count of the ambient space. -/
abbrev NormalForm.BlockCounts.fourwiseIntersectionCount
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : ℕ :=
  Module.finrank F2 (NormalForm.Assembly.generatedFactorFourwiseIntersection A)

/-- The §5.2 core-intersection count: the cardinality of a basis index of the intersection
of the first and second interactive cores. -/
def NormalForm.BlockCounts.coreIntersectionCount
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : ℕ :=
  Nat.card
    (Module.Basis.ofVectorSpaceIndex F2
      ↥(Grassmann.Pseudorandom.NormalForm.FirstThree.firstInteractiveCore
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) ⊓
      Grassmann.Pseudorandom.NormalForm.FirstThree.secondInteractiveCore
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)))

/-- The §5.2 pure-left count: the cardinality of a basis index of the pure-left coordinate
block of the quotient by the intersection of the two interactive cores. -/
def NormalForm.BlockCounts.pureLeftCount
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : ℕ :=
  Nat.card
    (Module.Basis.ofVectorSpaceIndex F2
      ↥(productPureLeftCoord
        (quotientByInfThirdPairCoordinates
          (Grassmann.Pseudorandom.NormalForm.FirstThree.firstInteractiveCore
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
            (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))
          (Grassmann.Pseudorandom.NormalForm.FirstThree.secondInteractiveCore
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
            (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))
          (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))))

/-- The §5.2 pure-right count: the cardinality of a basis index of the pure-right coordinate
block of the quotient by the intersection of the two interactive cores. -/
def NormalForm.BlockCounts.pureRightCount
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : ℕ :=
  Nat.card
    (Module.Basis.ofVectorSpaceIndex F2
      ↥(productPureRightCoord
        (quotientByInfThirdPairCoordinates
          (Grassmann.Pseudorandom.NormalForm.FirstThree.firstInteractiveCore
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
            (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))
          (Grassmann.Pseudorandom.NormalForm.FirstThree.secondInteractiveCore
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
            (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
            (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))
          (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))))

/-- The §5.2 count of the first-core form-(18) index `FirstCoreForm18Index`. -/
def NormalForm.BlockCounts.firstCoreCount
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : ℕ :=
  Nat.card
    (NormalForm.FirstThree.FirstCoreForm18Index
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
      (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))

/-- The §5.2 count of the third-core form-(18) index `ThirdCoreForm18Index`. -/
def NormalForm.BlockCounts.thirdCoreCount
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : ℕ :=
  Nat.card
    (NormalForm.FirstThree.ThirdCoreForm18Index
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
      (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))

/-- The §5.2 count of the second-core form-(18) index `SecondCoreForm18Index`. -/
def NormalForm.BlockCounts.secondCoreCount
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) : ℕ :=
  Nat.card
    (NormalForm.FirstThree.SecondCoreForm18Index
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
      (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))

/-- `coreIntersectionCount` unfolded, as the cardinality of its basis index. -/
theorem NormalForm.BlockCounts.coreIntersectionCount_eq_natCard
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    NormalForm.BlockCounts.coreIntersectionCount A =
      Nat.card
        (Module.Basis.ofVectorSpaceIndex F2
          ↥(Grassmann.Pseudorandom.NormalForm.FirstThree.firstInteractiveCore
              (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
              (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
              (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A) ⊓
            Grassmann.Pseudorandom.NormalForm.FirstThree.secondInteractiveCore
              (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
              (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
              (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))) := by
  rfl

/-- `pureLeftCount` unfolded, as the cardinality of its basis index. -/
theorem NormalForm.BlockCounts.pureLeftCount_eq_natCard
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    NormalForm.BlockCounts.pureLeftCount A =
      Nat.card
        (Module.Basis.ofVectorSpaceIndex F2
          ↥(productPureLeftCoord
            (quotientByInfThirdPairCoordinates
              (Grassmann.Pseudorandom.NormalForm.FirstThree.firstInteractiveCore
                (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
                (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
                (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))
              (Grassmann.Pseudorandom.NormalForm.FirstThree.secondInteractiveCore
                (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
                (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
                (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))
              (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)))) := by
  rfl

/-- `pureRightCount` unfolded, as the cardinality of its basis index. -/
theorem NormalForm.BlockCounts.pureRightCount_eq_natCard
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    NormalForm.BlockCounts.pureRightCount A =
      Nat.card
        (Module.Basis.ofVectorSpaceIndex F2
          ↥(productPureRightCoord
            (quotientByInfThirdPairCoordinates
              (Grassmann.Pseudorandom.NormalForm.FirstThree.firstInteractiveCore
                (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
                (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
                (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))
              (Grassmann.Pseudorandom.NormalForm.FirstThree.secondInteractiveCore
                (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
                (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
                (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))
              (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)))) := by
  rfl

/-- The §5.2 third-core index count is mixed plus pure-left plus pure-right. -/
theorem NormalForm.BlockCounts.thirdCoreCount_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    NormalForm.BlockCounts.thirdCoreCount A =
      Nat.card (NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A) +
        (NormalForm.BlockCounts.pureLeftCount A + NormalForm.BlockCounts.pureRightCount A) := by
  rw [NormalForm.BlockCounts.thirdCoreCount, Nat.card_sum, Nat.card_sum]
  rfl

/-- The §5.2 second-core index count is intersection plus mixed plus pure-right. -/
theorem NormalForm.BlockCounts.secondCoreCount_eq
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    NormalForm.BlockCounts.secondCoreCount A =
      NormalForm.BlockCounts.coreIntersectionCount A +
        (Nat.card (NormalForm.BlockCount.GeneratedFactorFirstThreeForm18CorePIndex A) +
          NormalForm.BlockCounts.pureRightCount A) := by
  rw [NormalForm.BlockCounts.secondCoreCount, Nat.card_sum, Nat.card_sum]
  rfl

/-- There are `gamma` and `gammaBar` with `gamma + gammaBar = pureLeftCount A`; they are the
counts of the paper's `Γ ⊕ Γ̄` split of the pure-left block given by
`FourCorrelation.Lemma54.exists_pureLeftGammaSplit`, although the statement records only
their sum. -/
theorem NormalForm.BlockCounts.exists_pureLeftGammaCount
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l)) :
    ∃ gamma gammaBar : ℕ,
      gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A := by
  classical
  obtain ⟨gamma, gammaBar, _hgamma, _hgammaBar, ⟨uSplit⟩⟩ :=
    FourCorrelation.Lemma54.exists_pureLeftGammaSplit
      (W := productPureLeftCoord (quotientByInfThirdPairCoordinates
        (NormalForm.FirstThree.firstInteractiveCore
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
          (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))
        (NormalForm.FirstThree.secondInteractiveCore
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
          (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
          (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)))
      (N := ⊥)
  refine ⟨gamma, gammaBar, ?_⟩
  have hpureLeftCard :
      Nat.card
          (Module.Basis.ofVectorSpaceIndex F2
            (productPureLeftCoord (quotientByInfThirdPairCoordinates
              (NormalForm.FirstThree.firstInteractiveCore
                (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
                (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
                (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))
              (NormalForm.FirstThree.secondInteractiveCore
                (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
                (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
                (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A))
              (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)))) =
        gamma + gammaBar := by
    rw [Nat.card_congr uSplit]
    simp only [Nat.card_sum, Nat.card_fin]
  rw [NormalForm.BlockCounts.pureLeftCount]
  exact hpureLeftCard.symm


end

end Grassmann.Pseudorandom
