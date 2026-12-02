import Grassmann.Pseudorandom.Basis26.FourthRow.LinearCombination
import Grassmann.Pseudorandom.Eq29.Fourier.FirstThreeSection

/-!
# Fourth-row source frequency

The genuine fourth source frequency is the retained static/live residual plus
the clean equation-(29) K4 frequency on the live summand.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean
open Fourier.NormalForm

section

variable {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
variable {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
variable {hPairDis :
  Disjoint
    (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
variable (source : Basis26.Source A hPairDis)

/-- TR18-006 equation (29), fourth-row frequency identity.  The clean K4
frequency occupies only the live summand; every omitted sigma form remains in
the exact residual frequency on the full simultaneous carrier. -/
theorem Basis26.Source.dualFrequencyAction_physicalFourthMap
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (T : Basis26.FourthRow.K4Index source.sharedA2
      source.finePartition → V) :
    dualFrequencyAction (source.physicalFourthMap A hnormal hUsup) T =
      dualFrequencyAction (source.fourthResidualMap A hnormal hUsup) T +
        source.embedFourthLive A
          (dualFrequencyAction
            (eq29ClearedK4Map source.sharedA2.n1 source.sharedA2.n2
              source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
              source.sharedA2.n6 source.a7Rank source.a7ComplementCount
              source.delta1Count) T) := by
  classical
  let embed :
      (source.simultaneousLiveIndex → F2) →ₗ[F2]
        (source.simultaneousSplitIndex A → F2) :=
    { toFun := source.embedFourthLive A
      map_add' := by
        intro x y
        funext coord
        rcases coord <;> simp [Basis26.Source.embedFourthLive]
      map_smul' := by
        intro c x
        funext coord
        rcases coord <;> simp [Basis26.Source.embedFourthLive] }
  have hmap :
      source.physicalFourthMap A hnormal hUsup =
        source.fourthResidualMap A hnormal hUsup +
          embed.comp (source.clearedFourthMap A) := by
    apply LinearMap.ext
    intro w
    change source.physicalFourthMap A hnormal hUsup w =
      source.fourthResidualMap A hnormal hUsup w +
        source.embedFourthLive A (source.clearedFourthMap A w)
    exact source.physicalFourthMap_eq_residual_add_cleared A hnormal hUsup w
  have hclean :
      source.clearedFourthMap A =
        eq29ClearedK4Map source.sharedA2.n1 source.sharedA2.n2
          source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
          source.sharedA2.n6 source.a7Rank source.a7ComplementCount
          source.delta1Count := by
    apply LinearMap.ext
    exact source.clearedFourthMap_eq_k4 A
  have hembed (S : source.simultaneousLiveIndex → V) :
      dualFrequencyAction embed S = source.embedFourthLive A S := by
    funext coord
    rcases coord with static | live
    · simp [dualFrequencyAction, embed, Basis26.Source.embedFourthLive]
    · change dualFrequencyAction
        (LinearMap.id :
          (source.simultaneousLiveIndex → F2) →ₗ[F2]
            (source.simultaneousLiveIndex → F2)) S live = S live
      exact congrFun (dualFrequencyAction_id S) live
  rw [hmap, dualFrequencyAction_addMap]
  rw [← dualFrequencyAction_comp, hclean, hembed]

/-- The live part of the retained fourth-row sigma residual.  This is the
residual map consumed by the equation-(29) triangular source translation. -/
noncomputable def Basis26.Source.fourthLiveResidualMap
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2) :
    Basis26.FourthRow.K4Space source.sharedA2 source.finePartition →ₗ[F2]
      (source.simultaneousLiveIndex → F2) :=
  (LinearMap.funLeft F2 F2 Sum.inr).comp
    (source.fourthResidualMap A hnormal hUsup)

/-- TR18-006 equation (29), fourth-row live frequency identity.  After
projecting away the fixed static coordinates, the physical fourth frequency
is the clean K4 frequency plus the exact live sigma residual. -/
theorem Basis26.Source.physicalFourthFrequency_live
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (T : Basis26.FourthRow.K4Index source.sharedA2
      source.finePartition → V)
    (live : source.simultaneousLiveIndex) :
    dualFrequencyAction (source.physicalFourthMap A hnormal hUsup) T
        (Sum.inr live) =
      dualFrequencyAction (source.clearedFourthMap A) T live +
        dualFrequencyAction
          (source.fourthLiveResidualMap A hnormal hUsup) T live := by
  have hclean :
      source.clearedFourthMap A =
        eq29ClearedK4Map source.sharedA2.n1 source.sharedA2.n2
          source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
          source.sharedA2.n6 source.a7Rank source.a7ComplementCount
          source.delta1Count := by
    apply LinearMap.ext
    exact source.clearedFourthMap_eq_k4 A
  have hfull := congrFun
    (source.dualFrequencyAction_physicalFourthMap A hnormal hUsup T)
    (Sum.inr live)
  simp only [Pi.add_apply, Basis26.Source.embedFourthLive] at hfull
  have hcleanFrequency := congrFun
    (congrArg (fun M => dualFrequencyAction M T) hclean) live
  have hresidual :
      dualFrequencyAction (source.fourthResidualMap A hnormal hUsup) T
          (Sum.inr live) =
        dualFrequencyAction
          (source.fourthLiveResidualMap A hnormal hUsup) T live := by
    calc
      _ = dualFrequencyAction (LinearMap.funLeft F2 F2 Sum.inr)
          (dualFrequencyAction (source.fourthResidualMap A hnormal hUsup) T)
          live :=
        (dualFrequencyAction_funLeft_apply Sum.inr
          (dualFrequencyAction (source.fourthResidualMap A hnormal hUsup) T)
          live).symm
      _ = dualFrequencyAction
          ((LinearMap.funLeft F2 F2 Sum.inr).comp
            (source.fourthResidualMap A hnormal hUsup)) T live :=
        congrFun
          (dualFrequencyAction_comp (LinearMap.funLeft F2 F2 Sum.inr)
            (source.fourthResidualMap A hnormal hUsup) T) live
      _ = _ := rfl
  calc
    _ = dualFrequencyAction (source.fourthResidualMap A hnormal hUsup) T
          (Sum.inr live) +
        dualFrequencyAction
          (eq29ClearedK4Map source.sharedA2.n1 source.sharedA2.n2
            source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
            source.sharedA2.n6 source.a7Rank source.a7ComplementCount
            source.delta1Count) T live := hfull
    _ = dualFrequencyAction (source.fourthLiveResidualMap A hnormal hUsup) T live +
        dualFrequencyAction
          (eq29ClearedK4Map source.sharedA2.n1 source.sharedA2.n2
            source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
            source.sharedA2.n6 source.a7Rank source.a7ComplementCount
            source.delta1Count) T live := congrArg (fun x => x + _) hresidual
    _ = dualFrequencyAction
          (eq29ClearedK4Map source.sharedA2.n1 source.sharedA2.n2
            source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
            source.sharedA2.n6 source.a7Rank source.a7ComplementCount
            source.delta1Count) T live +
        dualFrequencyAction
          (source.fourthLiveResidualMap A hnormal hUsup) T live := add_comm _ _
    _ = _ := congrArg
      (fun x => x +
        dualFrequencyAction
          (source.fourthLiveResidualMap A hnormal hUsup) T live)
      hcleanFrequency.symm

end

end Grassmann.Pseudorandom
