import Grassmann.Pseudorandom.Basis26.FourthRow.AfterThirdShear
import Grassmann.Pseudorandom.Eq29.Fourier.FullSourceReindex

/-!
# The equation-(29) source constraint in basis (26)

For equation (29) of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), in the proof of Lemma 7.2. `Basis26.Source.physicalFourSourceFrequency`
is the sum of the four live frequencies (the frequencies on the §7 variables `K₁, …, K₄`)
computed with the row maps of the simultaneous basis (26). Applying the global `A₄`-to-`Y` shear
`Basis26.Source.a4YShear`, which accounts for the `σ(y_{Φ₁,Φ₅})` terms of the family
`A₄ = {a_i + σ(y_{Φ₁,Φ₅})}` of basis (19), turns it into the equation-(29) frequency
`Basis26.Source.eq29FourSourceFrequency`, whose four live maps are `K₁`, `K₂`, `K₃`, and the clean
(`σ`-free) `K₄` map plus the complete fourth residual. Since the shear is a linear equivalence,
the two zero-frequency constraints agree
(`Basis26.Source.physicalFourSourceFrequency_eq_zero_iff_eq29`), which identifies the basis-(26)
constraint with the input of the eleven-block reindexing.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- A dual frequency action distributes across a four-term source sum. -/
theorem dualFrequencyAction_add_four
    {I V : Type*} [Fintype I] [DecidableEq I]
    [AddCommMonoid V] [Module F2 V]
    (map : (I → F2) →ₗ[F2] (I → F2))
    (frequency1 frequency2 frequency3 frequency4 : I → V) :
    dualFrequencyAction map
        (frequency1 + frequency2 + frequency3 + frequency4) =
      dualFrequencyAction map frequency1 +
        dualFrequencyAction map frequency2 +
          dualFrequencyAction map frequency3 +
            dualFrequencyAction map frequency4 := by
  change dualFrequencyAction map
      (fun i => ((frequency1 i + frequency2 i) + frequency3 i) + frequency4 i) = _
  rw [dualFrequencyAction_add map
    (fun i => (frequency1 i + frequency2 i) + frequency3 i) frequency4]
  rw [dualFrequencyAction_add map
    (fun i => frequency1 i + frequency2 i) frequency3]
  rw [dualFrequencyAction_add map frequency1 frequency2]
  rfl

/-- The complete fourth frequency of a full fourth source: its `K4` part and its static part
combined by `Sum.elim` on `Basis26.FourthRow.CoefficientSplitIndex`. -/
def Basis26.Source.completeFourthFrequency
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    {V : Type*}
    (frequency :
      Eq29.FullFourthSource V
        (Basis26.FourthRow.StaticIndex source.sharedA2 source.finePartition)
        source.sharedA2.n1 source.sharedA2.n2 source.sharedA2.n3
        source.sharedA2.n4 source.sharedA2.n5 source.sharedA2.n6
        source.a7Rank source.a7ComplementCount source.delta1Count) :
    Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
        source.finePartition → V :=
  Sum.elim frequency.1.2.2.2 frequency.2

/-- The sum of the four live frequencies of a full fourth source in basis (26), before the
equation-(29) shear: the dual actions of `K₁`, `K₂`, the third row map `thirdRowMap`, and the
fourth live map `fourthSourceLiveMap` applied to the complete fourth frequency (`K4` together
with its static part). -/
noncomputable def Basis26.Source.physicalFourSourceFrequency
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis)
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (frequency :
      Eq29.FullFourthSource V
        (Basis26.FourthRow.StaticIndex source.sharedA2 source.finePartition)
        source.sharedA2.n1 source.sharedA2.n2 source.sharedA2.n3
        source.sharedA2.n4 source.sharedA2.n5 source.sharedA2.n6
        source.a7Rank source.a7ComplementCount source.delta1Count) :
    source.simultaneousLiveIndex → V := by
  classical
  exact dualFrequencyAction
        (eq29ClearedK1Map source.sharedA2.n1 source.sharedA2.n2
          source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
          source.sharedA2.n6 source.a7Rank source.a7ComplementCount
          source.delta1Count) frequency.1.1 +
    dualFrequencyAction
        (eq29ClearedK2Map source.sharedA2.n1 source.sharedA2.n2
          source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
          source.sharedA2.n6 source.a7Rank source.a7ComplementCount
          source.delta1Count) frequency.1.2.1 +
      dualFrequencyAction (source.thirdRowMap A)
          frequency.1.2.2.1 +
        dualFrequencyAction (source.fourthSourceLiveMap A hnormal hUsup)
          (source.completeFourthFrequency frequency)

/-- The equation-(29) four-source frequency `Eq29.fullFourthSourceFrequency`, with the fourth
residual `fourthResidualAfterThirdShear` of basis (26). -/
noncomputable def Basis26.Source.eq29FourSourceFrequency
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis)
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (frequency :
      Eq29.FullFourthSource V
        (Basis26.FourthRow.StaticIndex source.sharedA2 source.finePartition)
        source.sharedA2.n1 source.sharedA2.n2 source.sharedA2.n3
        source.sharedA2.n4 source.sharedA2.n5 source.sharedA2.n6
        source.a7Rank source.a7ComplementCount source.delta1Count) :
    source.simultaneousLiveIndex → V := by
  classical
  exact Eq29.fullFourthSourceFrequency source.sharedA2.n1 source.sharedA2.n2
    source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
    source.sharedA2.n6 source.a7Rank source.a7ComplementCount
    source.delta1Count
    (source.fourthResidualAfterThirdShear A hnormal hUsup) frequency

/-- Applying the global `A₄`-to-`Y` shear to `physicalFourSourceFrequency` gives
`eq29FourSourceFrequency`. -/
theorem Basis26.Source.dualFrequencyAction_a4YShear_physicalFourSourceFrequency
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis)
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (frequency :
      Eq29.FullFourthSource V
        (Basis26.FourthRow.StaticIndex source.sharedA2 source.finePartition)
        source.sharedA2.n1 source.sharedA2.n2 source.sharedA2.n3
        source.sharedA2.n4 source.sharedA2.n5 source.sharedA2.n6
        source.a7Rank source.a7ComplementCount source.delta1Count) :
    dualFrequencyAction (source.a4YShear A hnormal hUsup).toLinearMap
        (source.physicalFourSourceFrequency A hnormal hUsup frequency) =
      source.eq29FourSourceFrequency A hnormal hUsup frequency := by
  classical
  unfold Basis26.Source.physicalFourSourceFrequency
  rw [dualFrequencyAction_add_four]
  rw [dualFrequencyAction_comp]
  rw [show
      (source.a4YShear A hnormal hUsup).toLinearMap.comp
          (eq29ClearedK1Map source.sharedA2.n1 source.sharedA2.n2
            source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
            source.sharedA2.n6 source.a7Rank source.a7ComplementCount
            source.delta1Count) =
        eq29ClearedK1Map source.sharedA2.n1 source.sharedA2.n2
          source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
          source.sharedA2.n6 source.a7Rank source.a7ComplementCount
          source.delta1Count from
      source.a4YShear_comp_k1 A hnormal hUsup]
  rw [dualFrequencyAction_comp]
  rw [source.a4YShear_comp_k2 A hnormal hUsup]
  rw [dualFrequencyAction_comp]
  rw [source.a4YShear_clears_thirdRow A hnormal hUsup]
  rw [dualFrequencyAction_comp]
  rw [show
      (source.a4YShear A hnormal hUsup).toLinearMap.comp
          (source.fourthSourceLiveMap A hnormal hUsup) =
        source.fourthEq29Map A hnormal hUsup from
      source.fourthMapAfterThirdShear_eq_eq29Map A hnormal hUsup]
  unfold Basis26.Source.fourthEq29Map
  rw [dualFrequencyAction_addMap]
  unfold Basis26.Source.fourthCleanSourceMap
  rw [← dualFrequencyAction_comp]
  have hprojection :
      dualFrequencyAction (LinearMap.funLeft F2 F2 Sum.inl)
          (source.completeFourthFrequency frequency) =
        frequency.1.2.2.2 := by
    funext k
    rw [dualFrequencyAction_funLeft_apply]
    rfl
  rw [hprojection]
  have hclean :
      source.clearedFourthMap A =
        eq29ClearedK4Map source.sharedA2.n1 source.sharedA2.n2
          source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
          source.sharedA2.n6 source.a7Rank source.a7ComplementCount
          source.delta1Count := by
    apply LinearMap.ext
    exact source.clearedFourthMap_eq_k4 A
  rw [hclean]
  unfold Basis26.Source.eq29FourSourceFrequency
  unfold Eq29.fullFourthSourceFrequency
  rw [Eq29.fourSourceFrequency_zeroResidual]
  have hcomplete :
      Eq29.fullFourthFrequency
          (sigma1 := source.sharedA2.n1) (sigma2 := source.sharedA2.n2)
          (sigma3 := source.sharedA2.n3) (sigma4 := source.sharedA2.n4)
          (phi5 := source.sharedA2.n5) (phi6 := source.sharedA2.n6)
          (psi7a := source.a7Rank)
          (d0Right := source.a7ComplementCount)
          (delta1 := source.delta1Count) frequency =
        source.completeFourthFrequency frequency := by
    rfl
  rw [hcomplete]
  abel

/-- The dual action of a linear equivalence vanishes exactly when its source
frequency vanishes. -/
theorem dualFrequencyAction_linearEquiv_eq_zero_iff
    {I V : Type*} [Fintype I] [DecidableEq I]
    [AddCommMonoid V] [Module F2 V]
    (equiv : (I → F2) ≃ₗ[F2] (I → F2)) (frequency : I → V) :
    dualFrequencyAction equiv.toLinearMap frequency = 0 ↔ frequency = 0 := by
  classical
  constructor
  · intro hzero
    have hinverse := congrArg
      (dualFrequencyAction equiv.symm.toLinearMap) hzero
    rw [dualFrequencyAction_comp] at hinverse
    have hcomp :
        equiv.symm.toLinearMap.comp equiv.toLinearMap =
          (LinearMap.id : (I → F2) →ₗ[F2] (I → F2)) := by
      ext frequency i
      simp
    rw [hcomp, dualFrequencyAction_id] at hinverse
    exact hinverse.trans
      (dualFrequencyAction_zeroSource equiv.symm.toLinearMap)
  · rintro rfl
    exact dualFrequencyAction_zeroSource equiv.toLinearMap

/-- The basis-(26) four-source frequency vanishes if and only if the equation-(29) four-source
frequency vanishes. -/
theorem Basis26.Source.physicalFourSourceFrequency_eq_zero_iff_eq29
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (hUsup :
      NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)
    (source : Basis26.Source A hPairDis)
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (frequency :
      Eq29.FullFourthSource V
        (Basis26.FourthRow.StaticIndex source.sharedA2 source.finePartition)
        source.sharedA2.n1 source.sharedA2.n2 source.sharedA2.n3
        source.sharedA2.n4 source.sharedA2.n5 source.sharedA2.n6
        source.a7Rank source.a7ComplementCount source.delta1Count) :
    source.physicalFourSourceFrequency A hnormal hUsup frequency = 0 ↔
      source.eq29FourSourceFrequency A hnormal hUsup frequency = 0 := by
  rw [← source.dualFrequencyAction_a4YShear_physicalFourSourceFrequency
    A hnormal hUsup frequency]
  exact (dualFrequencyAction_linearEquiv_eq_zero_iff
    (source.a4YShear A hnormal hUsup)
    (source.physicalFourSourceFrequency A hnormal hUsup frequency)).symm

end Grassmann.Pseudorandom
