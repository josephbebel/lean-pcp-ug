import Grassmann.Pseudorandom.Basis26.FirstRowSupport.PureLeftSupport

/-!
# Pure-left support through the A₁₁ shear

For the basis-(26) construction of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), this file proves that pure-left (`u`) vectors have
zero live readout (no coordinate in the blocks `K_s` of the §7 split of (26)), before and after
the A₁₁ shear (the Step-3 ambient map of §5.5), and after the complete basis-(26) transform.
This is the pure-left case of the first-row basis law.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- Every pure-left coefficient vector has zero live readout before the A₁₁ shear. -/
theorem Basis26.Source.a7LiveCoordinate_pureLeftAxis_eq_zero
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
    (x : FinePartition.FourthRowRank.PureLeftCoeff A)
    (c : source.simultaneousLiveIndex) :
    source.a7LiveCoordinate A hnormal hUsup c
        (FinePartition.A11.AmbientShear.pureLeftAxisMap A U x) = 0 := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add u a x hu ha ih =>
      simp only [map_add]
      rw [source.a7LiveCoordinate_pureLeft_single_eq_zero
        A hnormal hUsup u a c, ih, zero_add]

/-- The A₁₁ shear of any pure-left vector still has zero live
readout.  The Step-3 ambient map `fineA11AmbientShear` is the identity, so this is
`a7LiveCoordinate_pureLeftAxis_eq_zero`. -/
theorem Basis26.Source.a7LiveCoordinate_ambientShear_pureLeft_eq_zero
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
    (x : FinePartition.FourthRowRank.PureLeftCoeff A)
    (c : source.simultaneousLiveIndex) :
    source.a7LiveCoordinate A hnormal hUsup c
        (FinePartition.A11.AmbientShear.fineA11AmbientShear A source.finePartition
          (FinePartition.A11.AmbientShear.pureLeftAxisMap A U x)) = 0 := by
  -- The Step-3 ambient map is the identity (`fineA11AmbientShear_apply`), so this reduces to
  -- the pure-left axis law itself.
  rw [FinePartition.A11.AmbientShear.fineA11AmbientShear_apply,
    source.a7LiveCoordinate_pureLeftAxis_eq_zero A hnormal hUsup x c]

/-- A pure-left atom of the physical `M₁` row vanishes on every live coordinate
after the complete basis-(26) transform. -/
theorem Basis26.Source.fullBasis26_single_pureLeft_live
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
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A)
    (a : F2) (c : source.simultaneousLiveIndex) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.single
            (Sum.inl (Sum.inl
              (FinePartition.FourthRowRank.pureLeftVariableIncl A U u))) a))
        (Sum.inr c) = 0 := by
  simp only [
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
  rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply]
  rw [show
    Finsupp.single (FinePartition.FourthRowRank.pureLeftVariableIncl A U u) a =
      FinePartition.A11.AmbientShear.pureLeftAxisMap A U (Finsupp.single u a) by
    rw [FinePartition.A11.AmbientShear.pureLeftAxisMap,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]]
  rw [FinePartition.Step1.step1AmbientShear_apply_pureLeftAxis, LinearEquiv.trans_apply,
    FinePartition.Step1.step1YAmbientShear_apply_pureLeftAxis, LinearEquiv.trans_apply,
    FinePartition.Step1.step1ZAmbientShear_apply_pureLeftAxis,
    FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.A11.AmbientShear.pureLeftAxisMap,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  let y := source.sharedA2.fullA7CoordinateEquiv
    A hnormal hUsup source.finePartition
    (FinePartition.A11.AmbientShear.fineA11AmbientShear
      A source.finePartition
      (Finsupp.single (FinePartition.FourthRowRank.pureLeftVariableIncl A U u) a))
  change source.simultaneousStaticLiveCoordinateEquiv A
      (source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv
        A source.finePartition
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl) y))
      (Sum.inr c) = 0
  have hrefine :
      source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv
          A source.finePartition
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl) y) =
        Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (source.sharedA2.fullA7SimultaneousCoordinateEquiv
            source.finePartition y) := by
    induction y using Finsupp.induction with
    | zero => simp
    | single_add j b y hj hb ih =>
        simp only [Finsupp.embDomain_add, map_add]
        rw [ih, Finsupp.embDomain_single]
        rw [show
          (Function.Embedding.inl.trans Function.Embedding.inl) j =
            Sum.inl (Sum.inl j) by rfl]
        rw [
          FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
          extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
  rw [hrefine]
  rw [Finsupp.embDomain_eq_mapDomain]
  dsimp only [y]
  have hs := source.a7LiveCoordinate_ambientShear_pureLeft_eq_zero
    A hnormal hUsup (Finsupp.single u a) c
  rw [Basis26.Source.a7LiveCoordinate] at hs
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply] at hs
  rw [FinePartition.A11.AmbientShear.pureLeftAxisMap,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at hs
  exact hs

/-- The routed Step-1 `p`-pivot correction is a purely static vector.  The
`p` clause of TR18-006 §5.5 Step 1 adds a pure-left (`u`) vector to the `p`
axis, and the chart routes that vector into the pure-left slots
(`fullBasis26CoordinateEquiv_apply_pureLeftAxis`), which carry no live
coordinate. -/
theorem Basis26.Source.a7PureLeftFullCoordinateMap_live_eq_zero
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
    (v : FinePartition.FourthRowRank.PureLeftCoeff A)
    (c : source.simultaneousLiveIndex) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv
          A source.finePartition
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            (source.sharedA2.a7PureLeftFullCoordinateMap source.finePartition
              v)))
        (Sum.inr c) = 0 := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp [FinePartition.SevenBlockData.a7PureLeftFullCoordinateMap]
  | add f g hf hg =>
      rw [map_add, Finsupp.embDomain_add, map_add, map_add, Finsupp.add_apply,
        hf, hg, add_zero]
  | single u a =>
      have hleft :
          FinePartition.A11.AmbientShear.pureLeftAxisMap A U
              (Finsupp.single u a) =
            Finsupp.single
              (FinePartition.FourthRowRank.pureLeftVariableIncl A U u) a := by
        rw [FinePartition.A11.AmbientShear.pureLeftAxisMap,
          Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      have hmap :=
        (FinePartition.SevenBlockData.fullBasis26CoordinateEquiv_apply_pureLeftAxis
          A hnormal hUsup source.sharedA2 source.finePartition
          (Finsupp.single u a)).symm
      rw [hleft] at hmap
      rw [hmap]
      have h := Basis26.Source.fullBasis26_single_pureLeft_live
        A hnormal hUsup source u a c
      simpa only [
        FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
        LinearEquiv.trans_apply,
        FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
        extendFinsuppLinearEquivByTwoKernelBlocks_single_old] using h

end Grassmann.Pseudorandom
