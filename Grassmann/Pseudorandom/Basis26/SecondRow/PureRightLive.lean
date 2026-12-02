import Grassmann.Pseudorandom.Basis26.SecondRow.PureRightA2

/-!
# Pure-right coordinates have zero live coefficient

TR18-006 (Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion*), §5.5 and §7. This file follows a pure-right coordinate `w` of form (18) through the
A₇ coefficient shear (Step 2 of §5.5, the graph shear along `z_{Ψ₇} → p_{Δ₀}`), the simultaneous
`q`-side refinement (the same change of `p_{Δ₀}` repeated on the `q_{Δ₀}` copy), and the final
static/live split of basis (26) (live coordinates are the variables of the `K_s` of §7). Each
of these fixes it, so it lands in a static coordinate and has zero live coefficient
(`Basis26.Source.fullBasis26_single_pureRight_live`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The index of a pure-right coordinate after the A₇ coefficient shear. -/
def FinePartition.SevenBlockData.pureRightA7Index
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (w : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A) :
    S.fullA7CoefficientIndex H :=
  Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr w))))

/-- The A₇ graph shear fixes every pure-right coordinate vector. -/
theorem FinePartition.SevenBlockData.a7MatchedCoordinateEquiv_single_pureRight
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (w : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A)
    (a : F2) :
    S.a7MatchedCoordinateEquiv H
        (Finsupp.single (S.pureRightA2Index H w) a) =
      Finsupp.single (S.pureRightA7Index H w) a := by
  have hseparate :
      S.separateA7CoefficientIndexEquiv H (S.pureRightA2Index H w) =
        Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr w)))) := by
    rfl
  rw [FinePartition.SevenBlockData.a7MatchedCoordinateEquiv,
    LinearEquiv.trans_apply, Finsupp.domLCongr_single, hseparate,
    LinearEquiv.trans_apply, Basis26.sumFinsuppEquiv_single_left,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply, map_zero]
  exact Basis26.sumFinsuppEquiv_symm_single_left _ _

/-- The index of a pure-right coordinate after the simultaneous `q`-side A₇ refinement. -/
def FinePartition.SevenBlockData.pureRightSimultaneousIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (w : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A) :
    S.fullA7SimultaneousCoefficientIndex H :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inr w)))))

/-- The simultaneous `q`-side A₇ refinement also fixes every pure-right coordinate vector. -/
theorem FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_single_pureRight
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (w : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A)
    (a : F2) :
    S.fullA7SimultaneousCoordinateEquiv H
        (Finsupp.single (S.pureRightA7Index H w) a) =
      Finsupp.single (S.pureRightSimultaneousIndex H w) a := by
  apply Basis26.refineLeftFinsuppEquiv_single_left
  apply Basis26.isolateAndRefineRightFinsuppEquiv_single_left
  rfl

/-- The full basis-(26) coordinate change sends a pure-right coordinate vector to a static
coordinate, so it has zero live coefficient. -/
theorem Basis26.Source.fullBasis26_single_pureRight_live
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
    (w : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A)
    (a : F2) (c : source.simultaneousLiveIndex) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.single
            (Sum.inl (Sum.inl
              (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable A U w))) a))
        (Sum.inr c) = 0 := by
  simp only [
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
  rw [show
    Finsupp.single
        (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable A U w) a =
      Basis26.fullPureRightAxisMap A U (Finsupp.single w a) by
    ext j
    simp [Basis26.fullPureRightAxisMap]]
  rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.Step1.step1AmbientShear_apply_pureRightAxis, LinearEquiv.trans_apply,
    FinePartition.Step1.step1YAmbientShear_apply_pureRightAxis, LinearEquiv.trans_apply,
    FinePartition.Step1.step1ZAmbientShear_apply_pureRightAxis,
    FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply, Basis26.ambientShear_apply_pureRightAxis,
    FinePartition.SevenBlockData.fullA7CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullA2FineMatchedCoordinateEquiv_apply_pureRightAxis,
    Finsupp.mapDomain_single,
    FinePartition.SevenBlockData.a7MatchedCoordinateEquiv_single_pureRight]
  rw [Finsupp.embDomain_single,
    FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv]
  change
    source.simultaneousStaticLiveCoordinateEquiv A
        (extendFinsuppLinearEquivByTwoKernelBlocks
          (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition)
          (Finsupp.single
            (Sum.inl (Sum.inl
              (source.sharedA2.pureRightA7Index source.finePartition w))) a))
        (Sum.inr c) = 0
  rw [extendFinsuppLinearEquivByTwoKernelBlocks_single_old,
    FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_single_pureRight,
    Finsupp.embDomain_single]
  have hindex :
      Sum.inl (Sum.inl
          (source.sharedA2.pureRightSimultaneousIndex source.finePartition w)) =
        source.simultaneousOriginalQIndex A (Sum.inr w) := by
    rfl
  change
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (Sum.inl (Sum.inl
            (source.sharedA2.pureRightSimultaneousIndex source.finePartition w))) a)
        (Sum.inr c) = 0
  rw [hindex]
  exact source.simultaneousStaticLiveCoordinateEquiv_single_pureRight_live A w a c

end Grassmann.Pseudorandom
