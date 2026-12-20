import Grassmann.Pseudorandom.Eq30.FourthSource.Kernel
import Grassmann.Pseudorandom.Basis26.FirstRowSupport.PureLeftShear
import Grassmann.Pseudorandom.Basis26.FourthRow.SigmaYTailSupport

/-!
# Fourth-source head readout

The head blocks are the first six Lemma A.2 blocks `A₁ … A₆` of basis (19) (Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion*, ECCC TR18-006), as opposed to
the seventh block `A₇`, which §5.5 Step 2 treats separately. Each head block is pivoted on one of
its clean AYZ coordinates (`headCleanPivot`): an `a`, `y` or `z` live coordinate of the block,
read with the `σ(·)` terms removed. This file proves that the basis-(26) atoms of these blocks
(the corresponding basis vectors of `M₄` in (26)), including the routed core `σ(v, p, u, q, w)`
terms and the A₁₁ correction (from the Step 3 change of coordinates), form the identity matrix on
those pivots. This is the head part of the argument that identifies a fourth-row source frequency
from its readouts, used for `M₄` in equation (30).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The clean AYZ pivot that identifies one of the first six fourth-row source
blocks.

**The fifth block is pivoted on its `Z5` copy, not its `Y5` copy.**  Both are
available (`A₅ = {y_j + z_k | j ∈ Φ₅, k ∈ Ψ₅}` displays a `Y5` *and* a `Z5`
coordinate), and only `Z5` is disjoint from the eq.-(19)/(20) `σ(y_{Φ₁,Φ₅})`
tail that the `A₄` row carries and that TR18-006 §5.5 Step 1 never absorbs into
the `a` pivots.  With this choice the six head rows still form the exact
identity matrix on their pivots
(`cleanHeadRow_apply_headCleanPivot`, `fourthHeadAtom_apply_headLivePivot`);
with `Y5` the `A₄` rows would acquire off-diagonal entries. -/
def Basis26.FourthRow.headCleanPivot
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis) :
    Basis26.FourthRow.HeadIndex S →
      CleanKAYZCopiesIndex S.n1 S.n2 S.n3 S.n4 S.n5 S.n6
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl j)))) =>
      cleanKAYZ_A1Index j
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))) =>
      cleanKAYZ_A2Index j
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr j))) =>
      cleanKAYZ_A3Index j
  | Sum.inl (Sum.inl (Sum.inr j)) => cleanKAYZ_A4Index j
  | Sum.inl (Sum.inr j) => cleanKAYZ_Z5Index j
  | Sum.inr j => cleanKAYZ_Y6Index j

/-- The six clean equation-(26) head rows form the identity matrix on their
distinguished AYZ pivots. -/
theorem Basis26.FourthRow.cleanHeadRow_apply_headCleanPivot
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (row head : Basis26.FourthRow.HeadIndex S) :
    Basis26.FourthRow.cleanHeadRow A S row
        (Basis26.FourthRow.headCleanPivot S head) =
      if row = head then 1 else 0 := by
  rcases row with (((((r | r) | r) | r) | r) | r) <;>
    rcases head with (((((j | j) | j) | j) | j) | j) <;>
      simp [Basis26.FourthRow.cleanHeadRow,
        Basis26.FourthRow.headCleanPivot, Finsupp.single_apply,
        cleanKAYZ_A1Index, cleanKAYZ_Y1Index, cleanKAYZ_Z1Index,
        cleanKAYZ_A2Index, cleanKAYZ_Y2Index, cleanKAYZ_A3Index,
        cleanKAYZ_Z3Index, cleanKAYZ_A4Index, cleanKAYZ_Y5Index,
        cleanKAYZ_Z5Index, cleanKAYZ_Y6Index] <;>
      exact if_congr eq_comm rfl rfl

/-- The live coordinate of the simultaneous live index set of `source` that serves as the pivot of
a head block: the clean AYZ coordinate `headCleanPivot` of that block. -/
def Basis26.Source.fourthHeadLivePivot
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (head : Basis26.FourthRow.HeadIndex source.sharedA2) :
    source.simultaneousLiveIndex :=
  Sum.inl (Basis26.FourthRow.headCleanPivot source.sharedA2 head)

/-- A singleton source coordinate of one of the first six blocks reconstructs the corresponding
fourth-row atom. -/
theorem Basis26.Source.fourthSourceLiveMap_single_head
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
    [DecidableEq (Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
      source.finePartition)]
    (head : Basis26.FourthRow.HeadIndex source.sharedA2) :
    source.fourthSourceLiveMap A hnormal hUsup
        (Pi.single (Sum.inl (Sum.inl head)) 1) =
      fun live => source.fourthHeadAtom A hnormal hUsup head (Sum.inr live) := by
  classical
  unfold Basis26.Source.fourthSourceLiveMap
  change source.fourthCoefficientLiveMap A hnormal hUsup
      ((Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
        source.finePartition).equivFun.symm
          (Pi.single (Sum.inl (Sum.inl head)) 1)) = _
  rw [show
      (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition).equivFun.symm
          (Pi.single (Sum.inl (Sum.inl head)) 1) =
        Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition (Sum.inl (Sum.inl head)) by simp]
  have hbasis :
      Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
          source.finePartition (Sum.inl (Sum.inl head)) =
        source.sharedA2.a2CoefficientLift source.finePartition
          (Basis26.FourthRow.headA2Index A source.sharedA2 head) := by
    apply (Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
      source.finePartition).repr.injective
    rw [(Basis26.FourthRow.liveStaticCoefficientBasis source.sharedA2
      source.finePartition).repr_self]
    rw [Basis26.FourthRow.liveStaticCoefficientBasis_repr_a2Lift]
    have hindex :
        Basis26.FourthRow.a2IndexEquivHead
            (n1 := source.sharedA2.n1) (n2 := source.sharedA2.n2)
            (n3 := source.sharedA2.n3) (n4 := source.sharedA2.n4)
            (n5 := source.sharedA2.n5) (n6 := source.sharedA2.n6)
            (n7 := source.sharedA2.n7)
            (Basis26.FourthRow.headA2Index A source.sharedA2 head) =
          Sum.inl head := by
      exact Equiv.apply_symm_apply
        (Basis26.FourthRow.a2IndexEquivHead
          (n1 := source.sharedA2.n1) (n2 := source.sharedA2.n2)
          (n3 := source.sharedA2.n3) (n4 := source.sharedA2.n4)
          (n5 := source.sharedA2.n5) (n6 := source.sharedA2.n6)
          (n7 := source.sharedA2.n7)) (Sum.inl head)
    have hsplit :
        Basis26.FourthRow.basisSplitEquiv source.sharedA2
            source.finePartition (Sum.inl (Sum.inl head)) =
          Sum.inl (Sum.inl head) := rfl
    have hshear :
        Basis26.FourthRow.shearedCoordinateEquiv source.sharedA2
            source.finePartition
            (Finsupp.single
              (Sum.inl
                (Basis26.FourthRow.headA2Index A source.sharedA2 head))
              (1 : F2)) =
          Finsupp.single (Sum.inl (Sum.inl head)) (1 : F2) := by
      ext k
      simp [Basis26.FourthRow.shearedCoordinateEquiv, hindex]
    rw [hshear, Finsupp.mapDomain_single, hsplit]
  rw [hbasis]
  unfold Basis26.Source.fourthCoefficientLiveMap
    Basis26.Source.fourthHeadAtom
  rfl

/-- Simultaneous routing reads a clean AYZ coordinate from the corresponding
clean live coordinate. -/
theorem Basis26.Source.simultaneousStaticLiveCoordinateEquiv_apply_clean
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (x : source.sharedA2.fullA7SimultaneousCoefficientIndex
      source.finePartition →₀ F2)
    (clean : CleanKAYZCopiesIndex source.sharedA2.n1 source.sharedA2.n2
      source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
      source.sharedA2.n6) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl) x)
        (Sum.inr (Sum.inl clean)) =
      x (Sum.inl (Sum.inl (Sum.inr clean))) := by
  simp [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Basis26.Source.simultaneousStaticLiveEquiv,
    FinePartition.SevenBlockData.separateSimultaneousResidualEquiv,
    simultaneousResidualReassocEquiv, Eq29.staticPqAyzSwap]
  change
    (Finsupp.mapDomain
        (Function.Embedding.inl.trans Function.Embedding.inl) x)
      ((Function.Embedding.inl.trans Function.Embedding.inl)
        (Sum.inl (Sum.inl (Sum.inr clean)))) =
      x (Sum.inl (Sum.inl (Sum.inr clean)))
  rw [Finsupp.mapDomain_apply_of_injective
    (Function.Embedding.inl.trans Function.Embedding.inl).injective]

/-- The simultaneous `q`-side refinement (the Step 2 change of the `p_{Δ₀}` basis repeated on
`q_{Δ₀}`) leaves a clean AYZ coordinate unchanged. -/
theorem FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_apply_clean
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (x : S.fullA7CoefficientIndex H →₀ F2)
    (clean : CleanKAYZCopiesIndex S.n1 S.n2 S.n3 S.n4 S.n5 S.n6) :
    S.fullA7SimultaneousCoordinateEquiv H x
        (Sum.inl (Sum.inl (Sum.inr clean))) =
      x (Sum.inl (Sum.inr clean)) := by
  simp only [FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv,
    Basis26.refineLeftFinsuppEquiv, LinearEquiv.trans_apply,
    Finsupp.sumFinsuppLEquivProdFinsupp_symm_inl,
    LinearEquiv.prodCongr_apply]
  simp only [FinePartition.SevenBlockData.a7SimultaneousRestCoordinateEquiv,
    Basis26.isolateAndRefineRightFinsuppEquiv, LinearEquiv.trans_apply,
    Finsupp.sumFinsuppLEquivProdFinsupp_symm_inl,
    LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
    Finsupp.fst_sumFinsuppLEquivProdFinsupp, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  rfl

/-- A fourth-row core `σ(v, p, u, q, w)` term has no clean AYZ coordinate after the A₇
coordinate changes. -/
theorem Basis26.FourthRow.a2SigmaCoordinates_apply_clean
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (j : S.a2Index)
    (clean : CleanKAYZCopiesIndex S.n1 S.n2 S.n3 S.n4 S.n5 S.n6) :
    Basis26.FourthRow.a2SigmaCoordinates A S H j
        (Sum.inl (Sum.inl (Sum.inr clean))) = 0 := by
  rw [Basis26.FourthRow.a2SigmaCoordinates,
    S.fullA7SimultaneousCoordinateEquiv_apply_clean]
  rw [S.a7MatchedCoordinateEquiv_apply_rest]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨k, hk⟩
  cases hk

/-- The routed Step 1 core-`P` correction has no clean AYZ coordinate. -/
theorem Basis26.FourthRow.step1YCorrectionCoordinates_apply_clean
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
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (j : S.a2Index)
    (clean : CleanKAYZCopiesIndex S.n1 S.n2 S.n3 S.n4 S.n5 S.n6) :
    Basis26.FourthRow.step1YCorrectionCoordinates A S H hnormal hUsup j
        (Sum.inl (Sum.inl (Sum.inr clean))) = 0 := by
  unfold Basis26.FourthRow.step1YCorrectionCoordinates
  rw [S.fullA7SimultaneousCoordinateEquiv_apply_clean]
  change
    (S.postStep1Basis26CoordinateEquiv A hnormal hUsup H
      (Basis26.fullPAxisMap A U _)) (Sum.inl (Sum.inr clean)) = 0
  rw [S.postStep1Basis26CoordinateEquiv_apply_pAxis A hnormal hUsup]
  unfold FinePartition.SevenBlockData.a7PFullCoordinateMap
  simp only [LinearMap.comp_apply]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨pHead, hpHead⟩
  rcases pHead with deltaZero | nonDelta <;>
    simp [FinePartition.SevenBlockData.a7PHeadTargetIndex] at hpHead

/-- The routed Step 1 core-`Q` correction has no clean AYZ coordinate.
`Q`-copy twin of `Basis26.FourthRow.step1YCorrectionCoordinates_apply_clean`. -/
theorem Basis26.FourthRow.step1ZCorrectionCoordinates_apply_clean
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
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (j : S.a2Index)
    (clean : CleanKAYZCopiesIndex S.n1 S.n2 S.n3 S.n4 S.n5 S.n6) :
    Basis26.FourthRow.step1ZCorrectionCoordinates A S H hnormal hUsup j
        (Sum.inl (Sum.inl (Sum.inr clean))) = 0 := by
  unfold Basis26.FourthRow.step1ZCorrectionCoordinates
  change
    S.fullA7SimultaneousCoordinateEquiv H
        (S.postStep1Basis26CoordinateEquiv A hnormal hUsup H
          (Basis26.fullQAxisMap A U _))
      (Sum.inl (Sum.inl (Sum.inr clean))) = 0
  rw [S.postStep1Basis26CoordinateEquiv_apply_qAxis A hnormal hUsup]
  unfold FinePartition.SevenBlockData.a7QFullCoordinateMap
  simp only [LinearMap.comp_apply]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨qHead, hqHead⟩
  rcases qHead with deltaZero | nonDelta <;>
    simp [FinePartition.SevenBlockData.a7QHeadTargetIndex,
      FinePartition.SevenBlockData.a7QNonDeltaRestIndex] at hqHead

/-- The `σ(y_{Φ₁,Φ₅})` tail of eq. (19)/(20) has nonzero coordinates on the clean `K_{AYZ}`
coordinates: on a clean coordinate it reads as the `Y`-coordinate of `sigma4`. This contrasts with
`a2SigmaCoordinates_apply_clean`, and is why the tail is carried as its own fourth-row summand
rather than folded into the core sigma term. -/
theorem Basis26.FourthRow.a2SigmaYTailCoordinates_apply_clean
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
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (j : S.a2Index)
    (clean : CleanKAYZCopiesIndex S.n1 S.n2 S.n3 S.n4 S.n5 S.n6) :
    Basis26.FourthRow.a2SigmaYTailCoordinates A S H hnormal hUsup j
        (Sum.inl (Sum.inl (Sum.inr clean))) =
      Basis26.FourthRow.a2SigmaYTail A hnormal hUsup S j (Sum.inl clean) := by
  rw [Basis26.FourthRow.a2SigmaYTailCoordinates,
    S.fullA7SimultaneousCoordinateEquiv_apply_clean]
  rw [S.a7MatchedCoordinateEquiv_apply_rest]
  change
    (Finsupp.mapDomain Sum.inr
        (Basis26.FourthRow.a2SigmaYTail A hnormal hUsup S j))
      ((Sum.inr (Sum.inl clean)) :
        FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H) = _
  rw [show
      ((Sum.inr (Sum.inl clean)) :
          FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index A S H) =
        Sum.inr (Sum.inl clean) from rfl]
  exact Finsupp.mapDomain_apply_of_injective Sum.inr_injective _ (Sum.inl clean)

/-- **The tail has zero readout at every clean head pivot.**  On the `a` pivots
and on the `Z5` pivot this holds because the tail is a pure `y` vector; on the
`Y6` pivot it is the paper's index restriction `σ(y_{Φ₁,Φ₅})`, recorded in Lean
as `SevenBlockData.sigma4_mem`. -/
theorem Basis26.FourthRow.a2SigmaYTailCoordinates_apply_headCleanPivot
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
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (j : S.a2Index)
    (head : Basis26.FourthRow.HeadIndex S) :
    Basis26.FourthRow.a2SigmaYTailCoordinates A S H hnormal hUsup j
        (Sum.inl (Sum.inl (Sum.inr
          (Basis26.FourthRow.headCleanPivot S head)))) = 0 := by
  rw [Basis26.FourthRow.a2SigmaYTailCoordinates_apply_clean A hnormal hUsup]
  rcases head with (((((r | r) | r) | r) | r) | r)
  · exact Basis26.FourthRow.a2SigmaYTail_apply_cleanA1 A hnormal hUsup S j r
  · exact Basis26.FourthRow.a2SigmaYTail_apply_cleanA2 A hnormal hUsup S j r
  · exact Basis26.FourthRow.a2SigmaYTail_apply_cleanA3 A hnormal hUsup S j r
  · exact Basis26.FourthRow.a2SigmaYTail_apply_cleanA4 A hnormal hUsup S j r
  · exact Basis26.FourthRow.a2SigmaYTail_apply_cleanZ5 A hnormal hUsup S j r
  · exact Basis26.FourthRow.a2SigmaYTail_apply_cleanY6 A hnormal hUsup S j r

/-- The square-zero A₁₁ correction has zero readout on every live
coordinate. -/
theorem Basis26.Source.a7LiveCoordinate_nilpotent_eq_zero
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
    (x : NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2)
    (live : source.simultaneousLiveIndex) :
    source.a7LiveCoordinate A hnormal hUsup live
        (FinePartition.A11.AmbientShear.fineA11AmbientNilpotent
          A source.finePartition x) = 0 := by
  -- The Step-3 ambient perturbation is zero: TR18-006 §5.5 Step 3 is a `u`-basis change plus an
  -- `A₁₁`/`A₁₂` row re-partition, not an ambient shear.
  rw [FinePartition.A11.AmbientShear.fineA11AmbientNilpotent_apply_eq_zero,
    map_zero]

/-- **The Step 1 `p`-pivot head correction vanishes off the pure-left slots.**
TR18-006 §5.5 Step 1 absorbs the `u` variables into the pivot `p` variables, so
the correction it contributes to a head row is a pure-left (`u`) vector, which
the chart routes to the slots `Basis26.PureLeft.simultaneousIndex S H u` alone. -/
theorem Basis26.FourthRow.step1PCorrectionCoordinates_apply_eq_zero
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
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (j : S.a2Index)
    (t : S.fullA7SimultaneousCoefficientIndex H)
    (ht : ∀ u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A,
      Basis26.PureLeft.simultaneousIndex S H u ≠ t) :
    Basis26.FourthRow.step1PCorrectionCoordinates A S H hnormal hUsup j t = 0 := by
  classical
  rw [Basis26.FourthRow.step1PCorrectionCoordinates,
    FinePartition.Step1.step1AmbientNilpotent]
  simp only [LinearMap.comp_apply]
  rw [FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv_apply_pureLeftAxis
    A hnormal hUsup S H]
  exact S.simultaneous_a7PureLeftFullCoordinateMap_apply_eq_zero H _ t ht

/-- The fourth-row atoms of the first six blocks form the identity matrix on the
clean AYZ live pivots, including all `σ` and A₁₁ correction terms. -/
theorem Basis26.Source.fourthHeadAtom_apply_headLivePivot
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
    (row head : Basis26.FourthRow.HeadIndex source.sharedA2) :
    source.fourthHeadAtom A hnormal hUsup row
        (Sum.inr (source.fourthHeadLivePivot head)) =
      if row = head then 1 else 0 := by
  rw [source.fourthHeadAtom_eq_residual_add_clean A hnormal hUsup]
  have hresidual :
      source.fourthHeadResidual A hnormal hUsup row
          (Sum.inr (source.fourthHeadLivePivot head)) = 0 := by
    have hstep1 :
        source.simultaneousStaticLiveCoordinateEquiv A
            (Finsupp.mapDomain
              (Function.Embedding.inl.trans Function.Embedding.inl)
              (Basis26.FourthRow.step1YCorrectionCoordinates A
                source.sharedA2 source.finePartition hnormal hUsup
                (Basis26.FourthRow.headA2Index A source.sharedA2 row)))
            (Sum.inr (Sum.inl
              (Basis26.FourthRow.headCleanPivot source.sharedA2 head))) = 0 := by
      rw [source.simultaneousStaticLiveCoordinateEquiv_apply_clean]
      exact Basis26.FourthRow.step1YCorrectionCoordinates_apply_clean
        A hnormal hUsup source.sharedA2 source.finePartition _ _
    have hstep1Z :
        source.simultaneousStaticLiveCoordinateEquiv A
            (Finsupp.mapDomain
              (Function.Embedding.inl.trans Function.Embedding.inl)
              (Basis26.FourthRow.step1ZCorrectionCoordinates A
                source.sharedA2 source.finePartition hnormal hUsup
                (Basis26.FourthRow.headA2Index A source.sharedA2 row)))
            (Sum.inr (Sum.inl
              (Basis26.FourthRow.headCleanPivot source.sharedA2 head))) = 0 := by
      rw [source.simultaneousStaticLiveCoordinateEquiv_apply_clean]
      exact Basis26.FourthRow.step1ZCorrectionCoordinates_apply_clean
        A hnormal hUsup source.sharedA2 source.finePartition _ _
    have ha11 :
        Basis26.FourthRow.a11CorrectionCoordinates A source.sharedA2
            source.finePartition hnormal hUsup
            (Basis26.FourthRow.headA2Index A source.sharedA2 row)
            (Sum.inl (Sum.inl (Sum.inr
              (Basis26.FourthRow.headCleanPivot source.sharedA2 head)))) = 0 := by
      have h := source.a7LiveCoordinate_nilpotent_eq_zero A hnormal hUsup
        (source.sharedA2.a2CoefficientLift source.finePartition
          (Basis26.FourthRow.headA2Index A source.sharedA2 row))
        (Sum.inl (Basis26.FourthRow.headCleanPivot source.sharedA2 head))
      rw [Basis26.Source.a7LiveCoordinate] at h
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Finsupp.lmapDomain_apply, Finsupp.lapply_apply] at h
      rw [source.simultaneousStaticLiveCoordinateEquiv_apply_clean] at h
      exact h
    unfold Basis26.Source.fourthHeadResidual
    unfold Basis26.Source.fourthHeadLivePivot
    rw [Finsupp.mapDomain_add, map_add, Finsupp.add_apply]
    rw [hstep1Z, add_zero]
    rw [Finsupp.mapDomain_add, map_add, Finsupp.add_apply]
    rw [source.simultaneousStaticLiveCoordinateEquiv_apply_clean]
    simp only [Finsupp.add_apply]
    rw [Basis26.FourthRow.a2SigmaCoordinates_apply_clean,
      Basis26.FourthRow.a2SigmaYTailCoordinates_apply_headCleanPivot
        A hnormal hUsup, zero_add, ha11, add_zero, hstep1]
    simp
    exact Basis26.FourthRow.step1PCorrectionCoordinates_apply_eq_zero
      A hnormal hUsup source.sharedA2 source.finePartition _ _
      (by intro u; simp [Basis26.PureLeft.simultaneousIndex])
  rw [Finsupp.add_apply, hresidual, zero_add]
  unfold Basis26.Source.fourthHeadLivePivot
  rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
    Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
  exact Basis26.FourthRow.cleanHeadRow_apply_headCleanPivot
    A source.sharedA2 row head

end Grassmann.Pseudorandom
