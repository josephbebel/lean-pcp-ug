import Grassmann.Pseudorandom.Eq30.ResidualTranslation
import Grassmann.Pseudorandom.Eq30.FourthRange.Recovery

/-!
# Support of the K2 component of the equation-(29) fourth-row residual

This file belongs to the proof of equation (30) and Lemma 7.3 of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006). The *K4
residual* (`Basis26.Source.fourthResidualAfterThirdShear`) is the part of the `M₄` live map
not given by the cleared ("clean", `σ(·)`-free) map of the §7 input `K₄`: the `σ(·)` part
`fourthSigmaMap` plus the correction from the third-row shear. The sigma-clearing
reindexing of the Lemma 7.3 sum (`MainTheorem.Eq30.sum_termTwoSecondRoleSquareMass_left_indep`)
needs one support fact: the K4 residual shift vanishes at the four shared K2 targets
`Z₁, Z₃, Z₅, Z₀`, the live copies `z_{Ψ₁}, z_{Ψ₃}, z_{Ψ₅}, z_{Ψ₇a}`. This file proves it,
following `MainTheorem.Eq30.thirdResidualSourceShift_k4_eq_zero`, over the four shared slots of
`eq29ClearedK2Target`. The *head* blocks are the first six Lemma A.2 blocks `A₁, …, A₆` of
basis (19); their pivots in the live index (`Basis26.FourthRow.headCleanPivot`) are the head
pivots, and `K_{AYZ}` is the part of the live index holding the `a, y, z` copies of these blocks.

* `Z₅` is the head pivot of the fifth block, so the statement is
  `MainTheorem.Eq30.fourthSigmaMap_k4_head_eq_zero`;
* `Z₀` is the `A₇`-range pivot (the pivot of `A₇a` from Step 2 of §5.5), where
  `Basis26.Source.fourthSourceLiveMap_apply_a7RangeZ` recovers exactly the clean `K4`
  coordinate `Q₀`;
* `Z₁` and `Z₃` are not head pivots, but the readout lemmas
  `Basis26.Source.simultaneousStaticLiveCoordinateEquiv_apply_clean`,
  `FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_apply_clean` and
  `Basis26.FourthRow.a2SigmaCoordinates_apply_clean` hold at an arbitrary clean `K_{AYZ}`
  coordinate. The only pivot-specific input is the vanishing of the `σ(y_{Φ₁,Φ₅})` tail of
  equations (19)/(20), and that tail is a pure `y` vector
  (`Basis26.FourthRow.a2SigmaYTail_apply_cleanZ5`), so it vanishes at every `z` copy,
  `Z₁` and `Z₃` included.

Hence the K2 component of `Basis26.Source.fourthResidualAfterThirdShear` on a `K4` source is
supported on `Q₀, Q₀'', Q₁` (the live copies `q_{Δ₀'}, q_{Δ₀''}, q_{Δ₁}`), which are exactly the
residual roles `(S, D, X)` of Lemma 7.3.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

section SigmaYTail

variable {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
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

/-- The `σ(y_{Φ₁,Φ₅})` tail vanishes on the `Z1` copy, because it is a pure `y` vector. The proof
is that of `Basis26.FourthRow.a2SigmaYTail_apply_cleanZ5`; it does not use that the coordinate
is a head pivot. -/
theorem Basis26.FourthRow.a2SigmaYTail_apply_cleanZ1
    (j : S.a2Index) (k : Fin S.n1) :
    Basis26.FourthRow.a2SigmaYTail A hnormal hUsup S j
        (Sum.inl (cleanKAYZ_Z1Index k)) = 0 := by
  rcases j with (((j | j) | j) | j) | ((j | j) | j)
  case inl.inr =>
    rw [Basis26.FourthRow.a2SigmaYTail]
    refine S.a2DisplayedCoordinateEquiv_pureY_apply_eq_zero A hnormal hUsup
      (S.sigma4 j) _ ?_
    rintro (((m | m) | m) | m) <;>
      simp [S.threeWayIndexEquiv_y1, S.threeWayIndexEquiv_y2,
        S.threeWayIndexEquiv_y5, S.threeWayIndexEquiv_y6,
        cleanKAYZ_Z1Index, cleanKAYZ_Y1Index, cleanKAYZ_Y2Index,
        cleanKAYZ_Y5Index, cleanKAYZ_Y6Index]
  all_goals simp [Basis26.FourthRow.a2SigmaYTail]

/-- The `σ(y_{Φ₁,Φ₅})` tail vanishes on the `Z3` copy, because it is a pure `y` vector. -/
theorem Basis26.FourthRow.a2SigmaYTail_apply_cleanZ3
    (j : S.a2Index) (k : Fin S.n3) :
    Basis26.FourthRow.a2SigmaYTail A hnormal hUsup S j
        (Sum.inl (cleanKAYZ_Z3Index k)) = 0 := by
  rcases j with (((j | j) | j) | j) | ((j | j) | j)
  case inl.inr =>
    rw [Basis26.FourthRow.a2SigmaYTail]
    refine S.a2DisplayedCoordinateEquiv_pureY_apply_eq_zero A hnormal hUsup
      (S.sigma4 j) _ ?_
    rintro (((m | m) | m) | m) <;>
      simp [S.threeWayIndexEquiv_y1, S.threeWayIndexEquiv_y2,
        S.threeWayIndexEquiv_y5, S.threeWayIndexEquiv_y6,
        cleanKAYZ_Z3Index, cleanKAYZ_Y1Index, cleanKAYZ_Y2Index,
        cleanKAYZ_Y5Index, cleanKAYZ_Y6Index]
  all_goals simp [Basis26.FourthRow.a2SigmaYTail]

/-- The clean equation-(26) head rows are a delta on the `Z1` copy: only the
first block carries a `z₁` coordinate. -/
theorem Basis26.FourthRow.cleanHeadRow_apply_cleanZ1
    (row : Basis26.FourthRow.HeadIndex S) (k : Fin S.n1) :
    Basis26.FourthRow.cleanHeadRow A S row (cleanKAYZ_Z1Index k) =
      if row = Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl k)))) then 1
        else 0 := by
  rcases row with (((((r | r) | r) | r) | r) | r) <;>
    simp [Basis26.FourthRow.cleanHeadRow, Finsupp.single_apply,
      cleanKAYZ_A1Index, cleanKAYZ_Y1Index, cleanKAYZ_Z1Index,
      cleanKAYZ_A2Index, cleanKAYZ_Y2Index, cleanKAYZ_A3Index,
      cleanKAYZ_Z3Index, cleanKAYZ_A4Index, cleanKAYZ_Y5Index,
      cleanKAYZ_Z5Index, cleanKAYZ_Y6Index] <;>
    exact if_congr eq_comm rfl rfl

/-- The clean equation-(26) head rows are a delta on the `Z3` copy: only the
third block carries a `z₃` coordinate. -/
theorem Basis26.FourthRow.cleanHeadRow_apply_cleanZ3
    (row : Basis26.FourthRow.HeadIndex S) (k : Fin S.n3) :
    Basis26.FourthRow.cleanHeadRow A S row (cleanKAYZ_Z3Index k) =
      if row = Sum.inl (Sum.inl (Sum.inl (Sum.inr k))) then 1 else 0 := by
  rcases row with (((((r | r) | r) | r) | r) | r) <;>
    simp [Basis26.FourthRow.cleanHeadRow, Finsupp.single_apply,
      cleanKAYZ_A1Index, cleanKAYZ_Y1Index, cleanKAYZ_Z1Index,
      cleanKAYZ_A2Index, cleanKAYZ_Y2Index, cleanKAYZ_A3Index,
      cleanKAYZ_Z3Index, cleanKAYZ_A4Index, cleanKAYZ_Y5Index,
      cleanKAYZ_Z5Index, cleanKAYZ_Y6Index] <;>
    exact if_congr eq_comm rfl rfl

end SigmaYTail

section CleanReadout

variable {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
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

/-- Evaluation of the fourth coefficient map at an arbitrary clean `K_{AYZ}` coordinate is the
corresponding final simultaneous AYZ coordinate. This generalizes
`Basis26.Source.fourthCoefficientLiveMap_apply_headLivePivot` from head pivots to all clean
coordinates. -/
theorem Basis26.Source.fourthCoefficientLiveMap_apply_cleanLive
    (coefficient :
      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
        A hPairDis)
    (clean : CleanKAYZCopiesIndex source.sharedA2.n1 source.sharedA2.n2
      source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
      source.sharedA2.n6) :
    source.fourthCoefficientLiveMap A hnormal hUsup coefficient
        (Sum.inl clean) =
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
          source.finePartition coefficient.1))
        (Sum.inl (Sum.inl (Sum.inr clean))) := by
  change source.simultaneousStaticLiveCoordinateEquiv A
      (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
        (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
          (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
            source.finePartition coefficient.1)))
      (Sum.inr (Sum.inl clean)) = _
  exact source.simultaneousStaticLiveCoordinateEquiv_apply_clean A _ _

/-- Every coefficient in `fourthA2Kernel` (the `M₄` coefficients left after the seven Lemma A.2
blocks `A₁, …, A₇` are removed) has zero readout at every clean `K_{AYZ}` coordinate (not just
at the six head pivots). -/
theorem Basis26.Source.fourthCoefficientLiveMap_cleanLive_eq_zero_of_kernel
    (coefficient :
      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
        A hPairDis)
    (hkernel :
      coefficient ∈ NormalForm.BlockCount.fourthA2Kernel A hPairDis)
    (clean : CleanKAYZCopiesIndex source.sharedA2.n1 source.sharedA2.n2
      source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
      source.sharedA2.n6) :
    source.fourthCoefficientLiveMap A hnormal hUsup coefficient
        (Sum.inl clean) = 0 := by
  have hstep1 :
      FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
            source.finePartition) coefficient.1 = coefficient.1 := by
    apply FinePartition.Step1.step1YAmbientShear_eq_self_of_a2Projection_eq_zero
    have hmap := hkernel
    change NormalForm.Assembly.generatedFactorFourthA2ProjectionMap
        A hPairDis coefficient = 0 at hmap
    unfold NormalForm.Assembly.generatedFactorFourthA2ProjectionMap at hmap
    simp only [LinearMap.comp_apply] at hmap
    exact
      (NormalForm.Assembly.generatedFactorFirstThreeA2CoordinateEquiv A U).injective
        (by simpa using hmap)
  have hstep1Z :
      FinePartition.Step1.step1ZAmbientShear A U
          (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
            source.finePartition) coefficient.1 = coefficient.1 := by
    apply FinePartition.Step1.step1ZAmbientShear_eq_self_of_a2Projection_eq_zero
    exact Basis26.FourthRow.a2Projection_eq_zero_of_mem_fourthA2Kernel
      (U := U) A coefficient hkernel
  -- The `p` clause moves a `fourthA2Kernel` coefficient by a pure-left vector,
  -- which the clean `K_{AYZ}` coordinates cannot see; the Lemma A.2 projection is
  -- blind to it, so the `y`/`z` clauses still fix the sheared coefficient.
  have ha2Sheared :
      NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
          (FinePartition.Step1.step1AmbientShear A source.finePartition
            coefficient.1) = 0 := by
    rw [FinePartition.Step1.a2Projection_step1AmbientShear]
    exact Basis26.FourthRow.a2Projection_eq_zero_of_mem_fourthA2Kernel
      (U := U) A coefficient hkernel
  have hstep1Sheared :
      FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
            source.finePartition)
          (FinePartition.Step1.step1AmbientShear A source.finePartition
            coefficient.1) =
        FinePartition.Step1.step1AmbientShear A source.finePartition
          coefficient.1 := by
    apply FinePartition.Step1.step1YAmbientShear_eq_self_of_a2Projection_eq_zero
    exact ha2Sheared
  have hstep1ZSheared :
      FinePartition.Step1.step1ZAmbientShear A U
          (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
            source.finePartition)
          (FinePartition.Step1.step1AmbientShear A source.finePartition
            coefficient.1) =
        FinePartition.Step1.step1AmbientShear A source.finePartition
          coefficient.1 := by
    apply FinePartition.Step1.step1ZAmbientShear_eq_self_of_a2Projection_eq_zero
    exact ha2Sheared
  rw [source.fourthCoefficientLiveMap_apply_cleanLive A hnormal hUsup]
  have hsplit :=
    source.sharedA2.fullBasisCoordinates_eq_preA11_add_correction
      A source.finePartition hnormal hUsup coefficient.1
  rw [hstep1Sheared, hstep1ZSheared] at hsplit
  rw [hsplit]
  rw [Finsupp.add_apply]
  have hpureLeft :
      ∀ v : FinePartition.FourthRowRank.PureLeftCoeff A,
        (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
          (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
            source.finePartition
            (FinePartition.A11.AmbientShear.pureLeftAxisMap A U v)))
          (Sum.inl (Sum.inl (Sum.inr clean))) = 0 := by
    intro v
    rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv_apply_pureLeftAxis
      A hnormal hUsup source.sharedA2 source.finePartition v]
    exact source.sharedA2.simultaneous_a7PureLeftFullCoordinateMap_apply_eq_zero
      source.finePartition v _
      (by intro u; simp [Basis26.PureLeft.simultaneousIndex])
  have hpreRaw :
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
          source.finePartition coefficient.1))
        (Sum.inl (Sum.inl (Sum.inr clean))) = 0 := by
    rw [source.sharedA2.fullA7SimultaneousCoordinateEquiv_apply_clean]
    rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv,
      LinearEquiv.trans_apply]
    let kernel :
        NormalForm.BlockCount.fourthA2Kernel A hPairDis :=
      ⟨coefficient, hkernel⟩
    rw [source.sharedA2.fullA2FineMatchedCoordinateEquiv_apply_fourthKernel
      A hnormal hUsup source.finePartition kernel]
    rw [source.sharedA2.a7MatchedCoordinateEquiv_apply_rest]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨k, hk⟩
    cases hk
  have hpre :
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
          source.finePartition
          (FinePartition.Step1.step1AmbientShear A source.finePartition
            coefficient.1)))
        (Sum.inl (Sum.inl (Sum.inr clean))) = 0 := by
    rw [FinePartition.Step1.step1AmbientShear_apply, map_add, map_add,
      Finsupp.add_apply, hpreRaw, hpureLeft, add_zero]
  have hcorrection :
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
          source.finePartition
          (FinePartition.A11.AmbientShear.fineA11AmbientNilpotent
            A source.finePartition
            (FinePartition.Step1.step1AmbientShear A source.finePartition
              coefficient.1))))
        (Sum.inl (Sum.inl (Sum.inr clean))) = 0 := by
    have h := source.a7LiveCoordinate_nilpotent_eq_zero
      A hnormal hUsup
      (FinePartition.Step1.step1AmbientShear A source.finePartition
        coefficient.1)
      (Sum.inl clean)
    unfold Basis26.Source.a7LiveCoordinate at h
    change source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (source.sharedA2.fullA7SimultaneousCoordinateEquiv
            source.finePartition
            (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
              source.finePartition
              (FinePartition.A11.AmbientShear.fineA11AmbientNilpotent
                A source.finePartition
                (FinePartition.Step1.step1AmbientShear A source.finePartition
                  coefficient.1)))))
        (Sum.inr (Sum.inl clean)) = 0 at h
    rw [source.simultaneousStaticLiveCoordinateEquiv_apply_clean] at h
    exact h
  rw [hpre, hcorrection, add_zero]

/-- Every coefficient lifted from the seventh Lemma A.2 block `A₇` has zero readout at
every clean `K_{AYZ}` coordinate (not just at the six head pivots). -/
theorem Basis26.Source.fourthCoefficientLiveMap_a7Lift_cleanLive_eq_zero
    (z : source.sharedA2.z7Submodule)
    (clean : CleanKAYZCopiesIndex source.sharedA2.n1 source.sharedA2.n2
      source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
      source.sharedA2.n6) :
    source.fourthCoefficientLiveMap A hnormal hUsup
        (Basis26.FourthRow.a7CoefficientLift
          A source.sharedA2 source.finePartition z)
        (Sum.inl clean) = 0 := by
  rw [source.fourthCoefficientLiveMap_apply_cleanLive A hnormal hUsup]
  let x :=
    (Basis26.FourthRow.a7CoefficientLift
      A source.sharedA2 source.finePartition z).1
  have hstep1 :
      FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
            source.finePartition) x = x := by
    dsimp only [x]
    exact Basis26.FourthRow.step1YAmbientShear_a7AmbientLift
      A source.sharedA2 source.finePartition z
  let uFix : FinePartition.FourthRowRank.PureLeftCoeff A :=
    Basis26.FourthRow.a7Step1PCorrection A source.sharedA2 source.finePartition z
  have hstep1P :
      FinePartition.Step1.step1AmbientShear A source.finePartition x =
        x + FinePartition.A11.AmbientShear.pureLeftAxisMap A U uFix := by
    dsimp only [x, uFix]
    exact Basis26.FourthRow.step1AmbientShear_a7AmbientLift
      A source.sharedA2 source.finePartition z
  let qFix : NormalForm.BlockCount.CoreQ A :=
    Basis26.FourthRow.a7Step1ZCorrection A source.sharedA2 source.finePartition z
  have hstep1Z :
      FinePartition.Step1.step1ZAmbientShear A U
          (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
            source.finePartition) x = x + Basis26.fullQAxisMap A U qFix := by
    dsimp only [x, qFix]
    exact Basis26.FourthRow.step1ZAmbientShear_a7AmbientLift
      A source.sharedA2 source.finePartition z
  change
    (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
      (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
        source.finePartition x))
        (Sum.inl (Sum.inl (Sum.inr clean))) = 0
  have hpre :
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
          source.finePartition x))
        (Sum.inl (Sum.inl (Sum.inr clean))) = 0 := by
    dsimp only [x]
    rw [source.sharedA2.fullA7SimultaneousCoordinateEquiv_apply_clean]
    change
      source.sharedA2.a7MatchedCoordinateEquiv source.finePartition
          (Basis26.FourthRow.a7FineMatchedInputMap A source.sharedA2
            source.finePartition hnormal hUsup z)
          (Sum.inl (Sum.inr clean)) = 0
    rw [source.sharedA2.a7MatchedCoordinateEquiv_apply_rest]
    rw [LinearMap.congr_fun
      (Basis26.FourthRow.a7FineMatchedInputMap_eq_sigma_add_z7
        A source.sharedA2 source.finePartition hnormal hUsup) z]
    simp only [LinearMap.add_apply, LinearMap.comp_apply,
      Finsupp.lmapDomain_apply, Finsupp.add_apply]
    change
      (Finsupp.mapDomain Sum.inl
        (Basis26.FourthRow.a7MatchedCoreSigmaMap
          A source.sharedA2 source.finePartition z))
          (Sum.inr (Sum.inl clean)) +
        (Finsupp.mapDomain (fun k => Sum.inr (Sum.inr k))
          (source.sharedA2.z7CoordinateBasis.repr z))
          (Sum.inr (Sum.inl clean)) = 0
    have hleft :
        (Finsupp.mapDomain Sum.inl
          (Basis26.FourthRow.a7MatchedCoreSigmaMap
            A source.sharedA2 source.finePartition z))
            ((Sum.inr (Sum.inl clean)) :
              FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index
                A source.sharedA2 source.finePartition) = 0 := by
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨k, hk⟩
      cases hk
    have hz7 :
        (Finsupp.mapDomain (fun k => Sum.inr (Sum.inr k))
          (source.sharedA2.z7CoordinateBasis.repr z))
            ((Sum.inr (Sum.inl clean)) :
              FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index
                A source.sharedA2 source.finePartition) = 0 := by
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨k, hk⟩
      cases hk
    exact (congrArg₂ (fun u v : F2 => u + v) hleft hz7).trans
      (add_zero 0)
  have hstep1Sheared :
      FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
            source.finePartition)
          (x + FinePartition.A11.AmbientShear.pureLeftAxisMap A U uFix) =
        x + FinePartition.A11.AmbientShear.pureLeftAxisMap A U uFix := by
    rw [map_add, hstep1,
      FinePartition.Step1.step1YAmbientShear_apply_pureLeftAxis]
  have hstep1ZSheared :
      FinePartition.Step1.step1ZAmbientShear A U
          (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
            source.finePartition)
          (x + FinePartition.A11.AmbientShear.pureLeftAxisMap A U uFix) =
        x + Basis26.fullQAxisMap A U qFix +
          FinePartition.A11.AmbientShear.pureLeftAxisMap A U uFix := by
    rw [map_add, hstep1Z,
      FinePartition.Step1.step1ZAmbientShear_apply_pureLeftAxis]
  have hpureLeftClean :
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
          source.finePartition
          (FinePartition.A11.AmbientShear.pureLeftAxisMap A U uFix)))
        (Sum.inl (Sum.inl (Sum.inr clean))) = 0 := by
    rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv_apply_pureLeftAxis
      A hnormal hUsup source.sharedA2 source.finePartition uFix]
    exact source.sharedA2.simultaneous_a7PureLeftFullCoordinateMap_apply_eq_zero
      source.finePartition uFix _
      (by intro u; simp [Basis26.PureLeft.simultaneousIndex])
  have hpreZ :
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
          source.finePartition
          (x + Basis26.fullQAxisMap A U qFix +
            FinePartition.A11.AmbientShear.pureLeftAxisMap A U uFix)))
        (Sum.inl (Sum.inl (Sum.inr clean))) = 0 := by
    rw [map_add, map_add, Finsupp.add_apply, map_add, map_add,
      Finsupp.add_apply, hpre,
      source.fullA7Coordinates_qAxis_clean_eq_zero A hnormal hUsup qFix clean,
      hpureLeftClean, add_zero, add_zero]
  have hcorrection :
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
          source.finePartition
          (FinePartition.A11.AmbientShear.fineA11AmbientNilpotent
            A source.finePartition
            (x + Basis26.fullQAxisMap A U qFix +
              FinePartition.A11.AmbientShear.pureLeftAxisMap A U uFix))))
        (Sum.inl (Sum.inl (Sum.inr clean))) = 0 := by
    have h := source.a7LiveCoordinate_nilpotent_eq_zero
      A hnormal hUsup
      (x + Basis26.fullQAxisMap A U qFix +
        FinePartition.A11.AmbientShear.pureLeftAxisMap A U uFix)
      (Sum.inl clean)
    unfold Basis26.Source.a7LiveCoordinate at h
    change source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (source.sharedA2.fullA7SimultaneousCoordinateEquiv
            source.finePartition
            (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
              source.finePartition
              (FinePartition.A11.AmbientShear.fineA11AmbientNilpotent
                A source.finePartition
                (x + Basis26.fullQAxisMap A U qFix +
                  FinePartition.A11.AmbientShear.pureLeftAxisMap A U uFix)))))
        (Sum.inr (Sum.inl clean)) = 0 at h
    rw [source.simultaneousStaticLiveCoordinateEquiv_apply_clean] at h
    exact h
  have hsplit :=
    source.sharedA2.fullBasisCoordinates_eq_preA11_add_correction
      A source.finePartition hnormal hUsup x
  rw [hstep1P, hstep1Sheared, hstep1ZSheared] at hsplit
  calc
    _ = (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
          (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
            source.finePartition
            (x + Basis26.fullQAxisMap A U qFix +
              FinePartition.A11.AmbientShear.pureLeftAxisMap A U uFix)))
            (Sum.inl (Sum.inl (Sum.inr clean))) +
        (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
          (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
            source.finePartition
            (FinePartition.A11.AmbientShear.fineA11AmbientNilpotent
              A source.finePartition
              (x + Basis26.fullQAxisMap A U qFix +
                FinePartition.A11.AmbientShear.pureLeftAxisMap A U uFix))))
            (Sum.inl (Sum.inl (Sum.inr clean))) := by
      exact congrArg
        (fun coordinates :
            source.sharedA2.fullA7SimultaneousCoefficientIndex
              source.finePartition →₀ F2 =>
          coordinates (Sum.inl (Sum.inl (Sum.inr clean))))
        hsplit
    _ = 0 := (congrArg₂ (fun u v : F2 => u + v)
      hpreZ hcorrection).trans (add_zero 0)

/-- The atoms of the head blocks `A₁, …, A₆` read the clean equation-(26) row at any clean
`K_{AYZ}` coordinate at which the `σ(y_{Φ₁,Φ₅})` tail vanishes. This generalizes
`Basis26.Source.fourthHeadAtom_apply_headLivePivot`, whose head-pivot hypothesis is replaced by
the tail vanishing. -/
theorem Basis26.Source.fourthHeadAtom_apply_cleanLive
    (row : Basis26.FourthRow.HeadIndex source.sharedA2)
    (clean : CleanKAYZCopiesIndex source.sharedA2.n1 source.sharedA2.n2
      source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
      source.sharedA2.n6)
    (htail : ∀ j : source.sharedA2.a2Index,
      Basis26.FourthRow.a2SigmaYTail A hnormal hUsup source.sharedA2 j
        (Sum.inl clean) = 0) :
    source.fourthHeadAtom A hnormal hUsup row (Sum.inr (Sum.inl clean)) =
      Basis26.FourthRow.cleanHeadRow A source.sharedA2 row clean := by
  rw [source.fourthHeadAtom_eq_residual_add_clean A hnormal hUsup]
  have hresidual :
      source.fourthHeadResidual A hnormal hUsup row
          (Sum.inr (Sum.inl clean)) = 0 := by
    have hstep1 :
        source.simultaneousStaticLiveCoordinateEquiv A
            (Finsupp.mapDomain
              (Function.Embedding.inl.trans Function.Embedding.inl)
              (Basis26.FourthRow.step1YCorrectionCoordinates A
                source.sharedA2 source.finePartition hnormal hUsup
                (Basis26.FourthRow.headA2Index A source.sharedA2 row)))
            (Sum.inr (Sum.inl clean)) = 0 := by
      rw [source.simultaneousStaticLiveCoordinateEquiv_apply_clean]
      exact Basis26.FourthRow.step1YCorrectionCoordinates_apply_clean
        A hnormal hUsup source.sharedA2 source.finePartition _ clean
    have ha11 :
        Basis26.FourthRow.a11CorrectionCoordinates A source.sharedA2
            source.finePartition hnormal hUsup
            (Basis26.FourthRow.headA2Index A source.sharedA2 row)
            (Sum.inl (Sum.inl (Sum.inr clean))) = 0 := by
      have h := source.a7LiveCoordinate_nilpotent_eq_zero
        A hnormal hUsup
        (source.sharedA2.a2CoefficientLift source.finePartition
          (Basis26.FourthRow.headA2Index A source.sharedA2 row))
        (Sum.inl clean)
      unfold Basis26.Source.a7LiveCoordinate at h
      change source.simultaneousStaticLiveCoordinateEquiv A
          (Finsupp.mapDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            (Basis26.FourthRow.a11CorrectionCoordinates A source.sharedA2
              source.finePartition hnormal hUsup
              (Basis26.FourthRow.headA2Index A source.sharedA2 row)))
          (Sum.inr (Sum.inl clean)) = 0 at h
      rw [source.simultaneousStaticLiveCoordinateEquiv_apply_clean] at h
      exact h
    have hstep1Z :
        source.simultaneousStaticLiveCoordinateEquiv A
            (Finsupp.mapDomain
              (Function.Embedding.inl.trans Function.Embedding.inl)
              (Basis26.FourthRow.step1ZCorrectionCoordinates A
                source.sharedA2 source.finePartition hnormal hUsup
                (Basis26.FourthRow.headA2Index A source.sharedA2 row)))
            (Sum.inr (Sum.inl clean)) = 0 := by
      rw [source.simultaneousStaticLiveCoordinateEquiv_apply_clean]
      exact Basis26.FourthRow.step1ZCorrectionCoordinates_apply_clean
        A hnormal hUsup source.sharedA2 source.finePartition _ _
    unfold Basis26.Source.fourthHeadResidual
    rw [Finsupp.mapDomain_add, map_add, Finsupp.add_apply, hstep1Z, add_zero]
    rw [Finsupp.mapDomain_add, map_add, Finsupp.add_apply]
    rw [source.simultaneousStaticLiveCoordinateEquiv_apply_clean]
    simp only [Finsupp.add_apply]
    rw [Basis26.FourthRow.a2SigmaCoordinates_apply_clean,
      Basis26.FourthRow.a2SigmaYTailCoordinates_apply_clean A hnormal hUsup,
      htail, add_zero, ha11, add_zero, hstep1]
    simp
    exact Basis26.FourthRow.step1PCorrectionCoordinates_apply_eq_zero
      A hnormal hUsup source.sharedA2 source.finePartition _ _
      (by intro u; simp [Basis26.PureLeft.simultaneousIndex])
  rw [Finsupp.add_apply, hresidual, zero_add]
  rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
    Finsupp.mapDomain_apply_of_injective Sum.inl_injective]

/-- Recovery of a fourth-source head coordinate at a clean coordinate that need not be a pivot.
If the `σ(y_{Φ₁,Φ₅})` tail vanishes at `clean` and the clean equation-(26) rows are a delta
there, evaluating an arbitrary complete fourth source at `clean` gives that head coordinate.
This generalizes `Basis26.Source.fourthSourceLiveMap_apply_headLivePivot`, with the two
head-pivot facts as hypotheses. -/
theorem Basis26.Source.fourthSourceLiveMap_apply_cleanLive
    (f : Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
      source.finePartition → F2)
    (clean : CleanKAYZCopiesIndex source.sharedA2.n1 source.sharedA2.n2
      source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
      source.sharedA2.n6)
    (head : Basis26.FourthRow.HeadIndex source.sharedA2)
    (htail : ∀ j : source.sharedA2.a2Index,
      Basis26.FourthRow.a2SigmaYTail A hnormal hUsup source.sharedA2 j
        (Sum.inl clean) = 0)
    (hrow : ∀ row : Basis26.FourthRow.HeadIndex source.sharedA2,
      Basis26.FourthRow.cleanHeadRow A source.sharedA2 row clean =
        if row = head then 1 else 0) :
    source.fourthSourceLiveMap A hnormal hUsup f (Sum.inl clean) =
      f (Sum.inl (Sum.inl head)) := by
  classical
  let b := Basis26.FourthRow.liveStaticCoefficientBasis
    source.sharedA2 source.finePartition
  let coefficient := b.equivFun.symm f
  let target :
      Basis26.FourthRow.CoefficientSplitIndex source.sharedA2
        source.finePartition :=
    Sum.inl (Sum.inl head)
  have hrepr (j : Basis26.FourthRow.CoefficientSplitIndex
      source.sharedA2 source.finePartition) :
      b.repr coefficient j = f j :=
    congrFun (b.equivFun.apply_symm_apply f) j
  have hbasis (j : Basis26.FourthRow.CoefficientSplitIndex
      source.sharedA2 source.finePartition) :
      source.fourthCoefficientLiveMap A hnormal hUsup (b j) (Sum.inl clean) =
        if j = target then 1 else 0 := by
    rcases j with (row | (range | deltaOne)) | (psi | rest)
    · have hsingle := congrFun
        (source.fourthSourceLiveMap_single_head A hnormal hUsup row)
        (Sum.inl clean)
      change source.fourthCoefficientLiveMap A hnormal hUsup
          (b.equivFun.symm (Pi.single (Sum.inl (Sum.inl row)) 1))
          (Sum.inl clean) =
        source.fourthHeadAtom A hnormal hUsup row
          (Sum.inr (Sum.inl clean)) at hsingle
      have hsource :
          b.equivFun.symm (Pi.single (Sum.inl (Sum.inl row)) 1) =
            b (Sum.inl (Sum.inl row)) := by
        simp
      rw [hsource] at hsingle
      rw [hsingle,
        source.fourthHeadAtom_apply_cleanLive A hnormal hUsup row clean htail,
        hrow row]
      simp [target]
    · rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_a7Range]
      rw [source.fourthCoefficientLiveMap_a7Lift_cleanLive_eq_zero
        A hnormal hUsup]
      simp [target]
    · rw [source.fourthCoefficientLiveMap_cleanLive_eq_zero_of_kernel
        A hnormal hUsup
        (hkernel :=
          Basis26.FourthRow.liveStaticCoefficientBasis_deltaOne_mem_fourthA2Kernel
            A source.sharedA2 source.finePartition deltaOne)]
      simp [target]
    · rw [Basis26.FourthRow.liveStaticCoefficientBasis_apply_a7Kernel]
      rw [source.fourthCoefficientLiveMap_a7Lift_cleanLive_eq_zero
        A hnormal hUsup]
      simp [target]
    · rw [source.fourthCoefficientLiveMap_cleanLive_eq_zero_of_kernel
        A hnormal hUsup
        (hkernel :=
          Basis26.FourthRow.liveStaticCoefficientBasis_staticRest_mem_fourthA2Kernel
            A source.sharedA2 source.finePartition rest)]
      simp [target]
  change source.fourthCoefficientLiveMap A hnormal hUsup coefficient
      (Sum.inl clean) = f target
  calc
    _ = source.fourthCoefficientLiveMap A hnormal hUsup
          (∑ j, (b.repr coefficient) j • b j) (Sum.inl clean) := by
      exact congrArg
        (fun x => source.fourthCoefficientLiveMap A hnormal hUsup x
          (Sum.inl clean))
        (b.sum_repr coefficient).symm
    _ = ∑ j, (b.repr coefficient) j •
          source.fourthCoefficientLiveMap A hnormal hUsup (b j)
            (Sum.inl clean) := by
      rw [map_sum]
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply]
    _ = ∑ j, (b.repr coefficient) j • (if j = target then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hbasis j]
    _ = b.repr coefficient target := by
      simp
    _ = f target := hrepr target

end CleanReadout

section SigmaSupport

variable {l : ℕ} {idx : Fin (l + 1)}
  {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}

/-- A pure `K4` frequency has no fourth-row sigma at the clean `Z1` copy. `Z1` is not one of the
six head pivots (the fifth block is pivoted on `Z5`), but the `σ(y_{Φ₁,Φ₅})` tail of
equations (19)/(20) is a pure `y` vector, so it vanishes at every `z` copy, and the clean
equation-(26) row of the first block reads `z₁` with coefficient one, as in `eq29ClearedT4`. -/
theorem MainTheorem.Eq30.fourthSigmaMap_k4_cleanZ1_eq_zero
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (fourth : Basis26.FourthRow.K4Index
      data.source.sharedA2 data.source.finePartition → F2)
    (k : Fin data.source.sharedA2.n1) :
    data.source.fourthSigmaMap A hnormal data.hUsup
        (Sum.elim fourth 0) (Sum.inl (cleanKAYZ_Z1Index k)) = 0 := by
  unfold Basis26.Source.fourthSigmaMap
  rw [LinearMap.sub_apply]
  change
    data.source.fourthSourceLiveMap A hnormal data.hUsup
          (Sum.elim fourth 0) (Sum.inl (cleanKAYZ_Z1Index k)) -
        data.source.fourthCleanSourceMap A
          (Sum.elim fourth 0) (Sum.inl (cleanKAYZ_Z1Index k)) = 0
  rw [data.source.fourthSourceLiveMap_apply_cleanLive A hnormal data.hUsup
    (Sum.elim fourth 0) (cleanKAYZ_Z1Index k)
    (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl k)))))
    (fun j => Basis26.FourthRow.a2SigmaYTail_apply_cleanZ1
      A hnormal data.hUsup data.source.sharedA2 j k)
    (fun row => Basis26.FourthRow.cleanHeadRow_apply_cleanZ1
      A data.source.sharedA2 row k)]
  change fourth (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl k)))))) -
    data.source.clearedFourthMap A fourth
      (Sum.inl (cleanKAYZ_Z1Index k)) = 0
  rw [data.source.clearedFourthMap_eq_k4]
  rw [← dualFrequencyAction_eq_linearMap_apply]
  rw [dualFrequencyAction_eq29ClearedK4Map]
  simp [eq29ClearedT4, cleanKVariableAssignmentEquiv,
    cleanKAYZAssignmentEquiv, cleanKAYZ_Z1Index, eq29ClearedK4_W1]

/-- A pure `K4` frequency has no fourth-row sigma at the clean `Z3` copy. -/
theorem MainTheorem.Eq30.fourthSigmaMap_k4_cleanZ3_eq_zero
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (fourth : Basis26.FourthRow.K4Index
      data.source.sharedA2 data.source.finePartition → F2)
    (k : Fin data.source.sharedA2.n3) :
    data.source.fourthSigmaMap A hnormal data.hUsup
        (Sum.elim fourth 0) (Sum.inl (cleanKAYZ_Z3Index k)) = 0 := by
  unfold Basis26.Source.fourthSigmaMap
  rw [LinearMap.sub_apply]
  change
    data.source.fourthSourceLiveMap A hnormal data.hUsup
          (Sum.elim fourth 0) (Sum.inl (cleanKAYZ_Z3Index k)) -
        data.source.fourthCleanSourceMap A
          (Sum.elim fourth 0) (Sum.inl (cleanKAYZ_Z3Index k)) = 0
  rw [data.source.fourthSourceLiveMap_apply_cleanLive A hnormal data.hUsup
    (Sum.elim fourth 0) (cleanKAYZ_Z3Index k)
    (Sum.inl (Sum.inl (Sum.inl (Sum.inr k))))
    (fun j => Basis26.FourthRow.a2SigmaYTail_apply_cleanZ3
      A hnormal data.hUsup data.source.sharedA2 j k)
    (fun row => Basis26.FourthRow.cleanHeadRow_apply_cleanZ3
      A data.source.sharedA2 row k)]
  change fourth (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr k))))) -
    data.source.clearedFourthMap A fourth
      (Sum.inl (cleanKAYZ_Z3Index k)) = 0
  rw [data.source.clearedFourthMap_eq_k4]
  rw [← dualFrequencyAction_eq_linearMap_apply]
  rw [dualFrequencyAction_eq29ClearedK4Map]
  simp [eq29ClearedT4, cleanKVariableAssignmentEquiv,
    cleanKAYZAssignmentEquiv, cleanKAYZ_Z3Index, eq29ClearedK4_Z3]

/-- A pure `K4` frequency has no fourth-row sigma at the `A₇`-range pivot `Z0`. Here the
recovery is `Basis26.Source.fourthSourceLiveMap_apply_a7RangeZ`, and `eq29ClearedT4` puts
exactly the `Q₀` coefficient on `z_{Ψ7a}`. -/
theorem MainTheorem.Eq30.fourthSigmaMap_k4_a7RangeZ_eq_zero
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (fourth : Basis26.FourthRow.K4Index
      data.source.sharedA2 data.source.finePartition → F2)
    (k : Fin data.source.a7Rank) :
    data.source.fourthSigmaMap A hnormal data.hUsup
        (Sum.elim fourth 0) (Sum.inr (cleanKPQ_Z0Index k)) = 0 := by
  unfold Basis26.Source.fourthSigmaMap
  rw [LinearMap.sub_apply]
  change
    data.source.fourthSourceLiveMap A hnormal data.hUsup
          (Sum.elim fourth 0) (Sum.inr (cleanKPQ_Z0Index k)) -
        data.source.fourthCleanSourceMap A
          (Sum.elim fourth 0) (Sum.inr (cleanKPQ_Z0Index k)) = 0
  rw [data.source.fourthSourceLiveMap_apply_a7RangeZ A hnormal data.hUsup]
  change fourth (Sum.inr (Sum.inl k)) -
    data.source.clearedFourthMap A fourth
      (Sum.inr (cleanKPQ_Z0Index k)) = 0
  rw [data.source.clearedFourthMap_eq_k4]
  rw [← dualFrequencyAction_eq_linearMap_apply]
  rw [dualFrequencyAction_eq29ClearedK4Map]
  simp [eq29ClearedT4, cleanKVariableAssignmentEquiv,
    cleanKPQAssignmentEquiv, cleanKPQ_Z0Index, eq29ClearedK4_Q0]

/-! ## The four shared K2 slots of the Lemma 7.3 role split

`Eq29.PaperFrequency.productEquivTermTwoRoles` splits the seven K2 source
slots into the *shared* roles `(W, Z, P, Q)` — sitting at the targets
`Z₁, Z₃, Z₅, Z₀` — and the *residual* roles `(S, D, X)` — at `Q₀, Q₀'', Q₁`.
The four lemmas below say the K4 residual shift misses every shared slot,
which is exactly what the sigma-clearing sum reindex of Lemma 7.3 needs.
-/

/-- The K4 residual creates no K2 shift at the shared `W` slot (target `Z₁`). -/
theorem MainTheorem.Eq30.secondResidualSourceShift_k4_z1_eq_zero
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (fourth : Basis26.FourthRow.K4Index
      data.source.sharedA2 data.source.finePartition → F2)
    (i : Fin data.source.sharedA2.n1) :
    MainTheorem.Eq30.secondResidualSourceShift data hnormal
        (Sum.elim fourth 0) (eq29ClearedK2_Z1 i) = 0 := by
  change
    (data.source.fourthSigmaMap A hnormal data.hUsup)
          (Sum.elim fourth 0) (Sum.inl (cleanKAYZ_Z1Index i)) +
        (data.source.a4YCorrection A hnormal data.hUsup)
          ((data.source.fourthSourceLiveMap A hnormal data.hUsup)
            (Sum.elim fourth 0))
          (Sum.inl (cleanKAYZ_Z1Index i)) = 0
  rw [MainTheorem.Eq30.fourthSigmaMap_k4_cleanZ1_eq_zero data hnormal fourth i,
    zero_add]
  apply MainTheorem.Eq30.a4YCorrection_apply_of_notMem_yLiveTarget_range

/-- The K4 residual creates no K2 shift at the shared `Z` slot (target `Z₃`). -/
theorem MainTheorem.Eq30.secondResidualSourceShift_k4_z3_eq_zero
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (fourth : Basis26.FourthRow.K4Index
      data.source.sharedA2 data.source.finePartition → F2)
    (i : Fin data.source.sharedA2.n3) :
    MainTheorem.Eq30.secondResidualSourceShift data hnormal
        (Sum.elim fourth 0) (eq29ClearedK2_Z3 i) = 0 := by
  change
    (data.source.fourthSigmaMap A hnormal data.hUsup)
          (Sum.elim fourth 0) (Sum.inl (cleanKAYZ_Z3Index i)) +
        (data.source.a4YCorrection A hnormal data.hUsup)
          ((data.source.fourthSourceLiveMap A hnormal data.hUsup)
            (Sum.elim fourth 0))
          (Sum.inl (cleanKAYZ_Z3Index i)) = 0
  rw [MainTheorem.Eq30.fourthSigmaMap_k4_cleanZ3_eq_zero data hnormal fourth i,
    zero_add]
  apply MainTheorem.Eq30.a4YCorrection_apply_of_notMem_yLiveTarget_range

/-- The K4 residual creates no K2 shift at the shared `P` slot (target `Z₅`). `Z₅` is the fifth
head pivot, so this is `MainTheorem.Eq30.fourthSigmaMap_k4_head_eq_zero`. -/
theorem MainTheorem.Eq30.secondResidualSourceShift_k4_z5_eq_zero
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (fourth : Basis26.FourthRow.K4Index
      data.source.sharedA2 data.source.finePartition → F2)
    (i : Fin data.source.sharedA2.n5) :
    MainTheorem.Eq30.secondResidualSourceShift data hnormal
        (Sum.elim fourth 0) (eq29ClearedK2_Z5 i) = 0 := by
  change
    (data.source.fourthSigmaMap A hnormal data.hUsup)
          (Sum.elim fourth 0) (Sum.inl (cleanKAYZ_Z5Index i)) +
        (data.source.a4YCorrection A hnormal data.hUsup)
          ((data.source.fourthSourceLiveMap A hnormal data.hUsup)
            (Sum.elim fourth 0))
          (Sum.inl (cleanKAYZ_Z5Index i)) = 0
  have hsigma :
      (data.source.fourthSigmaMap A hnormal data.hUsup)
          (Sum.elim fourth 0) (Sum.inl (cleanKAYZ_Z5Index i)) = 0 := by
    simpa [Basis26.Source.fourthHeadLivePivot,
      Basis26.FourthRow.headCleanPivot] using
      MainTheorem.Eq30.fourthSigmaMap_k4_head_eq_zero data hnormal fourth
        (Sum.inl (Sum.inr i))
  rw [hsigma, zero_add]
  apply MainTheorem.Eq30.a4YCorrection_apply_of_notMem_yLiveTarget_range

/-- The K4 residual creates no K2 shift at the shared `Q` slot (target `Z₀`). -/
theorem MainTheorem.Eq30.secondResidualSourceShift_k4_z0_eq_zero
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (fourth : Basis26.FourthRow.K4Index
      data.source.sharedA2 data.source.finePartition → F2)
    (i : Fin data.source.a7Rank) :
    MainTheorem.Eq30.secondResidualSourceShift data hnormal
        (Sum.elim fourth 0) (eq29ClearedK2_Z0 i) = 0 := by
  change
    (data.source.fourthSigmaMap A hnormal data.hUsup)
          (Sum.elim fourth 0) (Sum.inr (cleanKPQ_Z0Index i)) +
        (data.source.a4YCorrection A hnormal data.hUsup)
          ((data.source.fourthSourceLiveMap A hnormal data.hUsup)
            (Sum.elim fourth 0))
          (Sum.inr (cleanKPQ_Z0Index i)) = 0
  rw [MainTheorem.Eq30.fourthSigmaMap_k4_a7RangeZ_eq_zero data hnormal fourth i,
    zero_add]
  apply MainTheorem.Eq30.a4YCorrection_apply_of_notMem_yLiveTarget_range

/-! ## The K2 residual shift itself, and its dual action

`Eq29.residualShift2 … (fourthK4ResidualAfterThirdShear …)` is definitionally
`MainTheorem.Eq30.secondResidualSourceShift` precomposed with `Sum.elimZeroRight`,
exactly as in the K3 case
(`MainTheorem.Eq30.residualShift3_fourthK4ResidualAfterThirdShear_eq_zero`).
-/

/-- A dual frequency action vanishes at a coordinate at which the coefficient
map kills every basis vector. -/
theorem dualFrequencyAction_apply_eq_zero_of_column
    {κ : Type*} {ι : Type*} {V : Type*}
    [Fintype κ] [DecidableEq κ] [AddCommMonoid V] [Module F2 V]
    (M : (κ → F2) →ₗ[F2] (ι → F2)) (T : κ → V) (i : ι)
    (h : ∀ k : κ, M (Pi.single k 1) i = 0) :
    dualFrequencyAction M T i = 0 := by
  unfold dualFrequencyAction
  refine Finset.sum_eq_zero ?_
  intro k _
  rw [h k, zero_smul]

variable (data : Basis26.NormalForm A)
  (hnormal : ∀ s : Fin 4,
    (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)

/-- The K2 residual shift has no `Z₁` column. -/
theorem MainTheorem.Eq30.residualShift2_k4_z1_eq_zero
    (w : Eq29.ClearedK4Index data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.sharedA2.n3
      data.source.sharedA2.n4 data.source.sharedA2.n5
      data.source.sharedA2.n6 data.source.a7Rank
      data.source.delta1Count → F2)
    (i : Fin data.source.sharedA2.n1) :
    Eq29.residualShift2 data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count
        (MainTheorem.Eq30.fourthK4ResidualAfterThirdShear data hnormal) w
        (eq29ClearedK2_Z1 i) = 0 := by
  have h :=
    MainTheorem.Eq30.secondResidualSourceShift_k4_z1_eq_zero data hnormal w i
  unfold MainTheorem.Eq30.secondResidualSourceShift at h
  unfold Eq29.residualShift2 Eq29.residualShiftTriple
    MainTheorem.Eq30.fourthK4ResidualAfterThirdShear
  simp only [LinearMap.comp_apply]
  exact h

/-- The K2 residual shift has no `Z₃` column. -/
theorem MainTheorem.Eq30.residualShift2_k4_z3_eq_zero
    (w : Eq29.ClearedK4Index data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.sharedA2.n3
      data.source.sharedA2.n4 data.source.sharedA2.n5
      data.source.sharedA2.n6 data.source.a7Rank
      data.source.delta1Count → F2)
    (i : Fin data.source.sharedA2.n3) :
    Eq29.residualShift2 data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count
        (MainTheorem.Eq30.fourthK4ResidualAfterThirdShear data hnormal) w
        (eq29ClearedK2_Z3 i) = 0 := by
  have h :=
    MainTheorem.Eq30.secondResidualSourceShift_k4_z3_eq_zero data hnormal w i
  unfold MainTheorem.Eq30.secondResidualSourceShift at h
  unfold Eq29.residualShift2 Eq29.residualShiftTriple
    MainTheorem.Eq30.fourthK4ResidualAfterThirdShear
  simp only [LinearMap.comp_apply]
  exact h

/-- The K2 residual shift has no `Z₅` column. -/
theorem MainTheorem.Eq30.residualShift2_k4_z5_eq_zero
    (w : Eq29.ClearedK4Index data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.sharedA2.n3
      data.source.sharedA2.n4 data.source.sharedA2.n5
      data.source.sharedA2.n6 data.source.a7Rank
      data.source.delta1Count → F2)
    (i : Fin data.source.sharedA2.n5) :
    Eq29.residualShift2 data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count
        (MainTheorem.Eq30.fourthK4ResidualAfterThirdShear data hnormal) w
        (eq29ClearedK2_Z5 i) = 0 := by
  have h :=
    MainTheorem.Eq30.secondResidualSourceShift_k4_z5_eq_zero data hnormal w i
  unfold MainTheorem.Eq30.secondResidualSourceShift at h
  unfold Eq29.residualShift2 Eq29.residualShiftTriple
    MainTheorem.Eq30.fourthK4ResidualAfterThirdShear
  simp only [LinearMap.comp_apply]
  exact h

/-- The K2 residual shift has no `Z₀` column. -/
theorem MainTheorem.Eq30.residualShift2_k4_z0_eq_zero
    (w : Eq29.ClearedK4Index data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.sharedA2.n3
      data.source.sharedA2.n4 data.source.sharedA2.n5
      data.source.sharedA2.n6 data.source.a7Rank
      data.source.delta1Count → F2)
    (i : Fin data.source.a7Rank) :
    Eq29.residualShift2 data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6 data.source.a7Rank
        data.source.a7ComplementCount data.source.delta1Count
        (MainTheorem.Eq30.fourthK4ResidualAfterThirdShear data hnormal) w
        (eq29ClearedK2_Z0 i) = 0 := by
  have h :=
    MainTheorem.Eq30.secondResidualSourceShift_k4_z0_eq_zero data hnormal w i
  unfold MainTheorem.Eq30.secondResidualSourceShift at h
  unfold Eq29.residualShift2 Eq29.residualShiftTriple
    MainTheorem.Eq30.fourthK4ResidualAfterThirdShear
  simp only [LinearMap.comp_apply]
  exact h

/-- The K4 residual frequency shift vanishes at the four shared K2 slots `Z₁, Z₃, Z₅, Z₀`. This
is the support fact used in the sigma-clearing reindexing of Lemma 7.3. -/
theorem MainTheorem.Eq30.dualFrequencyAction_residualShift2_shared_eq_zero
    {V : Type*} [AddCommGroup V] [Module F2 V]
    (T : Eq29.ClearedK4Index data.source.sharedA2.n1
      data.source.sharedA2.n2 data.source.sharedA2.n3
      data.source.sharedA2.n4 data.source.sharedA2.n5
      data.source.sharedA2.n6 data.source.a7Rank
      data.source.delta1Count → V) :
    (∀ i : Fin data.source.sharedA2.n1,
        dualFrequencyAction
          (Eq29.residualShift2 data.source.sharedA2.n1 data.source.sharedA2.n2
            data.source.sharedA2.n3 data.source.sharedA2.n4
            data.source.sharedA2.n5 data.source.sharedA2.n6
            data.source.a7Rank data.source.a7ComplementCount
            data.source.delta1Count
            (MainTheorem.Eq30.fourthK4ResidualAfterThirdShear data hnormal))
          T (eq29ClearedK2_Z1 i) = 0) ∧
      (∀ i : Fin data.source.sharedA2.n3,
        dualFrequencyAction
          (Eq29.residualShift2 data.source.sharedA2.n1 data.source.sharedA2.n2
            data.source.sharedA2.n3 data.source.sharedA2.n4
            data.source.sharedA2.n5 data.source.sharedA2.n6
            data.source.a7Rank data.source.a7ComplementCount
            data.source.delta1Count
            (MainTheorem.Eq30.fourthK4ResidualAfterThirdShear data hnormal))
          T (eq29ClearedK2_Z3 i) = 0) ∧
      (∀ i : Fin data.source.sharedA2.n5,
        dualFrequencyAction
          (Eq29.residualShift2 data.source.sharedA2.n1 data.source.sharedA2.n2
            data.source.sharedA2.n3 data.source.sharedA2.n4
            data.source.sharedA2.n5 data.source.sharedA2.n6
            data.source.a7Rank data.source.a7ComplementCount
            data.source.delta1Count
            (MainTheorem.Eq30.fourthK4ResidualAfterThirdShear data hnormal))
          T (eq29ClearedK2_Z5 i) = 0) ∧
      (∀ i : Fin data.source.a7Rank,
        dualFrequencyAction
          (Eq29.residualShift2 data.source.sharedA2.n1 data.source.sharedA2.n2
            data.source.sharedA2.n3 data.source.sharedA2.n4
            data.source.sharedA2.n5 data.source.sharedA2.n6
            data.source.a7Rank data.source.a7ComplementCount
            data.source.delta1Count
            (MainTheorem.Eq30.fourthK4ResidualAfterThirdShear data hnormal))
          T (eq29ClearedK2_Z0 i) = 0) := by
  classical
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · exact dualFrequencyAction_apply_eq_zero_of_column _ T _
      (fun k => MainTheorem.Eq30.residualShift2_k4_z1_eq_zero data hnormal _ i)
  · exact dualFrequencyAction_apply_eq_zero_of_column _ T _
      (fun k => MainTheorem.Eq30.residualShift2_k4_z3_eq_zero data hnormal _ i)
  · exact dualFrequencyAction_apply_eq_zero_of_column _ T _
      (fun k => MainTheorem.Eq30.residualShift2_k4_z5_eq_zero data hnormal _ i)
  · exact dualFrequencyAction_apply_eq_zero_of_column _ T _
      (fun k => MainTheorem.Eq30.residualShift2_k4_z0_eq_zero data hnormal _ i)

end SigmaSupport

end Grassmann.Pseudorandom
