import Grassmann.Pseudorandom.Eq30.FourthSource.HeadReadout
import Grassmann.Pseudorandom.Eq30.FourthPsi.Readout

/-!
# Fourth-source coefficients vanish at the head pivots

Part of the `M₄` side of equation (30) in §7 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006), for the normal form of §5.5. The
clean `K_{AYZ}` head pivots are the live `a`, `y`, `z` coordinates (`CleanKAYZIndex`) of the head
blocks `A₁ … A₆`, the first six Lemma A.2 families of basis (19); they read only the first six
fourth-source coordinates. This file proves that every coefficient in the post-A2 kernel
`NormalForm.BlockCount.fourthA2Kernel` (the fourth-row coefficient vectors left after removing
the seven Lemma A.2 blocks, spanned by lifts of `A₈ … A₁₃`)
(`fourthCoefficientLiveMap_headPivot_eq_zero_of_kernel`) and every coefficient lifted from the
seventh block `A₇` (`fourthCoefficientLiveMap_a7Lift_headPivot_eq_zero`) reads zero at these
pivots, including the `A₁₁` shear of §5.5 Step 3. A *pre-A11* coordinate is read before that
shear; the Step-1 `p`, `y`, `z` clauses are the parts of §5.5 Step 1 that absorb variables into
the `p`, `y` and `z` pivots.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- `fourthCoefficientLiveMap` at the clean head pivot `fourthHeadLivePivot head` is the
coordinate of the coefficient at the clean `a`/`y`/`z` pivot `headCleanPivot head`, read in the
simultaneous basis-(26) coordinates. -/
theorem Basis26.Source.fourthCoefficientLiveMap_apply_headLivePivot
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
    (coefficient :
      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
        A hPairDis)
    (head : Basis26.FourthRow.HeadIndex source.sharedA2) :
    source.fourthCoefficientLiveMap A hnormal hUsup coefficient
        (source.fourthHeadLivePivot head) =
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
          source.finePartition coefficient.1))
        (Sum.inl (Sum.inl (Sum.inr
          (Basis26.FourthRow.headCleanPivot source.sharedA2 head)))) := by
  change source.simultaneousStaticLiveCoordinateEquiv A
      (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
        (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
          (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
            source.finePartition coefficient.1)))
      (Sum.inr (Sum.inl
        (Basis26.FourthRow.headCleanPivot source.sharedA2 head))) = _
  exact source.simultaneousStaticLiveCoordinateEquiv_apply_clean A _ _

/-- A pure-left axis vector has zero pre-A11 coordinate at every clean
`K_{AYZ}` copy: the chart sends it entirely into the pure-left `P`-copy
slots. Hence the clean head pivots do not see the vector by which the Step-1 `p` clause moves a
coefficient. -/
theorem Basis26.Source.fullA7Coordinates_pureLeftAxis_clean_eq_zero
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
    (clean : Fourier.NormalForm.CleanKAYZCopiesIndex
      source.sharedA2.n1 source.sharedA2.n2 source.sharedA2.n3
      source.sharedA2.n4 source.sharedA2.n5 source.sharedA2.n6) :
    (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
      (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
        source.finePartition
        (FinePartition.A11.AmbientShear.pureLeftAxisMap A U v)))
      (Sum.inl (Sum.inl (Sum.inr clean))) = 0 := by
  rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv_apply_pureLeftAxis
    A hnormal hUsup source.sharedA2 source.finePartition v]
  exact source.sharedA2.simultaneous_a7PureLeftFullCoordinateMap_apply_eq_zero
    source.finePartition v _
    (by intro u; simp [Basis26.PureLeft.simultaneousIndex])

/-- Every coefficient in the post-A2 kernel has zero `fourthCoefficientLiveMap` readout at
every clean `K_{AYZ}` head pivot. -/
theorem Basis26.Source.fourthCoefficientLiveMap_headPivot_eq_zero_of_kernel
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
    (coefficient :
      NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule
        A hPairDis)
    (hkernel :
      coefficient ∈ NormalForm.BlockCount.fourthA2Kernel A hPairDis)
    (head : Basis26.FourthRow.HeadIndex source.sharedA2) :
    source.fourthCoefficientLiveMap A hnormal hUsup coefficient
        (source.fourthHeadLivePivot head) = 0 := by
  -- The `p` clause of TR18-006 §5.5 Step 1 does not fix a post-A2-kernel
  -- coefficient (its core-`p` content need not vanish); it moves it by a
  -- pure-left vector, which `fullA7Coordinates_pureLeftAxis_clean_eq_zero`
  -- shows the clean head pivots cannot see.  The A.2 projection, and hence
  -- both remaining Step-1 clauses, are blind to that move.
  have ha2 :
      NormalForm.Assembly.generatedFactorFirstThreeA2Projection A U
          (FinePartition.Step1.step1AmbientShear A source.finePartition
            coefficient.1) = 0 := by
    rw [FinePartition.Step1.a2Projection_step1AmbientShear]
    exact Basis26.FourthRow.a2Projection_eq_zero_of_mem_fourthA2Kernel
      (U := U) A coefficient hkernel
  have hstep1 :
      FinePartition.Step1.step1YAmbientShear A U
          (FinePartition.Step1.step1YSupportedCorrection source.sharedA2
            source.finePartition)
          (FinePartition.Step1.step1AmbientShear A source.finePartition
            coefficient.1) =
        FinePartition.Step1.step1AmbientShear A source.finePartition
          coefficient.1 := by
    apply FinePartition.Step1.step1YAmbientShear_eq_self_of_a2Projection_eq_zero
    exact ha2
  have hstep1Z :
      FinePartition.Step1.step1ZAmbientShear A U
          (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
            source.finePartition)
          (FinePartition.Step1.step1AmbientShear A source.finePartition
            coefficient.1) =
        FinePartition.Step1.step1AmbientShear A source.finePartition
          coefficient.1 := by
    apply FinePartition.Step1.step1ZAmbientShear_eq_self_of_a2Projection_eq_zero
    exact ha2
  rw [source.fourthCoefficientLiveMap_apply_headLivePivot A hnormal hUsup]
  have hdecomp :=
    source.sharedA2.fullBasisCoordinates_eq_preA11_add_correction
      A source.finePartition hnormal hUsup coefficient.1
  rw [hstep1, hstep1Z] at hdecomp
  rw [hdecomp]
  rw [Finsupp.add_apply]
  have hpreRaw :
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
          source.finePartition coefficient.1))
        (Sum.inl (Sum.inl (Sum.inr
          (Basis26.FourthRow.headCleanPivot source.sharedA2 head)))) = 0 := by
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
        (Sum.inl (Sum.inl (Sum.inr
          (Basis26.FourthRow.headCleanPivot source.sharedA2 head)))) = 0 := by
    rw [FinePartition.Step1.step1AmbientShear_apply, map_add, map_add,
      Finsupp.add_apply, hpreRaw,
      source.fullA7Coordinates_pureLeftAxis_clean_eq_zero A hnormal hUsup _ _,
      add_zero]
  have hcorrection :
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
          source.finePartition
          (FinePartition.A11.AmbientShear.fineA11AmbientNilpotent
            A source.finePartition
            (FinePartition.Step1.step1AmbientShear A source.finePartition
              coefficient.1))))
        (Sum.inl (Sum.inl (Sum.inr
          (Basis26.FourthRow.headCleanPivot source.sharedA2 head)))) = 0 := by
    have h := source.a7LiveCoordinate_nilpotent_eq_zero
      A hnormal hUsup
      (FinePartition.Step1.step1AmbientShear A source.finePartition
        coefficient.1)
      (source.fourthHeadLivePivot head)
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
        (Sum.inr (Sum.inl
          (Basis26.FourthRow.headCleanPivot source.sharedA2 head))) = 0 at h
    rw [source.simultaneousStaticLiveCoordinateEquiv_apply_clean] at h
    exact h
  rw [hpre, hcorrection, add_zero]

/-- A core-`q` axis vector has zero pre-A11 coordinate at every clean `K_{AYZ}`
copy: the `q` axis reads entirely into the matched `Q` head block. -/
theorem Basis26.Source.fullA7Coordinates_qAxis_clean_eq_zero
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
    (q : NormalForm.BlockCount.CoreQ A)
    (clean : Fourier.NormalForm.CleanKAYZCopiesIndex
      source.sharedA2.n1 source.sharedA2.n2 source.sharedA2.n3
      source.sharedA2.n4 source.sharedA2.n5 source.sharedA2.n6) :
    (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
      (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
        source.finePartition (Basis26.fullQAxisMap A U q)))
      (Sum.inl (Sum.inl (Sum.inr clean))) = 0 := by
  have hq :=
    source.sharedA2.postStep1Basis26CoordinateEquiv_apply_qAxis A hnormal hUsup
      source.finePartition q
  rw [FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply, Basis26.ambientShear_apply_qAxis] at hq
  rw [hq]
  unfold FinePartition.SevenBlockData.a7QFullCoordinateMap
  simp only [LinearMap.comp_apply]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨qHead, hqHead⟩
  rcases qHead with deltaZero | nonDelta <;>
    simp [FinePartition.SevenBlockData.a7QHeadTargetIndex,
      FinePartition.SevenBlockData.a7QNonDeltaRestIndex] at hqHead

/-- Every coefficient lifted from the seventh Lemma A.2 block `A₇` has zero
`fourthCoefficientLiveMap` readout at every clean `K_{AYZ}` head pivot. -/
theorem Basis26.Source.fourthCoefficientLiveMap_a7Lift_headPivot_eq_zero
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
    (z : source.sharedA2.z7Submodule)
    (head : Basis26.FourthRow.HeadIndex source.sharedA2) :
    source.fourthCoefficientLiveMap A hnormal hUsup
        (Basis26.FourthRow.a7CoefficientLift
          A source.sharedA2 source.finePartition z)
        (source.fourthHeadLivePivot head) = 0 := by
  rw [source.fourthCoefficientLiveMap_apply_headLivePivot A hnormal hUsup]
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
  -- TR18-006 §5.5 Step 1's `z` clause moves the `A₇` lift by one core `q`
  -- vector; that vector reads entirely into the matched `Q` head, so it does
  -- not reach the clean `K_{AYZ}` head pivot.
  let qFix : NormalForm.BlockCount.CoreQ A :=
    Basis26.FourthRow.a7Step1ZCorrection A source.sharedA2 source.finePartition z
  have hstep1Z :
      FinePartition.Step1.step1ZAmbientShear A U
          (FinePartition.Step1.step1ZSupportedCorrection source.sharedA2
            source.finePartition) x = x + Basis26.fullQAxisMap A U qFix := by
    dsimp only [x, qFix]
    exact Basis26.FourthRow.step1ZAmbientShear_a7AmbientLift
      A source.sharedA2 source.finePartition z
  -- TR18-006 §5.5 Step 1's `p` clause moves the `A₇` lift by one pure-left
  -- vector — the `σ(p, u)` tail of `A₇ = {z_k + σ(p, u)}`.  Both remaining
  -- clauses fix that vector, and the clean `K_{AYZ}` head pivot cannot see it.
  let uFix : FinePartition.FourthRowRank.PureLeftCoeff A :=
    Basis26.FourthRow.a7Step1PCorrection A source.sharedA2 source.finePartition z
  have hstep1P :
      FinePartition.Step1.step1AmbientShear A source.finePartition x =
        x + FinePartition.A11.AmbientShear.pureLeftAxisMap A U uFix := by
    dsimp only [x, uFix]
    exact Basis26.FourthRow.step1AmbientShear_a7AmbientLift
      A source.sharedA2 source.finePartition z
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
  change
    (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
      (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
        source.finePartition x))
        (Sum.inl (Sum.inl (Sum.inr
          (Basis26.FourthRow.headCleanPivot source.sharedA2 head)))) = 0
  have hpre :
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
          source.finePartition x))
        (Sum.inl (Sum.inl (Sum.inr
          (Basis26.FourthRow.headCleanPivot source.sharedA2 head)))) = 0 := by
    dsimp only [x]
    rw [source.sharedA2.fullA7SimultaneousCoordinateEquiv_apply_clean]
    change
      source.sharedA2.a7MatchedCoordinateEquiv source.finePartition
          (Basis26.FourthRow.a7FineMatchedInputMap A source.sharedA2
            source.finePartition hnormal hUsup z)
          (Sum.inl (Sum.inr
            (Basis26.FourthRow.headCleanPivot source.sharedA2 head))) = 0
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
          (Sum.inr (Sum.inl
            (Basis26.FourthRow.headCleanPivot source.sharedA2 head))) +
        (Finsupp.mapDomain (fun k => Sum.inr (Sum.inr k))
          (source.sharedA2.z7CoordinateBasis.repr z))
          (Sum.inr (Sum.inl
            (Basis26.FourthRow.headCleanPivot source.sharedA2 head))) = 0
    have hleft :
        (Finsupp.mapDomain Sum.inl
          (Basis26.FourthRow.a7MatchedCoreSigmaMap
            A source.sharedA2 source.finePartition z))
            ((Sum.inr (Sum.inl
              (Basis26.FourthRow.headCleanPivot source.sharedA2 head))) :
              FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index
                A source.sharedA2 source.finePartition) = 0 := by
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨k, hk⟩
      cases hk
    have hz7 :
        (Finsupp.mapDomain (fun k => Sum.inr (Sum.inr k))
          (source.sharedA2.z7CoordinateBasis.repr z))
            ((Sum.inr (Sum.inl
              (Basis26.FourthRow.headCleanPivot source.sharedA2 head))) :
              FinePartition.MatchedCoreCoordinates.FineMatchedFullA2Index
                A source.sharedA2 source.finePartition) = 0 := by
      apply Finsupp.mapDomain_of_notMem_range
      rintro ⟨k, hk⟩
      cases hk
    exact (congrArg₂ (fun u v : F2 => u + v) hleft hz7).trans
      (add_zero 0)
  have hpreZ :
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
          source.finePartition
          (x + Basis26.fullQAxisMap A U qFix +
            FinePartition.A11.AmbientShear.pureLeftAxisMap A U uFix)))
        (Sum.inl (Sum.inl (Sum.inr
          (Basis26.FourthRow.headCleanPivot source.sharedA2 head)))) = 0 := by
    rw [map_add, map_add, Finsupp.add_apply, map_add, map_add,
      Finsupp.add_apply, hpre,
      source.fullA7Coordinates_qAxis_clean_eq_zero A hnormal hUsup qFix _,
      source.fullA7Coordinates_pureLeftAxis_clean_eq_zero A hnormal hUsup uFix _,
      add_zero, add_zero]
  have hcorrection :
      (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
        (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
          source.finePartition
          (FinePartition.A11.AmbientShear.fineA11AmbientNilpotent
            A source.finePartition
            (x + Basis26.fullQAxisMap A U qFix +
              FinePartition.A11.AmbientShear.pureLeftAxisMap A U uFix))))
        (Sum.inl (Sum.inl (Sum.inr
          (Basis26.FourthRow.headCleanPivot source.sharedA2 head)))) = 0 := by
    have h := source.a7LiveCoordinate_nilpotent_eq_zero
      A hnormal hUsup
      (x + Basis26.fullQAxisMap A U qFix +
        FinePartition.A11.AmbientShear.pureLeftAxisMap A U uFix)
      (source.fourthHeadLivePivot head)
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
        (Sum.inr (Sum.inl
          (Basis26.FourthRow.headCleanPivot source.sharedA2 head))) = 0 at h
    rw [source.simultaneousStaticLiveCoordinateEquiv_apply_clean] at h
    exact h
  have hdecomp :=
    source.sharedA2.fullBasisCoordinates_eq_preA11_add_correction
      A source.finePartition hnormal hUsup x
  rw [hstep1P, hstep1Sheared, hstep1ZSheared] at hdecomp
  calc
    _ = (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
          (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
            source.finePartition
            (x + Basis26.fullQAxisMap A U qFix +
              FinePartition.A11.AmbientShear.pureLeftAxisMap A U uFix)))
            (Sum.inl (Sum.inl (Sum.inr
              (Basis26.FourthRow.headCleanPivot source.sharedA2 head)))) +
        (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
          (source.sharedA2.fullA7CoordinateEquiv A hnormal hUsup
            source.finePartition
            (FinePartition.A11.AmbientShear.fineA11AmbientNilpotent
              A source.finePartition
              (x + Basis26.fullQAxisMap A U qFix +
                FinePartition.A11.AmbientShear.pureLeftAxisMap A U uFix))))
            (Sum.inl (Sum.inl (Sum.inr
              (Basis26.FourthRow.headCleanPivot source.sharedA2 head)))) := by
      exact congrArg
        (fun coordinates :
            source.sharedA2.fullA7SimultaneousCoefficientIndex
              source.finePartition →₀ F2 =>
          coordinates
            (Sum.inl (Sum.inl (Sum.inr
              (Basis26.FourthRow.headCleanPivot source.sharedA2 head)))))
        hdecomp
    _ = 0 := (congrArg₂ (fun u v : F2 => u + v)
      hpreZ hcorrection).trans (add_zero 0)

end Grassmann.Pseudorandom
