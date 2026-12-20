import Grassmann.Pseudorandom.Basis26.FirstRowSupport.A11Live

/-!
# Pure-left support in the first row of basis (26)

In the basis-(26) construction of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), this file shows that the A₁₁ shear correction
(the change made by Step 3 of §5.5) created by a pure-left (`u`) input has no live coordinate,
i.e. no coordinate in the blocks `K_s` of the §7 split of (26). The A₁₁ noise term
(`FinePartition.A11.AmbientShear.fineA11AmbientNoise`) lies in the span of the A₁₁ generators
(lifts, one for each `ω ∈ Ω₂`, of the rows `q_ω` of the family `A₁₁` of Lemma A.3), whose `v`,
pure-left, tied `Omega2` (`q_ω`) and pure-right coordinates are all static; and a pure-left
basis vector itself is sent by the A₇ coordinate changes (the Step 2 change of `p_{Δ₀}` and its
simultaneous repetition on `q_{Δ₀}`) to its static P-copy slot
(`Basis26.Source.a7LiveCoordinate_pureLeft_single_eq_zero`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The live coordinate `c` of a form-(18) coefficient vector after the Lemma A.2,
fine-partition and simultaneous A₇ coordinate changes, but before the A₁₁ shear. -/
noncomputable def Basis26.Source.a7LiveCoordinate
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
    (source : Basis26.Source A hPairDis) (c : source.simultaneousLiveIndex) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) →ₗ[F2]
      F2 :=
  (Finsupp.lapply (Sum.inr c)).comp
    ((source.simultaneousStaticLiveCoordinateEquiv A).toLinearMap.comp
      ((Finsupp.lmapDomain F2 F2
        (Function.Embedding.inl.trans Function.Embedding.inl)).comp
        ((source.sharedA2.fullA7SimultaneousCoordinateEquiv
          source.finePartition).toLinearMap.comp
          (source.sharedA2.fullA7CoordinateEquiv
            A hnormal hUsup source.finePartition).toLinearMap)))

/-- Every A₁₁ generator has zero live readout after both A₇ coordinate changes. -/
theorem Basis26.Source.a7LiveCoordinate_a11Generator_eq_zero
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
    (source : Basis26.Source A hPairDis) (omega : source.finePartition.omega2)
    (c : source.simultaneousLiveIndex) :
    source.a7LiveCoordinate A hnormal hUsup c
        (FinePartition.A11.ConcreteLift.fineA11FullCoefficient
          A source.finePartition omega) = 0 := by
  rw [Basis26.Source.a7LiveCoordinate]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply]
  rw [source.sharedA2.fullA7CoordinateEquiv_apply_a11Generator_rest
      A hnormal hUsup source.finePartition omega,
    source.sharedA2.fullA7SimultaneousCoordinateEquiv_apply_a11Generator
      A source.finePartition omega]
  let rest := source.sharedA2.a11GeneratorSimultaneousRest
    A source.finePartition omega
  let embedRest : source.sharedA2.a7SimultaneousRestIndex source.finePartition →
      source.sharedA2.a7SimultaneousCoefficientRestIndex source.finePartition :=
    Sum.inl
  let embedCoefficientRest :
      source.sharedA2.a7SimultaneousCoefficientRestIndex source.finePartition →
        source.sharedA2.fullA7SimultaneousCoefficientIndex source.finePartition :=
    Sum.inl
  let embedFull :
      source.sharedA2.fullA7SimultaneousCoefficientIndex source.finePartition →
        ((source.sharedA2.fullA7SimultaneousCoefficientIndex source.finePartition ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) :=
    fun j => Sum.inl (Sum.inl j)
  let restLive :
      (source.sharedA2.a7SimultaneousRestIndex source.finePartition →₀ F2) →ₗ[F2]
        F2 :=
    (Finsupp.lapply (Sum.inr c)).comp
      ((source.simultaneousStaticLiveCoordinateEquiv A).toLinearMap.comp
        ((Finsupp.lmapDomain F2 F2 embedFull).comp
          ((Finsupp.lmapDomain F2 F2 embedCoefficientRest).comp
            (Finsupp.lmapDomain F2 F2 embedRest))))
  change restLive rest = 0
  rw [← Finsupp.sum_single rest,
    map_finsuppSum restLive rest Finsupp.single]
  change ∑ j ∈ rest.support, restLive (Finsupp.single j (rest j)) = 0
  apply Finset.sum_eq_zero
  intro j hj
  simp only [restLive, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rcases j with (v | (p | q)) | clean
  · exact source.simultaneousStaticLiveCoordinateEquiv_single_v_live A v _ c
  · rcases p with nonDelta | u
    · have hp := source.sharedA2.a11GeneratorSimultaneousRest_p_eq_zero
        A source.finePartition omega nonDelta
      change rest (Sum.inl (Sum.inr (Sum.inl (Sum.inl nonDelta)))) = 0 at hp
      exact False.elim ((Finsupp.mem_support_iff.mp hj) hp)
    · exact source.simultaneousStaticLiveCoordinateEquiv_single_pureLeft_live
        A u _ c
  · rcases q with nonDelta | w
    · have hq := source.sharedA2.a11GeneratorSimultaneousRest_q_eq_omega2
        A source.finePartition omega nonDelta
      rcases nonDelta with ((delta1 | deltaTail) | omega1) | omega2
      · simp at hq
        change rest (Sum.inl (Sum.inr (Sum.inr
          (Sum.inl (Sum.inl (Sum.inl (Sum.inl delta1))))))) = 0 at hq
        exact False.elim ((Finsupp.mem_support_iff.mp hj) hq)
      · simp at hq
        change rest (Sum.inl (Sum.inr (Sum.inr
          (Sum.inl (Sum.inl (Sum.inl (Sum.inr deltaTail))))))) = 0 at hq
        exact False.elim ((Finsupp.mem_support_iff.mp hj) hq)
      · simp at hq
        change rest (Sum.inl (Sum.inr (Sum.inr
          (Sum.inl (Sum.inl (Sum.inr omega1)))))) = 0 at hq
        exact False.elim ((Finsupp.mem_support_iff.mp hj) hq)
      · by_cases h : omega = omega2
        · subst omega2
          exact source.simultaneousStaticLiveCoordinateEquiv_single_qOmega2_live
            A omega _ c
        · simp [h] at hq
          change rest (Sum.inl (Sum.inr (Sum.inr
            (Sum.inl (Sum.inr omega2))))) = 0 at hq
          exact False.elim ((Finsupp.mem_support_iff.mp hj) hq)
    · exact source.simultaneousStaticLiveCoordinateEquiv_single_pureRight_live
        A w _ c
  · have hclean := source.sharedA2.a11GeneratorSimultaneousRest_clean_eq_zero
      A source.finePartition omega clean
    change rest (Sum.inr clean) = 0 at hclean
    exact False.elim ((Finsupp.mem_support_iff.mp hj) hclean)

/-- The coefficient component of every vector of the A₁₁ generator submodule has zero live
readout. -/
theorem Basis26.Source.a7LiveCoordinate_a11Submodule_eq_zero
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
    (x : FinePartition.A11.ConcreteLift.fineA11Submodule
      A source.finePartition) (c : source.simultaneousLiveIndex) :
    source.a7LiveCoordinate A hnormal hUsup c
        (((x : FinePartition.A11.ConcreteLift.fineA11Submodule
          A source.finePartition) :
            FinePartition.FourthRowRank.PureLeftCoeff A ×
              (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
                A U →₀ F2)).2) = 0 := by
  let pairLive :
      (FinePartition.FourthRowRank.PureLeftCoeff A ×
          (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
            A U →₀ F2)) →ₗ[F2] F2 :=
    (source.a7LiveCoordinate A hnormal hUsup c).comp
      (LinearMap.snd F2 _ _)
  have hspan :
      FinePartition.A11.ConcreteLift.fineA11Submodule A source.finePartition ≤
        LinearMap.ker pairLive := by
    rw [FinePartition.A11.ConcreteLift.fineA11Submodule]
    apply Submodule.span_le.2
    rintro pair ⟨omega, rfl⟩
    change source.a7LiveCoordinate A hnormal hUsup c
        (FinePartition.A11.ConcreteLift.fineA11FullCoefficient
          A source.finePartition omega) = 0
    exact source.a7LiveCoordinate_a11Generator_eq_zero
      A hnormal hUsup omega c
  have hx := hspan x.property
  change pairLive (x :
    FinePartition.FourthRowRank.PureLeftCoeff A ×
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
        A U →₀ F2)) = 0 at hx
  exact hx

/-- The A₁₁ noise term `fineA11AmbientNoise r` of a pure-left range element `r` has zero live
readout. -/
theorem Basis26.Source.a7LiveCoordinate_a11AmbientNoise_eq_zero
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
    (r : FinePartition.A11.AmbientShear.FineA11PureLeftRange
      A source.finePartition) (c : source.simultaneousLiveIndex) :
    source.a7LiveCoordinate A hnormal hUsup c
        (FinePartition.A11.AmbientShear.fineA11AmbientNoise
          A source.finePartition r) = 0 := by
  let C := FinePartition.A11.ConcreteLift.fineA11Submodule A source.finePartition
  let imageBasis := FinePartition.A11.CoordinateBasis.imageBasis C
  let lift := FinePartition.A11.CoordinateBasis.imageLift C
  let sec := FinePartition.A11Shear.projectionSplitSection C imageBasis lift r
  have hsec := source.a7LiveCoordinate_a11Submodule_eq_zero
    A hnormal hUsup sec c
  simpa [FinePartition.A11.AmbientShear.fineA11AmbientNoise,
    FinePartition.A11Shear.projectionSplitNoise, C, imageBasis, lift, sec] using hsec

/-- The index of the pure-left atom `u` after the simultaneous `q`-side A₇ refinement. -/
def Basis26.PureLeft.simultaneousIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) :
    S.fullA7SimultaneousCoefficientIndex H :=
  Sum.inl (Sum.inl
    (Sum.inl (Sum.inr (Sum.inl (Sum.inr u)))))

/-- Both A₇ coordinate changes fix a pure-left atom, placing it at its simultaneous P-copy
coordinate `Basis26.PureLeft.simultaneousIndex`. -/
theorem Basis26.PureLeft.simultaneousA7_single
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) (a : F2) :
    S.fullA7SimultaneousCoordinateEquiv H
        (S.a7MatchedCoordinateEquiv H
          (Finsupp.single (Basis26.PureLeft.matchedA2Index S H u) a)) =
      Finsupp.single (Basis26.PureLeft.simultaneousIndex S H u) a := by
  rw [Basis26.PureLeft.a7_single]
  apply Basis26.refineLeftFinsuppEquiv_single_left
  apply Basis26.isolateAndRefineRightFinsuppEquiv_single_left
  rfl

/-- The A₇ shear places a pure-left atom of the post-A₇ index at its
simultaneous P-copy coordinate. -/
theorem Basis26.PureLeft.simultaneousA7_a7Index_single
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) (a : F2) :
    S.fullA7SimultaneousCoordinateEquiv H
        (Finsupp.single (Basis26.PureLeft.a7Index S H u) a) =
      Finsupp.single (Basis26.PureLeft.simultaneousIndex S H u) a := by
  have h := Basis26.PureLeft.simultaneousA7_single S H u a
  rw [Basis26.PureLeft.a7_single] at h
  exact h

/-- The refined simultaneous image of a routed pure-left atom: the Step-1 `p`-pivot correction
is routed by `a7PureLeftFullCoordinateMap` to pure-left atoms, and each of those lands on the
pure-left `P`-copy slot. -/
theorem Basis26.Source.refinement_a7PureLeftAtom
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A) (a : F2) :
    source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv A
        source.finePartition
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl)
          (source.sharedA2.a7PureLeftFullCoordinateMap source.finePartition
            (Finsupp.single u a))) =
      Finsupp.single
        (Sum.inl (Sum.inl (Basis26.PureLeft.simultaneousIndex source.sharedA2
          source.finePartition u))) a := by
  have hroute :
      source.sharedA2.a7PureLeftFullCoordinateMap source.finePartition
          (Finsupp.single u a) =
        Finsupp.single
          (Basis26.PureLeft.a7Index source.sharedA2 source.finePartition u) a := by
    rw [FinePartition.SevenBlockData.a7PureLeftFullCoordinateMap]
    exact Finsupp.mapDomain_single
  rw [hroute, Finsupp.embDomain_single,
    show (Function.Embedding.inl.trans Function.Embedding.inl)
        (Basis26.PureLeft.a7Index source.sharedA2 source.finePartition u) =
      Sum.inl (Sum.inl
        (Basis26.PureLeft.a7Index source.sharedA2 source.finePartition u)) from rfl,
    FinePartition.SevenBlockData.fullA7SimultaneousOriginalRefinementEquiv,
    extendFinsuppLinearEquivByTwoKernelBlocks_single_old,
    Basis26.PureLeft.simultaneousA7_a7Index_single, Finsupp.embDomain_single]
  rfl

/-- The routed Step-1 `p`-pivot correction vanishes at every slot that the pure-left `P`-copy
atoms miss. -/
theorem Basis26.Source.a7PureLeftFullCoordinateMap_apply_eq_zero
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (v : FinePartition.FourthRowRank.PureLeftCoeff A)
    (t : source.simultaneousSplitIndex A)
    (hatom : ∀ (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A)
        (a : F2),
      source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (Sum.inl (Sum.inl (Basis26.PureLeft.simultaneousIndex source.sharedA2
            source.finePartition u))) a) t = 0) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv A
          source.finePartition
          (Finsupp.embDomain
            (Function.Embedding.inl.trans Function.Embedding.inl)
            (source.sharedA2.a7PureLeftFullCoordinateMap source.finePartition
              v))) t = 0 := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp [FinePartition.SevenBlockData.a7PureLeftFullCoordinateMap]
  | add f g hf hg =>
      rw [map_add, Finsupp.embDomain_add, map_add, map_add, Finsupp.add_apply,
        hf, hg, add_zero]
  | single u a =>
      rw [Basis26.Source.refinement_a7PureLeftAtom source u a]
      exact hatom u a

/-- A pure-left singleton has zero live readout before the A₁₁ shear. -/
theorem Basis26.Source.a7LiveCoordinate_pureLeft_single_eq_zero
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
    source.a7LiveCoordinate A hnormal hUsup c
        (FinePartition.A11.AmbientShear.pureLeftAxisMap A U
          (Finsupp.single u a)) = 0 := by
  rw [Basis26.Source.a7LiveCoordinate]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply]
  rw [FinePartition.A11.AmbientShear.pureLeftAxisMap,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv,
    LinearEquiv.trans_apply,
    Basis26.PureLeft.matchedA2_single A hnormal hUsup]
  rw [Basis26.PureLeft.simultaneousA7_single]
  rw [Finsupp.mapDomain_single]
  exact source.simultaneousStaticLiveCoordinateEquiv_single_pureLeft_live
    A u a c

/-- The simultaneously refined routed pure-left correction vanishes off the pure-left `P`-copy
slots: the A₇ refinement sends each pure-left atom of `a7PureLeftFullCoordinateMap` to its
`Basis26.PureLeft.simultaneousIndex` slot and nowhere else. -/
theorem FinePartition.SevenBlockData.simultaneous_a7PureLeftFullCoordinateMap_apply_eq_zero
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (v : FinePartition.FourthRowRank.PureLeftCoeff A)
    (t : S.fullA7SimultaneousCoefficientIndex H)
    (ht : ∀ u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A,
      Basis26.PureLeft.simultaneousIndex S H u ≠ t) :
    S.fullA7SimultaneousCoordinateEquiv H (S.a7PureLeftFullCoordinateMap H v) t =
      0 := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp [FinePartition.SevenBlockData.a7PureLeftFullCoordinateMap]
  | add f g hf hg =>
      rw [map_add, map_add, Finsupp.add_apply, hf, hg, add_zero]
  | single u a =>
      rw [show S.a7PureLeftFullCoordinateMap H (Finsupp.single u a) =
            Finsupp.single (Basis26.PureLeft.a7Index S H u) a from by
          rw [FinePartition.SevenBlockData.a7PureLeftFullCoordinateMap]
          exact Finsupp.mapDomain_single,
        Basis26.PureLeft.simultaneousA7_a7Index_single,
        Finsupp.single_apply, ite_eq_right (ht u).symm]

/-- The image of a pure-left axis vector before the A₁₁ shear vanishes at every simultaneous
slot that the pure-left `P`-copy atoms miss, so outside the pure-left block the basis-(26)
coefficients do not see the `p`-pivot absorption of TR18-006 §5.5 Step 1. -/
theorem FinePartition.SevenBlockData.fullA7Coordinates_pureLeftAxis_apply_eq_zero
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
    (v : FinePartition.FourthRowRank.PureLeftCoeff A)
    (t : S.fullA7SimultaneousCoefficientIndex H)
    (ht : ∀ u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A,
      Basis26.PureLeft.simultaneousIndex S H u ≠ t) :
    S.fullA7SimultaneousCoordinateEquiv H
        (S.fullA7CoordinateEquiv A hnormal hUsup H
          (FinePartition.A11.AmbientShear.pureLeftAxisMap A U v)) t = 0 := by
  rw [FinePartition.SevenBlockData.fullA7CoordinateEquiv_apply_pureLeftAxis
    A hnormal hUsup S H v]
  exact S.simultaneous_a7PureLeftFullCoordinateMap_apply_eq_zero H v t ht

end Grassmann.Pseudorandom
