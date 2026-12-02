import Grassmann.Pseudorandom.Basis26.ThirdRowSupport.DeltaSupport

/-!
# Atom-level vanishing at a general private static slot

The modules `Grassmann.Pseudorandom.Basis26.DeltaCoordinates`,
`Grassmann.Pseudorandom.Basis26.FirstRowSupport.DeltaAtoms` and
`Grassmann.Pseudorandom.Basis26.SecondRowSupport.DeltaAtoms` prove that the quotient-kernel atoms
(basis vectors of the four-wise intersection and of the first-three intersection of the row spaces,
the rows `g` and `r` of §5.1), the pure-left `P` atoms (the `u` family of form (18), on the `p`
side) and the pure-right `Q` atoms (the `w` family, on the `q` side) have zero basis-(26)
coefficient on either copy of a `Δ_[2:m]` coordinate. Basis (26) is the basis built in Section 5.5
and Appendix A of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion*; its static coordinates contain a `P` and a `Q` copy of each Lemma A.3 block
`Δ_[2:m] = Δ₂ ∪ … ∪ Δ_m`, `Ω₁`, `Ω₂`, the *private* coordinates read by only one factor of `Term₁`
or `Term₂` in (30). Nothing in those proofs is special to `Δ`: each is a `Finsupp.single` evaluated
away from its own index, and the atom lands in the `Γ`, `Γ̄` or pure-right block, which is disjoint
from all three private static blocks.

This file restates them at a general `CleanKStaticPrivatePQIndex` slot (one of these six private
copies), which the `Ω₁`/`Ω₂` cases of `Basis26.Source.thirdRow_privateP_eq_privateQ` need. The `Δ`
statements remain separate declarations.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The index of either copy (`P` for `Sum.inl`, `Q` for `Sum.inr`) of a private static
coordinate. This is the general-slot version of `Basis26.Source.privateDeltaStaticIndex`. -/
def Basis26.Source.privatePQStaticIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :
    CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count ⊕
      CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count →
      source.simultaneousStaticIndex A
  | Sum.inl slot => source.privatePStaticIndex A slot
  | Sum.inr slot => source.privateQStaticIndex A slot

/-- `P`-copy computation rule for `privatePQStaticIndex`. -/
theorem Basis26.Source.privatePQStaticIndex_inl
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) :
    source.privatePQStaticIndex A (Sum.inl slot) =
      source.privatePStaticIndex A slot := rfl

/-- `Q`-copy computation rule for `privatePQStaticIndex`. -/
theorem Basis26.Source.privatePQStaticIndex_inr
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
      source.omega2Count) :
    source.privatePQStaticIndex A (Sum.inr slot) =
      source.privateQStaticIndex A slot := rfl

/-- The `Δ` selector is the `Δ`-block restriction of the general selector. -/
theorem Basis26.Source.privateDeltaStaticIndex_eq_privatePQStaticIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (slot : Fin source.deltaTailCount ⊕ Fin source.deltaTailCount) :
    source.privateDeltaStaticIndex A slot =
      source.privatePQStaticIndex A
        (Sum.map (fun d => Sum.inl (Sum.inl d)) (fun d => Sum.inl (Sum.inl d))
          slot) := by
  rcases slot with delta | delta <;> rfl

/-- A general private static index is one of the six indices `cleanKStaticDeltaTailPIndex`,
`cleanKStaticDeltaTailQIndex`, `cleanKStaticOmega1PIndex`, `cleanKStaticOmega1QIndex`,
`cleanKStaticOmega2PIndex`, `cleanKStaticOmega2QIndex`. -/
theorem Basis26.Source.privatePQStaticIndex_cases
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count ⊕
      CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count) :
    (∃ d, source.privatePQStaticIndex A slot =
        cleanKStaticDeltaTailPIndex _ _ _ _ _ _ _ _ _ _ d) ∨
      (∃ d, source.privatePQStaticIndex A slot =
        cleanKStaticDeltaTailQIndex _ _ _ _ _ _ _ _ _ _ d) ∨
      (∃ o, source.privatePQStaticIndex A slot =
        cleanKStaticOmega1PIndex _ _ _ _ _ _ _ _ _ _ o) ∨
      (∃ o, source.privatePQStaticIndex A slot =
        cleanKStaticOmega1QIndex _ _ _ _ _ _ _ _ _ _ o) ∨
      (∃ o, source.privatePQStaticIndex A slot =
        cleanKStaticOmega2PIndex _ _ _ _ _ _ _ _ _ _ o) ∨
      (∃ o, source.privatePQStaticIndex A slot =
        cleanKStaticOmega2QIndex _ _ _ _ _ _ _ _ _ _ o) := by
  rcases slot with ((d | o1) | o2) | ((d | o1) | o2)
  · exact Or.inl ⟨d, rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨o1, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨o2, rfl⟩))))
  · exact Or.inr (Or.inl ⟨d, rfl⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨o1, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨o2, rfl⟩))))

/-! ### Quotient-kernel atoms -/

/-- No private static copy receives a first-three quotient-kernel atom. -/
theorem Basis26.Source.firstKernelAtom_privateStatic_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (firstKernel : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFirstThreeIntersection A)))
    (a : F2)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count ⊕
      CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (Sum.inl (Sum.inr firstKernel)) a)
        (Sum.inl (source.privatePQStaticIndex A slot)) = 0 := by
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single]
  let staticKernel : source.simultaneousStaticIndex A :=
    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inl (Sum.inr firstKernel))))))))
  have hroute :
      source.simultaneousStaticLiveEquiv A (Sum.inl (Sum.inr firstKernel)) =
        Sum.inl staticKernel := by
    rfl
  rw [hroute]
  rcases slot with ((d | o1) | o2) | ((d | o1) | o2) <;>
    simp [staticKernel, Basis26.Source.privatePQStaticIndex,
      Basis26.Source.privatePStaticIndex, Basis26.Source.privateQStaticIndex,
      cleanKStaticPrivatePIndex, cleanKStaticPrivateQIndex,
      cleanKStaticDeltaTailPIndex, cleanKStaticDeltaTailQIndex,
      cleanKStaticOmega1PIndex, cleanKStaticOmega1QIndex,
      cleanKStaticOmega2PIndex, cleanKStaticOmega2QIndex]

/-- No private static copy receives a fourwise quotient-kernel atom. -/
theorem Basis26.Source.fourwiseKernelAtom_privateStatic_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (fourwiseKernel : Fin (Module.finrank F2
      (NormalForm.Assembly.generatedFactorFourwiseIntersection A)))
    (a : F2)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count ⊕
      CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (Sum.inr fourwiseKernel) a)
        (Sum.inl (source.privatePQStaticIndex A slot)) = 0 := by
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single]
  let staticKernel : source.simultaneousStaticIndex A :=
    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inl (Sum.inl fourwiseKernel))))))))
  have hroute :
      source.simultaneousStaticLiveEquiv A (Sum.inr fourwiseKernel) =
        Sum.inl staticKernel := by
    rfl
  rw [hroute]
  rcases slot with ((d | o1) | o2) | ((d | o1) | o2) <;>
    simp [staticKernel, Basis26.Source.privatePQStaticIndex,
      Basis26.Source.privatePStaticIndex, Basis26.Source.privateQStaticIndex,
      cleanKStaticPrivatePIndex, cleanKStaticPrivateQIndex,
      cleanKStaticDeltaTailPIndex, cleanKStaticDeltaTailQIndex,
      cleanKStaticOmega1PIndex, cleanKStaticOmega1QIndex,
      cleanKStaticOmega2PIndex, cleanKStaticOmega2QIndex]

/-! ### Pure-left and pure-right atoms -/

/-- A pure-left `P` atom has zero coefficient on every private static copy: it
routes into the `Γ`/`Γ̄` blocks. -/
theorem Basis26.Source.pureLeftAtom_privateStatic_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A)
    (a : F2)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count ⊕
      CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (source.simultaneousOriginalPIndex A (Sum.inr u)) a)
        (Sum.inl (source.privatePQStaticIndex A slot)) = 0 := by
  obtain ⟨routed, hrouted⟩ :=
    source.simultaneousPRoutingEquiv_apply_pureLeft A u
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, Basis26.Source.simultaneousOriginalPIndex,
    Basis26.Source.simultaneousStaticLiveEquiv_apply_originalResidualIndex,
    Basis26.Source.simultaneousRoutedResidualIndex,
    Basis26.Source.simultaneousResidualRoutingEquiv_apply_p, hrouted]
  rcases routed with gamma | gammaBar
  · change
      (Finsupp.single
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr gamma))))) a)
        (Sum.inl (source.privatePQStaticIndex A slot)) = 0
    rcases slot with ((d | o1) | o2) | ((d | o1) | o2) <;>
      simp [Basis26.Source.privatePQStaticIndex,
        Basis26.Source.privatePStaticIndex, Basis26.Source.privateQStaticIndex,
        cleanKStaticPrivatePIndex, cleanKStaticPrivateQIndex,
        cleanKStaticDeltaTailPIndex, cleanKStaticDeltaTailQIndex,
        cleanKStaticOmega1PIndex, cleanKStaticOmega1QIndex,
        cleanKStaticOmega2PIndex, cleanKStaticOmega2QIndex]
  · change
      (Finsupp.single
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr gammaBar)))) a)
        (Sum.inl (source.privatePQStaticIndex A slot)) = 0
    rcases slot with ((d | o1) | o2) | ((d | o1) | o2) <;>
      simp [Basis26.Source.privatePQStaticIndex,
        Basis26.Source.privatePStaticIndex, Basis26.Source.privateQStaticIndex,
        cleanKStaticPrivatePIndex, cleanKStaticPrivateQIndex,
        cleanKStaticDeltaTailPIndex, cleanKStaticDeltaTailQIndex,
        cleanKStaticOmega1PIndex, cleanKStaticOmega1QIndex,
        cleanKStaticOmega2PIndex, cleanKStaticOmega2QIndex]

/-- A pure-right `Q` atom has zero coefficient on every private static copy: it
routes into the numeric pure-right block. -/
theorem Basis26.Source.pureRightAtom_privateStatic_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (w : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A)
    (a : F2)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count ⊕
      CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (source.simultaneousOriginalQIndex A (Sum.inr w)) a)
        (Sum.inl (source.privatePQStaticIndex A slot)) = 0 := by
  obtain ⟨routed, hrouted⟩ :=
    source.simultaneousQRoutingEquiv_apply_pureRight A w
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, Basis26.Source.simultaneousOriginalQIndex,
    Basis26.Source.simultaneousStaticLiveEquiv_apply_originalResidualIndex,
    Basis26.Source.simultaneousRoutedResidualIndex,
    Basis26.Source.simultaneousResidualRoutingEquiv_apply_q, hrouted]
  rcases slot with ((d | o1) | o2) | ((d | o1) | o2) <;>
    simp [Basis26.Source.privatePQStaticIndex,
      Basis26.Source.privatePStaticIndex, Basis26.Source.privateQStaticIndex,
      cleanKStaticPrivatePIndex, cleanKStaticPrivateQIndex,
      cleanKStaticDeltaTailPIndex, cleanKStaticDeltaTailQIndex,
      cleanKStaticOmega1PIndex, cleanKStaticOmega1QIndex,
      cleanKStaticOmega2PIndex, cleanKStaticOmega2QIndex,
      Eq29.routedResidualAtomEquiv, Eq29.staticPqAyzSwap]

/-! ### The pure-left axis at a general private static slot -/

/-- Any private static coordinate, read after the Lemma A.2 change and both A₇ changes (Step 2 of
§5.5) and before the A₁₁ shear (Step 3). General-slot version of
`Basis26.Source.privateDeltaReadout`. -/
noncomputable def Basis26.Source.privateStaticReadout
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
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count ⊕
      CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
      F2) →ₗ[F2] F2 :=
  (Finsupp.lapply (Sum.inl (source.privatePQStaticIndex A slot))).comp
    ((source.simultaneousStaticLiveCoordinateEquiv A).toLinearMap.comp
      ((Finsupp.lmapDomain F2 F2
        (Function.Embedding.inl.trans Function.Embedding.inl)).comp
        ((source.sharedA2.fullA7SimultaneousCoordinateEquiv
          source.finePartition).toLinearMap.comp
          (source.sharedA2.fullA7CoordinateEquiv
            A hnormal hUsup source.finePartition).toLinearMap)))

/-- A pure-left coefficient vector has zero private static readout before
the A₁₁ shear. -/
theorem Basis26.Source.pureLeftAxis_privateStatic_eq_zero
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
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count ⊕
      CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count) :
    source.privateStaticReadout A hnormal hUsup slot
        (FinePartition.A11.AmbientShear.pureLeftAxisMap A U x) = 0 := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add u a x hu ha ih =>
      simp only [map_add]
      rw [ih, add_eq_zero_iff_eq_neg]
      rw [Basis26.Source.privateStaticReadout]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Finsupp.lmapDomain_apply]
      rw [FinePartition.A11.AmbientShear.pureLeftAxisMap,
        Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        FinePartition.SevenBlockData.fullA7CoordinateEquiv,
        LinearEquiv.trans_apply,
        Basis26.PureLeft.matchedA2_single A hnormal hUsup,
        Basis26.PureLeft.simultaneousA7_single, Finsupp.mapDomain_single]
      change source.simultaneousStaticLiveCoordinateEquiv A
          (Finsupp.single (source.simultaneousOriginalPIndex A (Sum.inr u)) a)
          (Sum.inl (source.privatePQStaticIndex A slot)) = -0
      rw [source.pureLeftAtom_privateStatic_eq_zero A u a slot, neg_zero]

/-- The complete A₁₁ shear of a pure-left vector has zero private static
readout. -/
theorem Basis26.Source.shearedPureLeft_privateStatic_eq_zero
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
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count ⊕
      CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count) :
    source.privateStaticReadout A hnormal hUsup slot
        (FinePartition.A11.AmbientShear.fineA11AmbientShear A
          source.finePartition
          (FinePartition.A11.AmbientShear.pureLeftAxisMap A U x)) = 0 := by
  rw [FinePartition.A11.AmbientShear.fineA11AmbientShear_apply,
    source.pureLeftAxis_privateStatic_eq_zero A hnormal hUsup]

/-- A pure-left atom has zero private static coefficient after the complete
basis-(26) transform. -/
theorem Basis26.Source.pureLeftAxisAtom_privateStatic_eq_zero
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
    (a : F2)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count ⊕
      CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.single
            (Sum.inl (Sum.inl
              (FinePartition.FourthRowRank.pureLeftVariableIncl A U u))) a))
        (Sum.inl (source.privatePQStaticIndex A slot)) = 0 := by
  simp only [
    FinePartition.SevenBlockData.fullBasis26SimultaneousOriginalCoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.SevenBlockData.fullBasis26OriginalCoordinateEquiv,
    extendFinsuppLinearEquivByTwoKernelBlocks_single_old]
  rw [show
    Finsupp.single (FinePartition.FourthRowRank.pureLeftVariableIncl A U u) a =
      FinePartition.A11.AmbientShear.pureLeftAxisMap A U
        (Finsupp.single u a) by
    simp [FinePartition.A11.AmbientShear.pureLeftAxisMap]]
  rw [FinePartition.SevenBlockData.fullBasis26CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.Step1.step1AmbientShear_apply_pureLeftAxis, LinearEquiv.trans_apply,
    FinePartition.Step1.step1YAmbientShear_apply_pureLeftAxis, LinearEquiv.trans_apply,
    FinePartition.Step1.step1ZAmbientShear_apply_pureLeftAxis,
    FinePartition.SevenBlockData.postStep1Basis26CoordinateEquiv,
    LinearEquiv.trans_apply,
    FinePartition.A11.AmbientShear.pureLeftAxisMap,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  let y := source.sharedA2.fullA7CoordinateEquiv
    A hnormal hUsup source.finePartition
    (FinePartition.A11.AmbientShear.fineA11AmbientShear A source.finePartition
      (Finsupp.single (FinePartition.FourthRowRank.pureLeftVariableIncl A U u) a))
  change source.simultaneousStaticLiveCoordinateEquiv A
      (source.sharedA2.fullA7SimultaneousOriginalRefinementEquiv
        A source.finePartition
        (Finsupp.embDomain
          (Function.Embedding.inl.trans Function.Embedding.inl) y))
      (Sum.inl (source.privatePQStaticIndex A slot)) = 0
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
  rw [hrefine, Finsupp.embDomain_eq_mapDomain]
  have hs := source.shearedPureLeft_privateStatic_eq_zero
    A hnormal hUsup (Finsupp.single u a) slot
  rw [Basis26.Source.privateStaticReadout] at hs
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply] at hs
  rw [FinePartition.A11.AmbientShear.pureLeftAxisMap,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at hs
  exact hs

/-- A pure-right axis atom has zero private static coefficient. -/
theorem Basis26.Source.pureRightAxisAtom_privateStatic_eq_zero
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
    (a : F2)
    (slot : CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count ⊕
      CleanKStaticPrivatePQIndex source.deltaTailCount source.omega1Count
        source.omega2Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (source.sharedA2.fullBasis26SimultaneousOriginalCoordinateEquiv
          A hnormal hUsup source.finePartition
          (Finsupp.single
            (Sum.inl (Sum.inl
              (NormalForm.Assembly.GeneratedFactorFirstThreePureRightVariable
                A U w))) a))
        (Sum.inl (source.privatePQStaticIndex A slot)) = 0 := by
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
        (Sum.inl (source.privatePQStaticIndex A slot)) = 0
  rw [extendFinsuppLinearEquivByTwoKernelBlocks_single_old,
    FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_single_pureRight,
    Finsupp.embDomain_single]
  change
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (source.simultaneousOriginalQIndex A (Sum.inr w)) a)
        (Sum.inl (source.privatePQStaticIndex A slot)) = 0
  exact source.pureRightAtom_privateStatic_eq_zero A w a slot

end Grassmann.Pseudorandom
