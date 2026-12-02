import Grassmann.Pseudorandom.Basis26.FirstRowSupport.DeltaAtoms
import Grassmann.Pseudorandom.Basis26.SecondRowSupport.DeltaAtoms

/-!
# A₁₁ support away from the private Delta tail

Part of the proof, for the basis-(26) construction of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006), that the rows of `M₁` have the
support displayed in (26) (§7). The A₁₁ generators are lifts, one for each `ω ∈ Ω₂`, of the
rows `q_ω` of the family `A₁₁` of Lemma A.3; they carry only `v`, pure-left (`u`), `q_ω` and
pure-right (`w`) coordinates, and Step 3 of §5.5 acts on their span. That span has no
coefficient on either static copy (`p` and `q`) of `Delta_[2:m]` (the Lean block `deltaTail`,
indexed by `Δ₂ ∪ … ∪ Δ_m`) in the simultaneous coordinates, i.e. after the Step 2 change of the
`p_{Δ₀}` coordinates and its repetition on `q_{Δ₀}`. Consequently the A₁₁ shear (the Step 3
ambient map `fineA11AmbientShear`) of a pure-left atom has no private-Delta coefficient.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- Read either private Delta coordinate after the Lemma A.2 and both A₇ coordinate
changes, before applying the A₁₁ shear. -/
noncomputable def Basis26.Source.privateDeltaReadout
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
    (slot : Fin source.deltaTailCount ⊕ Fin source.deltaTailCount) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀
      F2) →ₗ[F2] F2 :=
  (Finsupp.lapply (Sum.inl (source.privateDeltaStaticIndex A slot))).comp
    ((source.simultaneousStaticLiveCoordinateEquiv A).toLinearMap.comp
      ((Finsupp.lmapDomain F2 F2
        (Function.Embedding.inl.trans Function.Embedding.inl)).comp
        ((source.sharedA2.fullA7SimultaneousCoordinateEquiv
          source.finePartition).toLinearMap.comp
          (source.sharedA2.fullA7CoordinateEquiv
            A hnormal hUsup source.finePartition).toLinearMap)))

/-- Every concrete A₁₁ generator has zero private-Delta readout. -/
theorem Basis26.Source.a11Generator_privateDelta_eq_zero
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
    (slot : Fin source.deltaTailCount ⊕ Fin source.deltaTailCount) :
    source.privateDeltaReadout A hnormal hUsup slot
        (FinePartition.A11.ConcreteLift.fineA11FullCoefficient
          A source.finePartition omega) = 0 := by
  rw [Basis26.Source.privateDeltaReadout]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply]
  rw [source.sharedA2.fullA7CoordinateEquiv_apply_a11Generator_rest
      A hnormal hUsup source.finePartition omega,
    source.sharedA2.fullA7SimultaneousCoordinateEquiv_apply_a11Generator
      A source.finePartition omega]
  let rest := source.sharedA2.a11GeneratorSimultaneousRest
    A source.finePartition omega
  let restDelta :
      (source.sharedA2.a7SimultaneousRestIndex source.finePartition →₀ F2) →ₗ[F2]
        F2 :=
    (Finsupp.lapply (Sum.inl (source.privateDeltaStaticIndex A slot))).comp
      ((source.simultaneousStaticLiveCoordinateEquiv A).toLinearMap.comp
        ((Finsupp.lmapDomain F2 F2
          (Function.Embedding.inl.trans Function.Embedding.inl)).comp
          ((Finsupp.lmapDomain F2 F2 Sum.inl).comp
            (Finsupp.lmapDomain F2 F2 Sum.inl))))
  change restDelta rest = 0
  rw [← Finsupp.sum_single rest,
    map_finsuppSum restDelta rest Finsupp.single]
  apply Finset.sum_eq_zero
  intro j hj
  simp only [restDelta, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rcases j with (v | (p | q)) | clean
  · rcases slot with delta | delta
    · exact source.vAtom_pDelta_eq_zero A v _ delta
    · exact source.vAtom_qDelta_eq_zero A v _ delta
  · rcases p with nonDelta | u
    · exact False.elim ((Finsupp.mem_support_iff.mp hj)
        (source.sharedA2.a11GeneratorSimultaneousRest_p_eq_zero
          A source.finePartition omega nonDelta))
    · rcases slot with delta | delta
      · exact source.pureLeftAtom_pDelta_eq_zero A u _ delta
      · exact source.pureLeftAtom_qDelta_eq_zero A u _ delta
  · rcases q with nonDelta | w
    · have hq := source.sharedA2.a11GeneratorSimultaneousRest_q_eq_omega2
        A source.finePartition omega nonDelta
      rcases nonDelta with ((deltaOne | deltaTail) | omegaOne) | omegaTwo
      · exact False.elim ((Finsupp.mem_support_iff.mp hj) (by simp at hq; exact hq))
      · exact False.elim ((Finsupp.mem_support_iff.mp hj) (by simp at hq; exact hq))
      · exact False.elim ((Finsupp.mem_support_iff.mp hj) (by simp at hq; exact hq))
      · by_cases h : omega = omegaTwo
        · subst omegaTwo
          rcases slot with delta | delta
          · exact source.qOmegaTwoAtom_pDelta_eq_zero A omega _ delta
          · exact source.qOmegaTwoAtom_qDelta_eq_zero A omega _ delta
        · exact False.elim ((Finsupp.mem_support_iff.mp hj) (by simp [h] at hq; exact hq))
    · rcases slot with delta | delta
      · exact source.pureRightAtom_pDelta_eq_zero A w _ delta
      · exact source.pureRightAtom_qDelta_eq_zero A w _ delta
  · exact False.elim ((Finsupp.mem_support_iff.mp hj)
      (source.sharedA2.a11GeneratorSimultaneousRest_clean_eq_zero
        A source.finePartition omega clean))

/-- Every vector in the concrete A₁₁ submodule has zero private-Delta readout. -/
theorem Basis26.Source.a11Span_privateDelta_eq_zero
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
    (x : FinePartition.A11.ConcreteLift.fineA11Submodule A source.finePartition)
    (slot : Fin source.deltaTailCount ⊕ Fin source.deltaTailCount) :
    source.privateDeltaReadout A hnormal hUsup slot
        (((x : FinePartition.A11.ConcreteLift.fineA11Submodule
          A source.finePartition) :
            FinePartition.FourthRowRank.PureLeftCoeff A ×
              (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
                A U →₀ F2)).2) = 0 := by
  let pairDelta :
      (FinePartition.FourthRowRank.PureLeftCoeff A ×
          (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
            A U →₀ F2)) →ₗ[F2] F2 :=
    (source.privateDeltaReadout A hnormal hUsup slot).comp
      (LinearMap.snd F2 _ _)
  have hspan :
      FinePartition.A11.ConcreteLift.fineA11Submodule A source.finePartition ≤
        LinearMap.ker pairDelta := by
    rw [FinePartition.A11.ConcreteLift.fineA11Submodule]
    apply Submodule.span_le.2
    rintro pair ⟨omega, rfl⟩
    exact source.a11Generator_privateDelta_eq_zero
      A hnormal hUsup omega slot
  exact hspan x.property

/-- The canonical A₁₁ correction section has zero private-Delta readout. -/
theorem Basis26.Source.a11Noise_privateDelta_eq_zero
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
      A source.finePartition)
    (slot : Fin source.deltaTailCount ⊕ Fin source.deltaTailCount) :
    source.privateDeltaReadout A hnormal hUsup slot
        (FinePartition.A11.AmbientShear.fineA11AmbientNoise
          A source.finePartition r) = 0 := by
  let C := FinePartition.A11.ConcreteLift.fineA11Submodule A source.finePartition
  let imageBasis := FinePartition.A11.CoordinateBasis.imageBasis C
  let lift := FinePartition.A11.CoordinateBasis.imageLift C
  let sec := FinePartition.A11Shear.projectionSplitSection C imageBasis lift r
  have hsec := source.a11Span_privateDelta_eq_zero
    A hnormal hUsup sec slot
  simpa [FinePartition.A11.AmbientShear.fineA11AmbientNoise,
    FinePartition.A11Shear.projectionSplitNoise, C, imageBasis, lift, sec] using hsec

/-- A pure-left coefficient vector has zero private-Delta readout before the A₁₁ shear. -/
theorem Basis26.Source.pureLeftAxis_privateDelta_eq_zero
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
    (slot : Fin source.deltaTailCount ⊕ Fin source.deltaTailCount) :
    source.privateDeltaReadout A hnormal hUsup slot
        (FinePartition.A11.AmbientShear.pureLeftAxisMap A U x) = 0 := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add u a x hu ha ih =>
      simp only [map_add]
      rw [ih, add_eq_zero_iff_eq_neg]
      rw [Basis26.Source.privateDeltaReadout]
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
          (Sum.inl (source.privateDeltaStaticIndex A slot)) = -0
      rcases slot with delta | delta
      · simp [Basis26.Source.privateDeltaStaticIndex,
          source.pureLeftAtom_pDelta_eq_zero A u a delta]
      · simp [Basis26.Source.privateDeltaStaticIndex,
          source.pureLeftAtom_qDelta_eq_zero A u a delta]

/-- The complete A₁₁ shear (the Step-3 ambient map `fineA11AmbientShear`) of a pure-left vector
has zero private-Delta readout. -/
theorem Basis26.Source.shearedPureLeft_privateDelta_eq_zero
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
    (slot : Fin source.deltaTailCount ⊕ Fin source.deltaTailCount) :
    source.privateDeltaReadout A hnormal hUsup slot
        (FinePartition.A11.AmbientShear.fineA11AmbientShear A
          source.finePartition
          (FinePartition.A11.AmbientShear.pureLeftAxisMap A U x)) = 0 := by
  -- The Step-3 ambient map is the identity (`fineA11AmbientShear_apply`), so this reduces to
  -- the pure-left axis law itself.
  rw [FinePartition.A11.AmbientShear.fineA11AmbientShear_apply,
    source.pureLeftAxis_privateDelta_eq_zero A hnormal hUsup]

end Grassmann.Pseudorandom
