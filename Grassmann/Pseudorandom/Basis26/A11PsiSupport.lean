import Grassmann.Pseudorandom.Basis26.FirstRowSupport.PureLeftSupport

/-!
# The A₁₁ correction has no `Psi7b` component

Part of the construction of the basis (26) in Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006), §5.5. The family
`A₁₁ = {q_j + σ(v,u,w) | j ∈ Ω₂}` of the basis (19) of `rowspan(M₄)` is treated in Step 3. Its
generators, and the correction section built from them (`fineA11AmbientNoise`), are combinations
of common-`v` (the `v` variables shared by `M₁` and `M₂`), pure-left (`u`), tied `q_{Ω₂}` and
pure-right (`w`) coordinate vectors. After the coordinate changes of Lemma A.2 (the seven blocks
`A₁ … A₇`), of Lemma A.3 (the fine partition of the `p`/`q` index) and of Step 2 (the split of
`A₇` into `A₇a`, `A₇b`, with the change of `p_{Δ₀}` repeated on `q_{Δ₀}`), none of these has a
component on the static `Psi7b` coordinates `z_{Ψ₇b}` (the `A₇b` indices
`Fin source.a7KernelCount`). This file proves that the `Psi7b` coordinate functional
`Basis26.Source.a7PsiCoordinate` vanishes on every `A₁₁` generator, on the whole `A₁₁`
submodule, and on the `A₁₁` correction section.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The `psi`-th static `Psi7b` coordinate (a `z_{Ψ₇b}` coordinate), read after the Lemma A.2,
Lemma A.3 and simultaneous Step-2 coordinate changes and before the `A₁₁` shear, as a linear
functional on form-(18) coefficient vectors. -/
noncomputable def Basis26.Source.a7PsiCoordinate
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
    (source : Basis26.Source A hPairDis) (psi : Fin source.a7KernelCount) :
    (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex A U →₀ F2) →ₗ[F2]
      F2 :=
  (Finsupp.lapply (Sum.inl (Sum.inr psi))).comp
    ((source.simultaneousStaticLiveCoordinateEquiv A).toLinearMap.comp
      ((Finsupp.lmapDomain F2 F2
        (Function.Embedding.inl.trans Function.Embedding.inl)).comp
        ((source.sharedA2.fullA7SimultaneousCoordinateEquiv
          source.finePartition).toLinearMap.comp
          (source.sharedA2.fullA7CoordinateEquiv
            A hnormal hUsup source.finePartition).toLinearMap)))

theorem Basis26.Source.simultaneousStaticLiveCoordinateEquiv_single_v_psi
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (v : FinePartition.MatchedCoreCoordinates.CoreVIndex A) (a : F2)
    (psi : Fin source.a7KernelCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (Sum.inl (Sum.inl
            (source.sharedA2.fullA7SimultaneousVIndex source.finePartition v))) a)
        (Sum.inl (Sum.inr psi)) = 0 := by
  let vFin := Eq29.ResidualSplits.coreIntersectionSplit A
    (NormalForm.BlockCounts.coreIntersectionCount A) rfl v
  let staticV : source.simultaneousStaticIndex A :=
    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inr vFin)))))))
  have hroute :
      source.simultaneousStaticLiveEquiv A
          (Sum.inl (Sum.inl
            (source.sharedA2.fullA7SimultaneousVIndex source.finePartition v))) =
        Sum.inl staticV := by
    rfl
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, hroute]
  simp [staticV]

theorem Basis26.Source.simultaneousStaticLiveCoordinateEquiv_single_pureLeft_psi
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (u : NormalForm.Assembly.GeneratedFactorFirstThreePureLeftIndex A)
    (a : F2) (psi : Fin source.a7KernelCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (source.simultaneousOriginalPIndex A (Sum.inr u)) a)
        (Sum.inl (Sum.inr psi)) = 0 := by
  obtain ⟨routed, hrouted⟩ :=
    source.simultaneousPRoutingEquiv_apply_pureLeft A u
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single,
    Basis26.Source.simultaneousOriginalPIndex,
    Basis26.Source.simultaneousStaticLiveEquiv_apply_originalResidualIndex,
    Basis26.Source.simultaneousRoutedResidualIndex,
    Basis26.Source.simultaneousResidualRoutingEquiv_apply_p,
    hrouted]
  rcases routed with gamma | gammaBar
  · change
      (Finsupp.single
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr gamma))))) a)
        (Sum.inl (Sum.inr psi)) = 0
    simp
  · change
      (Finsupp.single
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr gammaBar)))) a)
        (Sum.inl (Sum.inr psi)) = 0
    simp

theorem Basis26.Source.simultaneousStaticLiveCoordinateEquiv_single_qOmega2_psi
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) (omega : source.finePartition.omega2)
    (a : F2) (psi : Fin source.a7KernelCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (source.simultaneousOriginalQIndex A
            (Sum.inl (Sum.inr (Sum.inr omega)))) a)
        (Sum.inl (Sum.inr psi)) = 0 := by
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single,
    Basis26.Source.simultaneousOriginalQIndex,
    Basis26.Source.simultaneousStaticLiveEquiv_apply_originalResidualIndex]
  obtain ⟨routed, hrouted⟩ :=
    source.simultaneousResidualRoutingEquiv_apply_qOmega2 A omega
  rw [Basis26.Source.simultaneousRoutedResidualIndex, hrouted]
  simp [Eq29.routedResidualAtomEquiv, Eq29.staticPqAyzSwap]

theorem Basis26.Source.simultaneousStaticLiveCoordinateEquiv_single_pureRight_psi
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (w : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A)
    (a : F2) (psi : Fin source.a7KernelCount) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (source.simultaneousOriginalQIndex A (Sum.inr w)) a)
        (Sum.inl (Sum.inr psi)) = 0 := by
  obtain ⟨routed, hrouted⟩ :=
    source.simultaneousQRoutingEquiv_apply_pureRight A w
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single,
    Basis26.Source.simultaneousOriginalQIndex,
    Basis26.Source.simultaneousStaticLiveEquiv_apply_originalResidualIndex,
    Basis26.Source.simultaneousRoutedResidualIndex,
    Basis26.Source.simultaneousResidualRoutingEquiv_apply_q,
    hrouted]
  change
    (Finsupp.single (Sum.inl (Sum.inl (Sum.inr routed))) a)
      (Sum.inl (Sum.inr psi)) = 0
  simp

/-- Every `A₁₁` generator has zero `Psi7b` coordinate after the complete Step-2 coordinate
changes. -/
theorem Basis26.Source.a7PsiCoordinate_a11Generator_eq_zero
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
    (psi : Fin source.a7KernelCount) :
    source.a7PsiCoordinate A hnormal hUsup psi
        (FinePartition.A11.ConcreteLift.fineA11FullCoefficient
          A source.finePartition omega) = 0 := by
  rw [Basis26.Source.a7PsiCoordinate]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply]
  rw [source.sharedA2.fullA7CoordinateEquiv_apply_a11Generator_rest
      A hnormal hUsup source.finePartition omega,
    source.sharedA2.fullA7SimultaneousCoordinateEquiv_apply_a11Generator
      A source.finePartition omega]
  let rest := source.sharedA2.a11GeneratorSimultaneousRest
    A source.finePartition omega
  let restPsi :
      (source.sharedA2.a7SimultaneousRestIndex source.finePartition →₀ F2) →ₗ[F2]
        F2 :=
    (Finsupp.lapply (Sum.inl (Sum.inr psi))).comp
      ((source.simultaneousStaticLiveCoordinateEquiv A).toLinearMap.comp
        ((Finsupp.lmapDomain F2 F2
          (Function.Embedding.inl.trans Function.Embedding.inl)).comp
          ((Finsupp.lmapDomain F2 F2 Sum.inl).comp
            (Finsupp.lmapDomain F2 F2 Sum.inl))))
  change restPsi rest = 0
  rw [← Finsupp.sum_single rest,
    map_finsuppSum restPsi rest Finsupp.single]
  apply Finset.sum_eq_zero
  intro j hj
  simp only [restPsi, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rcases j with (v | (p | q)) | clean
  · exact source.simultaneousStaticLiveCoordinateEquiv_single_v_psi A v _ psi
  · rcases p with nonDelta | u
    · have hp := source.sharedA2.a11GeneratorSimultaneousRest_p_eq_zero
        A source.finePartition omega nonDelta
      exact False.elim ((Finsupp.mem_support_iff.mp hj) hp)
    · exact source.simultaneousStaticLiveCoordinateEquiv_single_pureLeft_psi
        A u _ psi
  · rcases q with nonDelta | w
    · have hq := source.sharedA2.a11GeneratorSimultaneousRest_q_eq_omega2
        A source.finePartition omega nonDelta
      rcases nonDelta with ((delta1 | deltaTail) | omega1) | omega2
      · exact False.elim ((Finsupp.mem_support_iff.mp hj) (by simpa using hq))
      · exact False.elim ((Finsupp.mem_support_iff.mp hj) (by simpa using hq))
      · exact False.elim ((Finsupp.mem_support_iff.mp hj) (by simpa using hq))
      · by_cases h : omega = omega2
        · subst omega2
          exact source.simultaneousStaticLiveCoordinateEquiv_single_qOmega2_psi
            A omega _ psi
        · exact False.elim ((Finsupp.mem_support_iff.mp hj) (by simpa [h] using hq))
    · exact source.simultaneousStaticLiveCoordinateEquiv_single_pureRight_psi
        A w _ psi
  · have hclean := source.sharedA2.a11GeneratorSimultaneousRest_clean_eq_zero
      A source.finePartition omega clean
    exact False.elim ((Finsupp.mem_support_iff.mp hj) hclean)

/-- The coefficient component of every vector in the `A₁₁` submodule has zero `Psi7b`
coordinate. -/
theorem Basis26.Source.a7PsiCoordinate_a11Submodule_eq_zero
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
      A source.finePartition) (psi : Fin source.a7KernelCount) :
    source.a7PsiCoordinate A hnormal hUsup psi
        (((x : FinePartition.A11.ConcreteLift.fineA11Submodule
          A source.finePartition) :
            FinePartition.FourthRowRank.PureLeftCoeff A ×
              (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
                A U →₀ F2)).2) = 0 := by
  let pairPsi :
      (FinePartition.FourthRowRank.PureLeftCoeff A ×
          (NormalForm.Assembly.GeneratedFactorFirstThreeForm18FullVariableIndex
            A U →₀ F2)) →ₗ[F2] F2 :=
    (source.a7PsiCoordinate A hnormal hUsup psi).comp
      (LinearMap.snd F2 _ _)
  have hspan :
      FinePartition.A11.ConcreteLift.fineA11Submodule A source.finePartition ≤
        LinearMap.ker pairPsi := by
    rw [FinePartition.A11.ConcreteLift.fineA11Submodule]
    apply Submodule.span_le.2
    rintro pair ⟨omega, rfl⟩
    exact source.a7PsiCoordinate_a11Generator_eq_zero
      A hnormal hUsup omega psi
  exact hspan x.property

/-- The canonical `A₁₁` correction section has zero `Psi7b` coordinate. -/
theorem Basis26.Source.a7PsiCoordinate_a11AmbientNoise_eq_zero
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
      A source.finePartition) (psi : Fin source.a7KernelCount) :
    source.a7PsiCoordinate A hnormal hUsup psi
        (FinePartition.A11.AmbientShear.fineA11AmbientNoise
          A source.finePartition r) = 0 := by
  let C := FinePartition.A11.ConcreteLift.fineA11Submodule A source.finePartition
  let imageBasis := FinePartition.A11.CoordinateBasis.imageBasis C
  let lift := FinePartition.A11.CoordinateBasis.imageLift C
  let sec := FinePartition.A11Shear.projectionSplitSection C imageBasis lift r
  have hsec := source.a7PsiCoordinate_a11Submodule_eq_zero
    A hnormal hUsup sec psi
  simpa [FinePartition.A11.AmbientShear.fineA11AmbientNoise,
    FinePartition.A11Shear.projectionSplitNoise, C, imageBasis, lift, sec] using hsec

end Grassmann.Pseudorandom
