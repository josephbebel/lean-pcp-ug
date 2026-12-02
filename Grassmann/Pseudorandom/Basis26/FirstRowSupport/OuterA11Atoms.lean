import Grassmann.Pseudorandom.Basis26.FirstRowSupport.OuterKernels

/-!
# A₁₁ atoms away from static Q-Omega

In the basis-(26) construction of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006), two of the atom types occurring in the A₁₁
correction (the change made by Step 3 of §5.5) avoid the static Q-Omega blocks, the coordinates
`q_{Ω₁}` and `q_{Ω₂}`: the tied Q-Omega2 atom (the coordinate `q_ω` of the A₁₁ generator indexed
by `ω ∈ Ω₂`) has zero static Q-Omega1 coordinate, and a pure-right (`w`) atom has zero
coordinate on both static Q-Omega blocks. The pure-left case is
`Basis26.Source.pureLeftAtom_qOmega_eq_zero`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The tied Q-Omega2 atom has zero coordinate on the static Q-Omega1 block. Its Q-Omega2
coefficient need not vanish; it cancels in the A₁₁ shear. -/
theorem Basis26.Source.qOmegaTwoAtom_qOmegaOne_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) (tied : source.finePartition.omega2)
    (a : F2) (omega : Fin source.omega1Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single
          (source.simultaneousOriginalQIndex A
            (Sum.inl (Sum.inr (Sum.inr tied)))) a)
        (Sum.inl (source.qOmegaStaticIndex A (Sum.inl omega))) = 0 := by
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, Basis26.Source.simultaneousOriginalQIndex,
    Basis26.Source.simultaneousStaticLiveEquiv_apply_originalResidualIndex]
  obtain ⟨routed, hrouted⟩ :=
    source.simultaneousResidualRoutingEquiv_apply_qOmega2 A tied
  rw [Basis26.Source.simultaneousRoutedResidualIndex, hrouted]
  simp [Basis26.Source.qOmegaStaticIndex,
    Basis26.Source.privateQStaticIndex, cleanKStaticPrivateQIndex,
    cleanKStaticOmega1QIndex, Eq29.routedResidualAtomEquiv,
    Eq29.staticPqAyzSwap]

/-- A pure-right atom has zero coordinate on both static Q-Omega blocks. -/
theorem Basis26.Source.pureRightAtom_qOmega_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (w : NormalForm.Assembly.GeneratedFactorFirstThreePureRightIndex A)
    (a : F2) (omega : Fin source.omega1Count ⊕ Fin source.omega2Count) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.single (source.simultaneousOriginalQIndex A (Sum.inr w)) a)
        (Sum.inl (source.qOmegaStaticIndex A omega)) = 0 := by
  obtain ⟨routed, hrouted⟩ :=
    source.simultaneousQRoutingEquiv_apply_pureRight A w
  rw [Basis26.Source.simultaneousStaticLiveCoordinateEquiv,
    Finsupp.domLCongr_single, Basis26.Source.simultaneousOriginalQIndex,
    Basis26.Source.simultaneousStaticLiveEquiv_apply_originalResidualIndex,
    Basis26.Source.simultaneousRoutedResidualIndex,
    Basis26.Source.simultaneousResidualRoutingEquiv_apply_q, hrouted]
  rcases omega with omega | omega <;>
    simp [Basis26.Source.qOmegaStaticIndex,
      Basis26.Source.privateQStaticIndex, cleanKStaticPrivateQIndex,
      cleanKStaticOmega1QIndex, cleanKStaticOmega2QIndex,
      Eq29.routedResidualAtomEquiv, Eq29.staticPqAyzSwap]

end Grassmann.Pseudorandom
