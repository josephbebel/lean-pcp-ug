import Grassmann.Pseudorandom.Basis26.StaticLive

/-!
# Static and live coordinates of the simultaneous `P` copy

An index computation for the first row of equation (26) in Khot–Minzer–Safra, *Pseudorandom sets
in Grassmann graph have near-perfect expansion* (ECCC TR18-006), used for the mixed-left part of
that row, i.e. the form-(18) family `p` (in `M₁`, with `pᵢ + qᵢ` in `M₃`). The simultaneous `P`
copy is the block of the coefficient index, after the simultaneous change of basis (the one that
applies the same matrix to the matched `p` and `q` bases), that holds the `p` coordinates of the
Lemma A.3 blocks together with the pure-left `u_Γ`, `u_{Γ̄}` coordinates. In §7 a coordinate is
*live* if it is one of the variables `K_s` that are Fourier-expanded, and *static* otherwise.
Under the residual reindexing `Eq29.routedResidualAtomEquiv` and the static/live equivalence
`simultaneousStaticLiveEquiv`, every coordinate of the simultaneous `P` copy goes either to a
static coordinate or to exactly one of the three live `K₁` blocks `P0 = p_{Δ₀'}`,
`P0'' = p_{Δ₀''}`, `P1 = p_{Δ₁}`; the other Lemma A.3 `P` blocks (`Δ₂, …, Δ_m, Ω₁, Ω₂`) and the
pure-left `Γ`, `Γ̄` blocks are static.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The embedding of a `P`-copy coordinate in the residual source index
`Eq29.RoutedResidualSourceIndex`. -/
def Basis26.routedPrivateSource
    {g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1
      omega2 : ℕ}
    (p : Basis26.RoutedPrivateSourceIndex gamma gammaBar psi7a d0Right
      delta1 deltaTail omega1 omega2) :
    Eq29.RoutedResidualSourceIndex g rRows v gamma gammaBar w
      psi7b psi7a d0Right delta1 deltaTail omega1 omega2 :=
  Sum.inl (Sum.inl (Sum.inr (Sum.inl p)))

/-- The residual equivalence `Eq29.routedResidualAtomEquiv` sends every `P`-copy coordinate either
to a static coordinate or to one of the three live `K₁` blocks `P0`, `P0''`, `P1`. -/
theorem Basis26.residualAtomEquiv_apply_privateSource
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1
      omega2 : ℕ)
    (p : Basis26.RoutedPrivateSourceIndex gamma gammaBar psi7a d0Right
      delta1 deltaTail omega1 omega2) :
    (∃ stat : CleanKAmbientStaticIndex g (rRows + 0 + 0 + 0) v deltaTail
        omega1 omega2 gamma gammaBar w psi7b,
      Eq29.routedResidualAtomEquiv g rRows v gamma
          gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2
          (Basis26.routedPrivateSource p) =
        Sum.inl stat) ∨
      (∃ i : Fin psi7a,
        Eq29.routedResidualAtomEquiv g rRows v gamma
            gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2
            (Basis26.routedPrivateSource p) =
          Sum.inr (cleanKPQ_P0Index i)) ∨
      (∃ i : Fin d0Right,
        Eq29.routedResidualAtomEquiv g rRows v gamma
            gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2
            (Basis26.routedPrivateSource p) =
          Sum.inr (cleanKPQ_P0ppIndex i)) ∨
      ∃ i : Fin delta1,
        Eq29.routedResidualAtomEquiv g rRows v gamma
            gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1 omega2
            (Basis26.routedPrivateSource p) =
          Sum.inr (cleanKPQ_P1Index i) := by
  rcases p with mixed | pureLeft
  · rcases mixed with delta0 | nonDelta
    · rcases delta0 with p0 | p0pp
      · exact Or.inr (Or.inl ⟨p0, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨p0pp, rfl⟩))
    · rcases nonDelta with deltaOneTailOmegaOne | omegaTwo
      · rcases deltaOneTailOmegaOne with deltaOneTail | omegaOne
        · rcases deltaOneTail with deltaOne | deltaTail
          · exact Or.inr (Or.inr (Or.inr ⟨deltaOne, rfl⟩))
          · exact Or.inl ⟨_, rfl⟩
        · exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
  · rcases pureLeft with gamma | gammaBar
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩

/-- The embedding of a simultaneous `P`-copy coordinate in the residual index, before the final
static/live permutation. -/
def FinePartition.SevenBlockData.simultaneousResidualPIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (p : S.simultaneousPIndex H) : S.simultaneousResidualIndex A H :=
  Sum.inl (Sum.inl (Sum.inr (Sum.inl p)))

/-- The embedding of a residual coordinate in the original simultaneous basis index, through
`separateSimultaneousResidualEquiv`. -/
def Basis26.Source.simultaneousOriginalResidualIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (r : source.sharedA2.simultaneousResidualIndex A source.finePartition) :
    ((source.sharedA2.fullA7SimultaneousCoefficientIndex source.finePartition ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
      Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) :=
  (source.sharedA2.separateSimultaneousResidualEquiv A source.finePartition).symm
    (Sum.inl r)

/-- The static/live index of a residual coordinate: `Eq29.routedResidualAtomEquiv` applied to its
image under `simultaneousResidualRoutingEquiv`, followed by the swap `Eq29.staticPqAyzSwap`. -/
def Basis26.Source.simultaneousRoutedResidualIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (r : source.sharedA2.simultaneousResidualIndex A source.finePartition) :
    source.simultaneousSplitIndex A :=
  Eq29.staticPqAyzSwap
    (source.simultaneousStaticIndex A)
    (CleanKPQCopiesIndex source.a7Rank source.a7ComplementCount
      source.delta1Count)
    (CleanKAYZCopiesIndex source.sharedA2.n1 source.sharedA2.n2
      source.sharedA2.n3 source.sharedA2.n4 source.sharedA2.n5
      source.sharedA2.n6)
    (Sum.inl
      (Eq29.routedResidualAtomEquiv
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
        (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
        (NormalForm.BlockCounts.coreIntersectionCount A)
        (FinePartition.FourthRowRank.fourthGamma A hPairDis)
        (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)
        (NormalForm.BlockCounts.pureRightCount A) source.a7KernelCount
        source.a7Rank source.a7ComplementCount source.delta1Count
        source.deltaTailCount source.omega1Count source.omega2Count
        (source.simultaneousResidualRoutingEquiv A r)))

/-- On a residual coordinate embedded in the original basis index, `simultaneousStaticLiveEquiv`
agrees with `simultaneousRoutedResidualIndex`. -/
theorem Basis26.Source.simultaneousStaticLiveEquiv_apply_originalResidualIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (r : source.sharedA2.simultaneousResidualIndex A source.finePartition) :
    source.simultaneousStaticLiveEquiv A
        (source.simultaneousOriginalResidualIndex A r) =
      source.simultaneousRoutedResidualIndex A r := by
  simp [Basis26.Source.simultaneousStaticLiveEquiv,
    Basis26.Source.simultaneousOriginalResidualIndex,
    Basis26.Source.simultaneousRoutedResidualIndex]

/-- The original simultaneous-basis index of a `P`-copy residual coordinate. -/
def Basis26.Source.simultaneousOriginalPIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (p : source.sharedA2.simultaneousPIndex source.finePartition) :
    ((source.sharedA2.fullA7SimultaneousCoefficientIndex source.finePartition ⊕
        Fin (Module.finrank F2
          (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
      Fin (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) :=
  source.simultaneousOriginalResidualIndex A
    (source.sharedA2.simultaneousResidualPIndex A source.finePartition p)

/-- `simultaneousResidualRoutingEquiv` sends the residual coordinate of a `P`-copy coordinate `p`
to `routedPrivateSource (simultaneousPRoutingEquiv p)`. -/
theorem Basis26.Source.simultaneousResidualRoutingEquiv_apply_p
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (p : source.sharedA2.simultaneousPIndex source.finePartition) :
    source.simultaneousResidualRoutingEquiv A
        (source.sharedA2.simultaneousResidualPIndex A source.finePartition p) =
      Basis26.routedPrivateSource
        (source.simultaneousPRoutingEquiv A p) := by
  rfl

/-- Every simultaneous `P`-copy coordinate is sent by `simultaneousStaticLiveEquiv` either to a
static coordinate or to a live `K₁` target `eq29ClearedK1Target k`. -/
theorem Basis26.Source.simultaneousStaticLiveEquiv_apply_p_source_case
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (p : source.sharedA2.simultaneousPIndex source.finePartition) :
    (∃ stat : source.simultaneousStaticIndex A,
      source.simultaneousStaticLiveEquiv A
          (source.simultaneousOriginalPIndex A p) = Sum.inl stat) ∨
      ∃ k : Eq29.ClearedK1Index source.sharedA2.n1 source.sharedA2.n2
          source.sharedA2.n5 source.sharedA2.n6 source.a7Rank
          source.a7ComplementCount source.delta1Count,
        source.simultaneousStaticLiveEquiv A
            (source.simultaneousOriginalPIndex A p) =
          Sum.inr (eq29ClearedK1Target
            (sigma3 := source.sharedA2.n3) (sigma4 := source.sharedA2.n4) k) := by
  let routedP := source.simultaneousPRoutingEquiv A p
  have hroute := source.simultaneousStaticLiveEquiv_apply_originalResidualIndex A
    (source.sharedA2.simultaneousResidualPIndex A source.finePartition p)
  rw [Basis26.Source.simultaneousRoutedResidualIndex,
    Basis26.Source.simultaneousResidualRoutingEquiv_apply_p]
    at hroute
  change
    (∃ stat : source.simultaneousStaticIndex A,
      source.simultaneousStaticLiveEquiv A
          (source.simultaneousOriginalResidualIndex A
            (source.sharedA2.simultaneousResidualPIndex A source.finePartition p)) =
        Sum.inl stat) ∨
      ∃ k : Eq29.ClearedK1Index source.sharedA2.n1 source.sharedA2.n2
          source.sharedA2.n5 source.sharedA2.n6 source.a7Rank
          source.a7ComplementCount source.delta1Count,
        source.simultaneousStaticLiveEquiv A
            (source.simultaneousOriginalResidualIndex A
              (source.sharedA2.simultaneousResidualPIndex A source.finePartition p)) =
          Sum.inr (eq29ClearedK1Target
            (sigma3 := source.sharedA2.n3) (sigma4 := source.sharedA2.n4) k)
  rw [hroute]
  rcases Basis26.residualAtomEquiv_apply_privateSource
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      (NormalForm.BlockCounts.coreIntersectionCount A)
      (FinePartition.FourthRowRank.fourthGamma A hPairDis)
      (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)
      (NormalForm.BlockCounts.pureRightCount A) source.a7KernelCount source.a7Rank
      source.a7ComplementCount source.delta1Count source.deltaTailCount
      source.omega1Count source.omega2Count routedP with
    hstatic | hp0 | hp0pp | hp1
  · obtain ⟨stat, hstat⟩ := hstatic
    exact Or.inl ⟨stat, by rw [hstat]; rfl⟩
  · obtain ⟨p0, hp0⟩ := hp0
    exact Or.inr ⟨eq29ClearedK1_P0 p0, by rw [hp0]; rfl⟩
  · obtain ⟨p0pp, hp0pp⟩ := hp0pp
    exact Or.inr ⟨eq29ClearedK1_P0pp p0pp, by rw [hp0pp]; rfl⟩
  · obtain ⟨p1, hp1⟩ := hp1
    exact Or.inr ⟨eq29ClearedK1_P1 p1, by rw [hp1]; rfl⟩

end Grassmann.Pseudorandom
