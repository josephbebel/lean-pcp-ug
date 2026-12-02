import Grassmann.Pseudorandom.Basis26.SecondRow.QRange
import Grassmann.Pseudorandom.Basis26.FirstRowSupport.A11Live

/-!
# Live `q` coordinates of the second row

TR18-006 (Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion*), §7. This file shows which coordinates of the simultaneous `q` copy (the `q`
coordinates after the Step 2 change of `p_{Δ₀}` is repeated on `q_{Δ₀}`) are live, i.e. variables
of some `K_s`, after the routing into the residual source of equation (29): exactly those in
the blocks `Q0 = q_{Δ₀'}`, `Q0'' = q_{Δ₀''}` and `Q1 = q_{Δ₁}` of
`K₂ = (q_{Δ₀∪Δ₁}, z_{Ψ₁}, z_{Ψ₃}, z_{Ψ₅}, z_{Ψ₇a})`; every other `q` coordinate is static.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The index type of the `q` copy in the routed residual source of equation (29), as a sum of
numbered blocks: `psi7a ⊕ d0Right` (the `Δ₀ = Δ₀' ∪ Δ₀''` part, with `|Δ₀'| = |Ψ₇a|`),
`delta1`, `deltaTail`, `omega1`, `omega2`, and the pure-right block `w`. -/
abbrev Basis26.RoutedQSourceIndex
    (w psi7a d0Right delta1 deltaTail omega1 omega2 : ℕ) :=
  (((Fin psi7a ⊕ Fin d0Right) ⊕
      (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2)) ⊕ Fin w)

/-- The inclusion of a `q`-copy coordinate into the full routed residual source index. -/
def Basis26.routedQSource
    {g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1
      omega2 : ℕ}
    (q : Basis26.RoutedQSourceIndex w psi7a d0Right delta1 deltaTail omega1 omega2) :
    Eq29.RoutedResidualSourceIndex g rRows v gamma gammaBar w psi7b psi7a
      d0Right delta1 deltaTail omega1 omega2 :=
  Sum.inl (Sum.inl (Sum.inr (Sum.inr q)))

/-- The routed residual equivalence sends every `q`-copy coordinate either to a static
coordinate or to exactly one of the three `q` blocks `Q0`, `Q0''`, `Q1`. -/
theorem Basis26.residualAtomEquiv_apply_qSource
    (g rRows v gamma gammaBar w psi7b psi7a d0Right delta1 deltaTail omega1
      omega2 : ℕ)
    (q : Basis26.RoutedQSourceIndex w psi7a d0Right delta1 deltaTail omega1 omega2) :
    (∃ stat : CleanKAmbientStaticIndex g (rRows + 0 + 0 + 0) v deltaTail
        omega1 omega2 gamma gammaBar w psi7b,
      Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b psi7a
          d0Right delta1 deltaTail omega1 omega2 (Basis26.routedQSource q) =
        Sum.inl stat) ∨
      (∃ i : Fin psi7a,
        Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b psi7a
            d0Right delta1 deltaTail omega1 omega2 (Basis26.routedQSource q) =
          Sum.inr (cleanKPQ_Q0Index i)) ∨
      (∃ i : Fin d0Right,
        Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b psi7a
            d0Right delta1 deltaTail omega1 omega2 (Basis26.routedQSource q) =
          Sum.inr (cleanKPQ_Q0ppIndex i)) ∨
      ∃ i : Fin delta1,
        Eq29.routedResidualAtomEquiv g rRows v gamma gammaBar w psi7b psi7a
            d0Right delta1 deltaTail omega1 omega2 (Basis26.routedQSource q) =
          Sum.inr (cleanKPQ_Q1Index i) := by
  rcases q with mixed | pureRight
  · rcases mixed with delta0 | nonDelta
    · rcases delta0 with q0 | q0pp
      · exact Or.inr (Or.inl ⟨q0, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨q0pp, rfl⟩))
    · rcases nonDelta with deltaOneTailOmegaOne | omegaTwo
      · rcases deltaOneTailOmegaOne with deltaOneTail | omegaOne
        · rcases deltaOneTail with deltaOne | deltaTail
          · exact Or.inr (Or.inr (Or.inr ⟨deltaOne, rfl⟩))
          · exact Or.inl ⟨_, rfl⟩
        · exact Or.inl ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
  · exact Or.inl ⟨_, rfl⟩

/-- Every simultaneous `q`-copy coordinate is sent either to a static coordinate or to one of
the three `q` blocks of the `K₂` target. -/
theorem Basis26.Source.simultaneousStaticLiveEquiv_apply_q_source_case
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (q : source.sharedA2.simultaneousQIndex source.finePartition) :
    (∃ stat : source.simultaneousStaticIndex A,
      source.simultaneousStaticLiveEquiv A
          (source.simultaneousOriginalQIndex A q) = Sum.inl stat) ∨
      ∃ k : Eq29.ClearedK2Index source.sharedA2.n1 source.sharedA2.n3
          source.sharedA2.n5 source.a7Rank source.a7ComplementCount
          source.delta1Count,
        source.simultaneousStaticLiveEquiv A
            (source.simultaneousOriginalQIndex A q) =
          Sum.inr (eq29ClearedK2Target
            (sigma2 := source.sharedA2.n2) (sigma4 := source.sharedA2.n4)
            (phi6 := source.sharedA2.n6) k) := by
  let routedQ := source.simultaneousQRoutingEquiv A q
  have hroute := source.simultaneousStaticLiveEquiv_apply_originalResidualIndex A
    (source.sharedA2.simultaneousResidualQIndex A source.finePartition q)
  rw [Basis26.Source.simultaneousRoutedResidualIndex,
    Basis26.Source.simultaneousResidualRoutingEquiv_apply_q]
    at hroute
  change
    (∃ stat : source.simultaneousStaticIndex A,
      source.simultaneousStaticLiveEquiv A
          (source.simultaneousOriginalResidualIndex A
            (source.sharedA2.simultaneousResidualQIndex A source.finePartition q)) =
        Sum.inl stat) ∨
      ∃ k : Eq29.ClearedK2Index source.sharedA2.n1 source.sharedA2.n3
          source.sharedA2.n5 source.a7Rank source.a7ComplementCount
          source.delta1Count,
        source.simultaneousStaticLiveEquiv A
            (source.simultaneousOriginalResidualIndex A
              (source.sharedA2.simultaneousResidualQIndex A source.finePartition q)) =
          Sum.inr (eq29ClearedK2Target
            (sigma2 := source.sharedA2.n2) (sigma4 := source.sharedA2.n4)
            (phi6 := source.sharedA2.n6) k)
  rw [hroute]
  rcases Basis26.residualAtomEquiv_apply_qSource
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFourwiseIntersection A))
      (Module.finrank F2
        (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
      (NormalForm.BlockCounts.coreIntersectionCount A)
      (FinePartition.FourthRowRank.fourthGamma A hPairDis)
      (FinePartition.FourthRowRank.fourthGammaBar A hPairDis)
      (NormalForm.BlockCounts.pureRightCount A) source.a7KernelCount source.a7Rank
      source.a7ComplementCount source.delta1Count source.deltaTailCount
      source.omega1Count source.omega2Count routedQ with
    hstatic | hq0 | hq0pp | hq1
  · obtain ⟨stat, hstat⟩ := hstatic
    unfold Basis26.routedQSource at hstat
    exact Or.inl ⟨stat, by rw [hstat]; rfl⟩
  · obtain ⟨q0, hq0⟩ := hq0
    unfold Basis26.routedQSource at hq0
    exact Or.inr ⟨eq29ClearedK2_Q0 q0, by rw [hq0]; rfl⟩
  · obtain ⟨q0pp, hq0pp⟩ := hq0pp
    unfold Basis26.routedQSource at hq0pp
    exact Or.inr ⟨eq29ClearedK2_Q0pp q0pp, by rw [hq0pp]; rfl⟩
  · obtain ⟨q1, hq1⟩ := hq1
    unfold Basis26.routedQSource at hq1
    exact Or.inr ⟨eq29ClearedK2_Q1 q1, by rw [hq1]; rfl⟩

end Grassmann.Pseudorandom
