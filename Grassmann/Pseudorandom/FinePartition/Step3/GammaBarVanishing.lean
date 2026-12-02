import Grassmann.Pseudorandom.FinePartition.Step3.PureLeftBasis

/-!
# The final `GammaBar` coordinates vanish on the A₁₂/A₁₃ pure-left range

This file is part of the formalization of Step 3 of §5.5 of Khot–Minzer–Safra, *Pseudorandom
sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006): clearing the `GammaBar`
coordinates (`u_{Γ̄}`, the pure-left `u` variables that are not pivots of
`A₁₂ = {u_i + σ(v,w) : i ∈ Γ}`) of the fourth row `M₄` in equation (30).  It proves the
vanishing of the coordinates; the readout on the fourth-row kernel is studied in
`Grassmann.Pseudorandom.FinePartition.Step3.GammaBarKernelReadout`.

`FinePartition.A11.FinalPureLeftBasis.finalPureLeftBasis` is the
adapted pure-left basis: its `Gamma` half is the initial A₁₂ range basis followed
by the part of `A₁₁ = {q_j + σ(·) : j ∈ Ω₂}` that Step 3 absorbs, and its `GammaBar` half is an
extension of that family.  So every pure-left vector already attained by A₁₂ (that is,
every element of `FinePartition.A11.ResidualGraph.InitialGammaRange`, which is
by definition the range of
`FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ`) has zero final
`GammaBar` coordinates (`finalPureLeftBasis_repr_gammaBar_eq_zero_of_mem_initialGammaRange`).

Read on the fourth row this says: the final `GammaBar` readout kills
`FinePartition.FourthRowRank.fourthAfterPQ`, i.e. the whole A₁₂/A₁₃ residual
(`finalPureLeftBasis_repr_gammaBar_pureLeftProjOnFourthAfterPQ_eq_zero`).
It therefore factors through
`FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel`, so only the
A₈/A₉/A₁₀ core-`(p,q)` lifts can contribute a `u_{Γ̄}` term, as in
§5.4 of the paper, where `A₉ = {q_j + σ(p_{Δ[s+1:m]}) + σ(v,u)}` keeps its `u` term.
-/

noncomputable section

namespace Grassmann.Pseudorandom



namespace FinePartition.A11.FinalPureLeftBasis

open Grassmann.Pseudorandom.FinePartition.A11.ResidualGraph Boolean

/-- The `Gamma` half of the final pure-left basis, restricted to its initial
A₁₂ part, is the chosen basis of `InitialGammaRange`. -/
theorem finalPureLeftBasis_inl_inl
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (index : InitialGammaIndex A (hPairDis := hPairDis)) :
    finalPureLeftBasis A H (Sum.inl (Sum.inl index)) =
      initialGammaBasisVector A index := by
  exact Grassmann.Pseudorandom.FinePartition.sumExtend_inl_eq
    (finalGammaFamily_linearIndependent A H) (Sum.inl index)

/-- `InitialGammaRange` is contained in the span of the initial A₁₂ part of the final
pure-left basis. -/
theorem initialGammaRange_le_span_finalPureLeftBasis_inl_inl
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis)) :
    InitialGammaRange A (hPairDis := hPairDis) ≤
      Submodule.span F2
        (Set.range (fun index : InitialGammaIndex A (hPairDis := hPairDis) =>
          finalPureLeftBasis A H (Sum.inl (Sum.inl index)))) := by
  have hbasis :
      Submodule.span F2
          (Set.range (fun index : InitialGammaIndex A (hPairDis := hPairDis) =>
            initialGammaBasisVector A index)) =
        InitialGammaRange A (hPairDis := hPairDis) := by
    let : AddCommGroup
        ↥(NormalForm.Assembly.generatedFactorFourthForm18CoefficientSubmodule A hPairDis) :=
      Submodule.addCommGroup _
    let : AddCommGroup ↥(NormalForm.BlockCount.fourthA2Kernel A hPairDis) :=
      Submodule.addCommGroup _
    change Submodule.span F2
        (Set.range (fun index =>
          (linearMapRangeFinBasis
            (FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis) index :
              FinePartition.FourthRowRank.PureLeftCoeff A))) =
      LinearMap.range
        (FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis)
    exact submodule_span_subtype_basis_eq _ _
  have hfamily :
      (fun index : InitialGammaIndex A (hPairDis := hPairDis) =>
          finalPureLeftBasis A H (Sum.inl (Sum.inl index))) =
        fun index : InitialGammaIndex A (hPairDis := hPairDis) =>
          initialGammaBasisVector A index := by
    funext index
    exact finalPureLeftBasis_inl_inl A H index
  rw [hfamily, hbasis]

/-- **Every pure-left vector already attained by A₁₂ has vanishing final
`GammaBar` coordinates.** -/
theorem finalPureLeftBasis_repr_gammaBar_eq_zero_of_mem_initialGammaRange
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (v : FinePartition.FourthRowRank.PureLeftCoeff A)
    (hv : v ∈ InitialGammaRange A (hPairDis := hPairDis))
    (gammaBar : FinalGammaBarIndex A (hPairDis := hPairDis) H) :
    (finalPureLeftBasis A H).repr v (Sum.inr gammaBar) = 0 := by
  classical
  let W : Submodule F2 (FinePartition.FourthRowRank.PureLeftCoeff A) :=
    { carrier :=
        {x | ∀ j : FinalGammaBarIndex A (hPairDis := hPairDis) H,
          (finalPureLeftBasis A H).repr x (Sum.inr j) = 0}
      add_mem' := by
        intro x y hx hy j
        simp [hx j, hy j]
      zero_mem' := by
        intro j
        simp
      smul_mem' := by
        intro c x hx j
        simp [hx j] }
  have hgen :
      Set.range (fun index : InitialGammaIndex A (hPairDis := hPairDis) =>
        finalPureLeftBasis A H (Sum.inl (Sum.inl index))) ⊆ (W : Set _) := by
    rintro x ⟨index, rfl⟩
    intro j
    rw [(finalPureLeftBasis A H).repr_self]
    exact Finsupp.single_eq_of_ne (by simp)
  have hspan :
      Submodule.span F2
        (Set.range (fun index : InitialGammaIndex A (hPairDis := hPairDis) =>
          finalPureLeftBasis A H (Sum.inl (Sum.inl index)))) ≤ W :=
    Submodule.span_le.mpr hgen
  exact hspan
    (initialGammaRange_le_span_finalPureLeftBasis_inl_inl A H hv) gammaBar

/-- **The final `GammaBar` readout kills the whole A₁₂/A₁₃ residual.**

For every `x ∈ FinePartition.FourthRowRank.fourthAfterPQ`
(the fourth-row kernel left after the seven Lemma A.2 blocks and the mixed `p,q` pivots are
removed, i.e. the A₁₂/A₁₃ block) the final `GammaBar` coordinates of its pure-left readout
vanish.  So the final `GammaBar` readout on `NormalForm.BlockCount.fourthA2Kernel` factors
through `FinePartition.FourthRowRank.corePQProjOnFourthA2Kernel`. -/
theorem finalPureLeftBasis_repr_gammaBar_pureLeftProjOnFourthAfterPQ_eq_zero
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (H :
      FinePartition.TriangularPartition
        (K := F2) (P := NormalForm.BlockCount.CoreP A) (Q := NormalForm.BlockCount.CoreQ A)
        (FinePartition.Wiring.finrank_CoreP_eq_CoreQ A)
        (NormalForm.BlockCount.corePQBlock A hPairDis))
    (x : FinePartition.FourthRowRank.fourthAfterPQ A hPairDis)
    (gammaBar : FinalGammaBarIndex A (hPairDis := hPairDis) H) :
    (finalPureLeftBasis A H).repr
        (FinePartition.FourthRowRank.pureLeftProjOnFourthAfterPQ A hPairDis x)
        (Sum.inr gammaBar) = 0 :=
  finalPureLeftBasis_repr_gammaBar_eq_zero_of_mem_initialGammaRange A H _
    (LinearMap.mem_range_self _ x) gammaBar

end FinePartition.A11.FinalPureLeftBasis

end Grassmann.Pseudorandom
