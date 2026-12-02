import Grassmann.Pseudorandom.Basis26.GraphBasis

/-!
# `P`-coordinates fixed by the simultaneous A7 refinement

In Step 2 of Section 5.5 of Khot–Minzer–Safra (ECCC TR18-006) the A7 change of `p_{Δ₀}` into
range/complement coordinates `Δ₀' ⊕ Δ₀''` must be repeated on the matched `q_{Δ₀}` block, so that
the sums `pᵢ + qᵢ` of `M₃` stay matched. The simultaneous A7 refinement
`fullA7SimultaneousCoordinateEquiv` performs this second change: it acts only on the `q`-side
(the `q` copy) `Δ₀` block, so every `P`-coordinate outside `Δ₀` keeps its value. This is used to
locate the `A₈` pivots (the `p_{Δ₁}` pivots of Lemma A.3) in the fourth row (`M₄`) of
basis (26).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The simultaneous A7 refinement fixes every `P`-coordinate outside `Δ₀`. -/
theorem FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_apply_nonDeltaP
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (x : S.fullA7CoefficientIndex H →₀ F2)
    (j : FinePartition.A7.CoefficientShear.FineNonDeltaIndex H) :
    S.fullA7SimultaneousCoordinateEquiv H x
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl j)))))) =
      x (Sum.inl (Sum.inl (Sum.inr (Sum.inl (Sum.inl j))))) := by
  simp only [FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv,
    Basis26.refineLeftFinsuppEquiv, LinearEquiv.trans_apply,
    Finsupp.sumFinsuppLEquivProdFinsupp_symm_inl, LinearEquiv.prodCongr_apply]
  simp only [FinePartition.SevenBlockData.a7SimultaneousRestCoordinateEquiv,
    Basis26.isolateAndRefineRightFinsuppEquiv, LinearEquiv.trans_apply,
    Finsupp.sumFinsuppLEquivProdFinsupp_symm_inl,
    LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
    Finsupp.fst_sumFinsuppLEquivProdFinsupp, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  rfl

end Grassmann.Pseudorandom
