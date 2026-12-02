import Grassmann.Pseudorandom.Basis26.SecondRow.QCoordinates
import Grassmann.Pseudorandom.Basis26.GraphBasis

/-!
# The `q` coordinates of the second row through the A₇ change

In the construction of basis (26) (Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion*, ECCC TR18-006, Section 5.5, Step 2), the A₇ change replaces the
seventh Lemma A.2 block `A₇` and the matched `Δ₀` block by a graph-range/complement basis
(splitting `A₇` into `A₇a`, `A₇b` and `Δ₀` into `Δ₀'`, `Δ₀''`). The change is simultaneous: it
is repeated on the `q` side, the `q_{Δ₀}` copy of the matched `p`/`q` index. This file computes
how that change, together with the simultaneous refinement of the remaining coordinates, acts
on the original form-(18) `q` space: the `Δ₀` part is put in the range/complement basis and
the other four Lemma A.3 blocks are unchanged (`fullA7SimultaneousCoordinateEquiv_qMap`). The
`q` head (`a7QHeadIndex`) indexes the matched `q` coordinates after the change; the "rest" is
the part of the simultaneous coordinates that the A₇ change leaves unchanged.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

/-- The index type of the second row's matched `q` coordinates after the A₇ change: the split
`Δ₀` block followed by the four non-`Δ₀` fine blocks. -/
abbrev FinePartition.SevenBlockData.a7QHeadIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :=
  S.qDelta0SplitIndex H ⊕ FinePartition.A7.CoefficientShear.FineNonDeltaIndex H

/-- Change the fine matched `q` coordinates to the simultaneous A₇ head:
separate the `Δ₀` block, put it in the graph-range/complement basis, and retain the
other four Lemma A.3 blocks. -/
noncomputable def FinePartition.SevenBlockData.fineA7QCoordinateEquiv
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    (FinePartition.MatchedCoreCoordinates.FineMatchedIndex H →₀ F2) ≃ₗ[F2]
      (S.a7QHeadIndex H →₀ F2) :=
  (Finsupp.domLCongr
      (FinePartition.Wiring.fiveBlockHeadEquiv H.delta0 H.delta1 H.deltaTail
        H.omega1 H.omega2)) |>.trans
    (Finsupp.sumFinsuppLEquivProdFinsupp F2) |>.trans
    ((S.qDelta0CoordinateEquiv H).prodCongr (LinearEquiv.refl F2 _)) |>.trans
    (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm

/-- The original `q` space in the post-A₇ `q`-head coordinates: its fine-partition basis
followed by `fineA7QCoordinateEquiv`. -/
noncomputable def FinePartition.SevenBlockData.a7QHeadCoordinateEquiv
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    NormalForm.BlockCount.CoreQ A ≃ₗ[F2] (S.a7QHeadIndex H →₀ F2) :=
  H.qBasis.repr |>.trans (Finsupp.domLCongr H.partition) |>.trans
    (S.fineA7QCoordinateEquiv H)

/-- The index of a non-`Δ₀` `q` coordinate in the part of the simultaneous coordinates that
the A₇ change leaves unchanged. -/
def FinePartition.SevenBlockData.a7QNonDeltaRestIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (nonDelta : FinePartition.A7.CoefficientShear.FineNonDeltaIndex H) :
    S.a7SimultaneousRestIndex H :=
  Sum.inl (Sum.inr (Sum.inr (Sum.inl nonDelta)))

/-- The inclusion of the A₇ `q` head into the index type of the full simultaneous A₇
coefficient coordinates: `Δ₀` coordinates go to the `q`-side head, the other coordinates to
the unchanged remainder. -/
def FinePartition.SevenBlockData.a7QHeadTargetIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    S.a7QHeadIndex H → S.fullA7SimultaneousCoefficientIndex H
  | Sum.inl delta0 => Sum.inl (Sum.inr delta0)
  | Sum.inr nonDelta =>
      Sum.inl (Sum.inl (S.a7QNonDeltaRestIndex H nonDelta))

/-- A fine `Δ₀` coordinate vector is changed by the range/complement basis and included in
the `q`-side head of the simultaneous A₇ coordinates. -/
theorem FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_qDelta0
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) (delta0 : H.delta0) (a : F2) :
    S.fullA7SimultaneousCoordinateEquiv H
        (Finsupp.single
          (Sum.inl (S.a7QRestIndex H
            (Sum.inl (Sum.inl (Sum.inl (Sum.inl delta0)))))) a) =
      Finsupp.mapDomain (S.a7QHeadTargetIndex H)
        (S.fineA7QCoordinateEquiv H
          (Finsupp.single
            (Sum.inl (Sum.inl (Sum.inl (Sum.inl delta0)))) a)) := by
  have hseparate :
      S.separateQDelta0Equiv H
          (S.a7QRestIndex H
            (Sum.inl (Sum.inl (Sum.inl (Sum.inl delta0))))) =
        Sum.inr delta0 := by
    rfl
  rw [FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv,
    Basis26.refineLeftFinsuppEquiv, LinearEquiv.trans_apply,
    Basis26.sumFinsuppEquiv_single_left, LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]
  rw [FinePartition.SevenBlockData.a7SimultaneousRestCoordinateEquiv,
    Basis26.isolateAndRefineRightFinsuppEquiv, LinearEquiv.trans_apply,
    Finsupp.domLCongr_single, hseparate, LinearEquiv.trans_apply,
    Basis26.sumFinsuppEquiv_single_right, LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]
  have hhead :
      FinePartition.Wiring.fiveBlockHeadEquiv H.delta0 H.delta1 H.deltaTail
          H.omega1 H.omega2
          (Sum.inl (Sum.inl (Sum.inl (Sum.inl delta0)))) =
        Sum.inl delta0 := by
    rfl
  rw [FinePartition.SevenBlockData.fineA7QCoordinateEquiv,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    Finsupp.domLCongr_single, hhead, Basis26.sumFinsuppEquiv_single_left,
    LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]
  change
    Finsupp.sumElim
        (Finsupp.sumElim 0
          (S.qDelta0CoordinateEquiv H (Finsupp.single delta0 a))) 0 =
      Finsupp.mapDomain (S.a7QHeadTargetIndex H)
        (Finsupp.sumElim
          (S.qDelta0CoordinateEquiv H (Finsupp.single delta0 a)) 0)
  simp only [Finsupp.sumElim_eq_add, Finsupp.mapDomain_zero, zero_add, add_zero]
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  rfl

/-- Separating the `q`-side `Δ₀` block sends every other fine `q` coordinate to the part of
the simultaneous coordinates that the A₇ change leaves unchanged. -/
theorem FinePartition.SevenBlockData.separateQDelta0Equiv_a7QRest_nonDelta
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (nonDelta : FinePartition.A7.CoefficientShear.FineNonDeltaIndex H) :
    let fine :=
      (FinePartition.Wiring.fiveBlockHeadEquiv H.delta0 H.delta1 H.deltaTail
        H.omega1 H.omega2).symm (Sum.inr nonDelta)
    S.separateQDelta0Equiv H (S.a7QRestIndex H fine) =
      Sum.inl (S.a7QNonDeltaRestIndex H nonDelta) := by
  rcases nonDelta with (((delta1 | deltaTail) | omega1) | omega2) <;> rfl

/-- A non-`Δ₀` fine coordinate vector is unchanged by the simultaneous A₇ refinement and
included in the tail of the `q` head. -/
theorem FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_qNonDelta
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (nonDelta : FinePartition.A7.CoefficientShear.FineNonDeltaIndex H) (a : F2) :
    let fine :=
      (FinePartition.Wiring.fiveBlockHeadEquiv H.delta0 H.delta1 H.deltaTail
        H.omega1 H.omega2).symm (Sum.inr nonDelta)
    S.fullA7SimultaneousCoordinateEquiv H
        (Finsupp.single (Sum.inl (S.a7QRestIndex H fine)) a) =
      Finsupp.mapDomain (S.a7QHeadTargetIndex H)
        (S.fineA7QCoordinateEquiv H (Finsupp.single fine a)) := by
  let head := FinePartition.Wiring.fiveBlockHeadEquiv H.delta0 H.delta1 H.deltaTail
    H.omega1 H.omega2
  have hseparate := S.separateQDelta0Equiv_a7QRest_nonDelta H nonDelta
  change
    S.fullA7SimultaneousCoordinateEquiv H
        (Finsupp.single
          (Sum.inl (S.a7QRestIndex H (head.symm (Sum.inr nonDelta)))) a) = _
  rw [FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv,
    Basis26.refineLeftFinsuppEquiv, LinearEquiv.trans_apply,
    Basis26.sumFinsuppEquiv_single_left, LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]
  rw [FinePartition.SevenBlockData.a7SimultaneousRestCoordinateEquiv,
    Basis26.isolateAndRefineRightFinsuppEquiv, LinearEquiv.trans_apply,
    Finsupp.domLCongr_single, hseparate, LinearEquiv.trans_apply,
    Basis26.sumFinsuppEquiv_single_left, LinearEquiv.trans_apply,
    LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, map_zero,
    Basis26.sumFinsuppEquiv_symm_single_left,
    Basis26.sumFinsuppEquiv_symm_single_left]
  rw [FinePartition.SevenBlockData.fineA7QCoordinateEquiv,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    Finsupp.domLCongr_single, Equiv.apply_symm_apply,
    Basis26.sumFinsuppEquiv_single_right, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply, map_zero,
    Basis26.sumFinsuppEquiv_symm_single_right, Finsupp.mapDomain_single]
  rfl

/-- The A₇ coordinate change carries arbitrary fine matched `q` coefficients to their image
under `fineA7QCoordinateEquiv`, included by `a7QHeadTargetIndex`. -/
theorem FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_qCoordinates
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (x : FinePartition.MatchedCoreCoordinates.FineMatchedIndex H →₀ F2) :
    S.fullA7SimultaneousCoordinateEquiv H
        (S.a7MatchedCoordinateEquiv H
          (Finsupp.mapDomain (S.fullA2FineMatchedQIndex H) x)) =
      Finsupp.mapDomain (S.a7QHeadTargetIndex H)
        (S.fineA7QCoordinateEquiv H x) := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add j a x hj ha ih =>
      simp only [Finsupp.mapDomain_add, map_add]
      rw [ih]
      congr 1
      rw [Finsupp.mapDomain_single, S.a7MatchedCoordinateEquiv_single_q H]
      rcases j with ((((delta0 | delta1) | deltaTail) | omega1) | omega2)
      · exact S.fullA7SimultaneousCoordinateEquiv_qDelta0 H delta0 a
      · exact S.fullA7SimultaneousCoordinateEquiv_qNonDelta H
          (Sum.inl (Sum.inl (Sum.inl delta1))) a
      · exact S.fullA7SimultaneousCoordinateEquiv_qNonDelta H
          (Sum.inl (Sum.inl (Sum.inr deltaTail))) a
      · exact S.fullA7SimultaneousCoordinateEquiv_qNonDelta H
          (Sum.inl (Sum.inr omega1)) a
      · exact S.fullA7SimultaneousCoordinateEquiv_qNonDelta H (Sum.inr omega2) a

/-- The A₇ shear followed by the simultaneous `q`-side refinement is the range/complement
coordinate change `a7QHeadCoordinateEquiv` on the whole original `q` space. -/
theorem FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_qMap
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (q : NormalForm.BlockCount.CoreQ A) :
    S.fullA7SimultaneousCoordinateEquiv H
        (S.a7MatchedCoordinateEquiv H (S.fullA2FineMatchedQMap H q)) =
      Finsupp.mapDomain (S.a7QHeadTargetIndex H)
        (S.a7QHeadCoordinateEquiv H q) := by
  rw [FinePartition.SevenBlockData.a7QHeadCoordinateEquiv,
    LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  exact S.fullA7SimultaneousCoordinateEquiv_qCoordinates H _

end Grassmann.Pseudorandom
