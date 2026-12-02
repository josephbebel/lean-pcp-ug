import Grassmann.Pseudorandom.Basis26.Private.StaticCoordinates
import Grassmann.Pseudorandom.Basis26.ThirdRow.MatchedCoordinates

/-!
# Private live coordinates in basis (26)

This file is part of the construction of basis (26) of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006): the coordinates of `M₁x, …, M₄x`
displayed at the start of §7, produced by the normal-form steps of §§5.1–5.5. It is the live
counterpart of `Grassmann.Pseudorandom.Basis26.Private.StaticCoordinates`; the *live*
coordinates are the `K` variables of the §7 split, on which the factors are Fourier-expanded.

The three duplicated live blocks `Δ₀'` (of size `|Ψ₇a|`), `Δ₀''` (count `d0Right`) and `Δ₁` have
matched semantic `P`/`Q` copies `p_j`, `q_j`, as the private static blocks `Δ_[2:m]`, `Ω₁`, `Ω₂`
do, and they arise from the same Lemma A.3 index assignment. In the matched `p`/`q` (*head*)
coordinates after the `A₇` change of §5.5 Step 2, the `Δ₀` pair lies in the `qDelta0SplitIndex`
summand (the range/complement split of `Δ₀`), and `Δ₁` in the first slot of the fine non-`Δ₀`
index type.

This file identifies those copies before any row-specific coefficient calculation, and proves
`Basis26.Source.mixedDiagonal_privateLive_eq`, the live counterpart of
`Basis26.Source.mixedDiagonal_privateStatic_eq`, which is the geometric input of
`Basis26.Source.thirdRow_livePQ_eq`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The three matched live `P`/`Q` blocks of equation (26): `Δ₀'` (indexed like `Ψ₇a`),
`Δ₀''` and `Δ₁`. -/
abbrev Basis26.Source.LivePQSlot
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis) :=
  (Fin source.a7Rank ⊕ Fin source.a7ComplementCount) ⊕ Fin source.delta1Count

/-- The matched head coordinate (after the `A₇` change) underlying one live `P`/`Q` pair. The
two `Δ₀` cases are the `Δ₀` split of the head after `A₇`; the `Δ₁` case is the first slot of the
fine non-`Δ₀` index type. -/
def Basis26.Source.privateLiveHeadIndex
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (slot : source.LivePQSlot) :
    source.sharedA2.a7PHeadIndex source.finePartition :=
  match slot with
  | Sum.inl d0 => Sum.inl d0
  | Sum.inr j =>
      Sum.inr (source.nonDeltaCountEquiv.symm (Sum.inl (Sum.inl (Sum.inl j))))

/-- The semantic live `P` copy of a matched `Δ₀'`/`Δ₀''`/`Δ₁` coordinate. -/
def Basis26.Source.privatePLiveIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (slot : source.LivePQSlot) :
    CleanKPQCopiesIndex source.a7Rank source.a7ComplementCount
      source.delta1Count :=
  match slot with
  | Sum.inl (Sum.inl j) => cleanKPQ_P0Index j
  | Sum.inl (Sum.inr j) => cleanKPQ_P0ppIndex j
  | Sum.inr j => cleanKPQ_P1Index j

/-- The semantic live `Q` copy of the same matched coordinate. -/
def Basis26.Source.privateQLiveIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (slot : source.LivePQSlot) :
    CleanKPQCopiesIndex source.a7Rank source.a7ComplementCount
      source.delta1Count :=
  match slot with
  | Sum.inl (Sum.inl j) => cleanKPQ_Q0Index j
  | Sum.inl (Sum.inr j) => cleanKPQ_Q0ppIndex j
  | Sum.inr j => cleanKPQ_Q1Index j

/-- The `P` copy of a live head is sent to its semantic live `P` slot. -/
theorem Basis26.Source.privateLivePHead_route
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (slot : source.LivePQSlot) :
    source.simultaneousStaticLiveEquiv A
        (Sum.inl (Sum.inl
          (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition
            (source.privateLiveHeadIndex A slot)))) =
      Sum.inr (Sum.inr (source.privatePLiveIndex slot)) := by
  rcases slot with d0 | j
  · have hroute :
        source.simultaneousPRoutingEquiv A (Sum.inl (Sum.inl d0)) =
          Sum.inl (Sum.inl d0) := rfl
    have h := source.simultaneousStaticLiveEquiv_apply_originalResidualIndex A
      (source.sharedA2.simultaneousResidualPIndex A source.finePartition
        (Sum.inl (Sum.inl d0)))
    rw [Basis26.Source.simultaneousRoutedResidualIndex,
      Basis26.Source.simultaneousResidualRoutingEquiv_apply_p, hroute] at h
    rcases d0 with j | j <;> exact h.trans rfl
  · let fine :
        (((Fin source.delta1Count ⊕ Fin source.deltaTailCount) ⊕
          Fin source.omega1Count) ⊕ Fin source.omega2Count) :=
      Sum.inl (Sum.inl (Sum.inl j))
    let head := source.nonDeltaCountEquiv.symm fine
    have hfine : source.nonDeltaCountEquiv head = fine :=
      source.nonDeltaCountEquiv.apply_symm_apply fine
    have hroute :
        source.simultaneousPRoutingEquiv A (Sum.inl (Sum.inr head)) =
          Sum.inl (Sum.inr fine) := by
      change Sum.inl (Sum.inr (source.nonDeltaCountEquiv head)) = _
      rw [hfine]
    have h := source.simultaneousStaticLiveEquiv_apply_originalResidualIndex A
      (source.sharedA2.simultaneousResidualPIndex A source.finePartition
        (Sum.inl (Sum.inr head)))
    rw [Basis26.Source.simultaneousRoutedResidualIndex,
      Basis26.Source.simultaneousResidualRoutingEquiv_apply_p, hroute] at h
    exact h.trans rfl

/-- The `Q` copy of the same live head is sent to its semantic live `Q` slot. -/
theorem Basis26.Source.privateLiveQHead_route
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (source : Basis26.Source A hPairDis)
    (slot : source.LivePQSlot) :
    source.simultaneousStaticLiveEquiv A
        (Sum.inl (Sum.inl
          (source.sharedA2.a7QHeadTargetIndex source.finePartition
            (source.privateLiveHeadIndex A slot)))) =
      Sum.inr (Sum.inr (source.privateQLiveIndex slot)) := by
  rcases slot with d0 | j
  · have hroute :
        source.simultaneousQRoutingEquiv A (Sum.inl (Sum.inl d0)) =
          Sum.inl (Sum.inl d0) := rfl
    have h := source.simultaneousStaticLiveEquiv_apply_originalResidualIndex A
      (source.sharedA2.simultaneousResidualQIndex A source.finePartition
        (Sum.inl (Sum.inl d0)))
    rw [Basis26.Source.simultaneousRoutedResidualIndex,
      Basis26.Source.simultaneousResidualRoutingEquiv_apply_q, hroute] at h
    rcases d0 with j | j <;> exact h.trans rfl
  · let fine :
        (((Fin source.delta1Count ⊕ Fin source.deltaTailCount) ⊕
          Fin source.omega1Count) ⊕ Fin source.omega2Count) :=
      Sum.inl (Sum.inl (Sum.inl j))
    let head := source.nonDeltaCountEquiv.symm fine
    have hfine : source.nonDeltaCountEquiv head = fine :=
      source.nonDeltaCountEquiv.apply_symm_apply fine
    have hroute :
        source.simultaneousQRoutingEquiv A (Sum.inl (Sum.inr head)) =
          Sum.inl (Sum.inr fine) := by
      change Sum.inl (Sum.inr (source.nonDeltaCountEquiv head)) = _
      rw [hfine]
    have h := source.simultaneousStaticLiveEquiv_apply_originalResidualIndex A
      (source.sharedA2.simultaneousResidualQIndex A source.finePartition
        (Sum.inl (Sum.inr head)))
    rw [Basis26.Source.simultaneousRoutedResidualIndex,
      Basis26.Source.simultaneousResidualRoutingEquiv_apply_q, hroute] at h
    exact h.trans rfl

/-! ### Separation of the `P` and `Q` head targets -/

/-- The simultaneous `P` head targets are disjoint from the `Q` head targets. -/
theorem FinePartition.SevenBlockData.pHeadTarget_notMem_range_qHeadTarget
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (j : S.a7PHeadIndex H) :
    S.a7SimultaneousPHeadTargetIndex H j ∉
      Set.range (S.a7QHeadTargetIndex H) := by
  rcases j with j | j
  all_goals
    rintro ⟨k, hk⟩
    rcases k with k | k
    all_goals cases hk

/-- The `Q` head targets are disjoint from the simultaneous `P` head targets. -/
theorem FinePartition.SevenBlockData.qHeadTarget_notMem_range_pHeadTarget
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (j : S.a7PHeadIndex H) :
    S.a7QHeadTargetIndex H j ∉
      Set.range (S.a7SimultaneousPHeadTargetIndex H) := by
  rcases j with j | j
  all_goals
    rintro ⟨k, hk⟩
    rcases k with k | k
    all_goals cases hk

/-! ### The live counterpart of `mixedDiagonal_privateStatic_eq` -/

/-- A physical mixed diagonal has equal final live `P` and `Q` coefficients on every matched live
coordinate. The proof is that of `Basis26.Source.mixedDiagonal_privateStatic_eq`, with
`privateLivePHead_route` / `privateLiveQHead_route` in place of the static ones. -/
theorem Basis26.Source.mixedDiagonal_privateLive_eq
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
    (p : NormalForm.BlockCount.CoreP A)
    (slot : source.LivePQSlot) :
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
          (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
            (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
              source.finePartition
              (Basis26.fullPAxisMap A U p + Basis26.fullQAxisMap A U p))))
        (Sum.inr (Sum.inr (source.privatePLiveIndex slot))) =
      source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain (Function.Embedding.inl.trans Function.Embedding.inl)
          (source.sharedA2.fullA7SimultaneousCoordinateEquiv source.finePartition
            (source.sharedA2.fullBasis26CoordinateEquiv A hnormal hUsup
              source.finePartition
              (Basis26.fullPAxisMap A U p + Basis26.fullQAxisMap A U p))))
        (Sum.inr (Sum.inr (source.privateQLiveIndex slot))) := by
  rw [source.mixedDiagonalCoordinates_apply_of_pureLeft_eq_zero A hnormal hUsup p
      (Sum.inr (Sum.inr (source.privatePLiveIndex slot)))
      (fun u a =>
        source.simultaneousStaticLiveCoordinateEquiv_single_pureLeft_live A u a
          (Sum.inr (source.privatePLiveIndex slot))),
    source.mixedDiagonalCoordinates_apply_of_pureLeft_eq_zero A hnormal hUsup p
      (Sum.inr (Sum.inr (source.privateQLiveIndex slot)))
      (fun u a =>
        source.simultaneousStaticLiveCoordinateEquiv_single_pureLeft_live A u a
          (Sum.inr (source.privateQLiveIndex slot)))]
  let head := source.sharedA2.a7QHeadCoordinateEquiv source.finePartition p
  let j := source.privateLiveHeadIndex A slot
  let outer :
      source.sharedA2.fullA7SimultaneousCoefficientIndex source.finePartition ↪
        ((source.sharedA2.fullA7SimultaneousCoefficientIndex
              source.finePartition ⊕
            Fin (Module.finrank F2
              (NormalForm.Assembly.generatedFactorFirstThreeIntersection A))) ⊕
          Fin (Module.finrank F2
            (NormalForm.Assembly.generatedFactorFourwiseIntersection A))) :=
    Function.Embedding.inl.trans Function.Embedding.inl
  have hp := source.privateLivePHead_route A slot
  have hq := source.privateLiveQHead_route A slot
  have hpInjective : Function.Injective
      (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition) := by
    intro x y hxy
    rcases x with x | x <;> rcases y with y | y
    all_goals cases hxy
    all_goals rfl
  have hqInjective : Function.Injective
      (source.sharedA2.a7QHeadTargetIndex source.finePartition) := by
    intro x y hxy
    rcases x with x | x <;> rcases y with y | y
    all_goals cases hxy
    all_goals rfl
  have hpNotQ :
      source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition j ∉
        Set.range
          (source.sharedA2.a7QHeadTargetIndex source.finePartition) :=
    source.sharedA2.pHeadTarget_notMem_range_qHeadTarget source.finePartition j
  have hqNotP :
      source.sharedA2.a7QHeadTargetIndex source.finePartition j ∉
        Set.range
          (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition) :=
    source.sharedA2.qHeadTarget_notMem_range_pHeadTarget source.finePartition j
  change
    source.simultaneousStaticLiveCoordinateEquiv A
        (Finsupp.mapDomain outer
          (Finsupp.mapDomain
              (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition)
              head +
            Finsupp.mapDomain
              (source.sharedA2.a7QHeadTargetIndex source.finePartition) head))
        (Sum.inr (Sum.inr (source.privatePLiveIndex slot))) = _
  change
    (Finsupp.mapDomain outer
        (Finsupp.mapDomain
            (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition)
            head +
          Finsupp.mapDomain
            (source.sharedA2.a7QHeadTargetIndex source.finePartition) head))
        ((source.simultaneousStaticLiveEquiv A).symm
          (Sum.inr (Sum.inr (source.privatePLiveIndex slot)))) =
      (Finsupp.mapDomain outer
        (Finsupp.mapDomain
            (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition)
            head +
          Finsupp.mapDomain
            (source.sharedA2.a7QHeadTargetIndex source.finePartition) head))
        ((source.simultaneousStaticLiveEquiv A).symm
          (Sum.inr (Sum.inr (source.privateQLiveIndex slot))))
  rw [show (source.simultaneousStaticLiveEquiv A).symm
        (Sum.inr (Sum.inr (source.privatePLiveIndex slot))) =
      Sum.inl (Sum.inl
        (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition j)) by
      exact (source.simultaneousStaticLiveEquiv A).symm_apply_eq.mpr hp.symm]
  rw [show (source.simultaneousStaticLiveEquiv A).symm
        (Sum.inr (Sum.inr (source.privateQLiveIndex slot))) =
      Sum.inl (Sum.inl
        (source.sharedA2.a7QHeadTargetIndex source.finePartition j)) by
      exact (source.simultaneousStaticLiveEquiv A).symm_apply_eq.mpr hq.symm]
  have houter
      (k : source.sharedA2.fullA7SimultaneousCoefficientIndex
        source.finePartition) :
      (Finsupp.mapDomain outer
          (Finsupp.mapDomain
              (source.sharedA2.a7SimultaneousPHeadTargetIndex
                source.finePartition) head +
            Finsupp.mapDomain
              (source.sharedA2.a7QHeadTargetIndex source.finePartition) head))
          (outer k) =
        (Finsupp.mapDomain
              (source.sharedA2.a7SimultaneousPHeadTargetIndex
                source.finePartition) head +
            Finsupp.mapDomain
              (source.sharedA2.a7QHeadTargetIndex source.finePartition) head) k := by
    exact Finsupp.mapDomain_apply_of_injective outer.injective _ _
  change
    (Finsupp.mapDomain outer
        (Finsupp.mapDomain
            (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition)
            head +
          Finsupp.mapDomain
            (source.sharedA2.a7QHeadTargetIndex source.finePartition) head))
        (outer
          (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition j)) =
      (Finsupp.mapDomain outer
        (Finsupp.mapDomain
            (source.sharedA2.a7SimultaneousPHeadTargetIndex source.finePartition)
            head +
          Finsupp.mapDomain
            (source.sharedA2.a7QHeadTargetIndex source.finePartition) head))
        (outer (source.sharedA2.a7QHeadTargetIndex source.finePartition j))
  rw [houter, houter]
  simp only [Finsupp.add_apply]
  rw [Finsupp.mapDomain_apply_of_injective hpInjective,
    Finsupp.mapDomain_of_notMem_range _ _ hpNotQ,
    Finsupp.mapDomain_of_notMem_range _ _ hqNotP,
    Finsupp.mapDomain_apply_of_injective hqInjective]
  simp

end Grassmann.Pseudorandom
