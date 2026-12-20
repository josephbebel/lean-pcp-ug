import Grassmann.Pseudorandom.Eq29.Renaming.ReshuffleStatic

/-!
# The residual bijection on the mixed blocks and the `Ψ₇` tail

The residual bijection `Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting` is a
factor of the change of variables that brings the ambient coordinates into the static/live
split of §7 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), where (29) is written. Its source contains the *`v`-block*
`Eq29.VBlockIndex` (the form-(18) variables `v`, `p`, `u`, `q`, `w`) and the `Ψ₇` index of the
Lemma A.2 block `A₇`. This file shows that it sends each mixed-left block (the `p` variables on
`Δ₀'`, `Δ₀''`, `Δ₁`) to the corresponding `P` copy, each mixed-right block (the `q` variables on
the same index sets) to the corresponding `Q` copy, the `Ψ₇a` part of `Ψ₇` to the `Z0` copy
(the live coordinates `z_{Ψ₇a}`), and the `Ψ₇b` part to the static coordinates. Here
`P0 = p_{Δ₀'}`, `P0'' = p_{Δ₀''}`, `P1 = p_{Δ₁}`, and similarly for `Q`; the splits
`Ψ₇ = Ψ₇a ∪ Ψ₇b` and `Δ₀ = Δ₀' ∪ Δ₀''` are those of §5.5 Step 2. Each lemma is the concrete
instance of the corresponding `eq29ResidualRouting_abstract_*` lemma.
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

/-- The residual bijection sends the `i0`-th mixed-left `Δ₀' = Ψ₇a` position of the `v`-block
to the `P0` copy coordinate `cleanKPQ_P0Index i0`. -/
theorem Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_P0
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (i0 : Fin psi7a) :
    Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D n7 delta1 deltaTail
        omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain eDelta0 delta1Equiv
        hgamma hv hw
        (Sum.inl (Sum.inl
          ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inl (Sum.inl
              ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
                  d0Right eDelta0 delta1Equiv).symm
                (Sum.inl (Sum.inl i0))))))))) =
      Sum.inr (cleanKPQ_P0Index i0) := by
  simp only [Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting.eq_def]
  exact Eq29.AmbientRenaming.eq29ResidualRouting_abstract_P0 _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Eq29.AmbientRenaming.vBlockBasisIndexEquiv A) _
    (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a d0Right
      eDelta0 delta1Equiv) _ _ _ i0

/-- The residual bijection sends the `i0`-th mixed-left `Δ₀'' = d0Right` position of the
`v`-block to the `P0''` copy coordinate `cleanKPQ_P0ppIndex i0`. -/
theorem Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_P0pp
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (i0 : Fin d0Right) :
    Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D n7 delta1 deltaTail
        omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain eDelta0 delta1Equiv
        hgamma hv hw
        (Sum.inl (Sum.inl
          ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inl (Sum.inl
              ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
                  d0Right eDelta0 delta1Equiv).symm
                (Sum.inl (Sum.inr i0))))))))) =
      Sum.inr (cleanKPQ_P0ppIndex i0) := by
  simp only [Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting.eq_def]
  exact Eq29.AmbientRenaming.eq29ResidualRouting_abstract_P0pp _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Eq29.AmbientRenaming.vBlockBasisIndexEquiv A) _
    (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a d0Right
      eDelta0 delta1Equiv) _ _ _ i0

/-- The residual bijection sends the `i0`-th mixed-left `Δ₁` position of the `v`-block to the
`P1` copy coordinate `cleanKPQ_P1Index i0`. -/
theorem Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_P1
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (i0 : Fin delta1) :
    Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D n7 delta1 deltaTail
        omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain eDelta0 delta1Equiv
        hgamma hv hw
        (Sum.inl (Sum.inl
          ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inl (Sum.inl
              ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
                  d0Right eDelta0 delta1Equiv).symm
                (Sum.inr (Sum.inl (Sum.inl (Sum.inl i0))))))))))) =
      Sum.inr (cleanKPQ_P1Index i0) := by
  simp only [Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting.eq_def]
  exact Eq29.AmbientRenaming.eq29ResidualRouting_abstract_P1 _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Eq29.AmbientRenaming.vBlockBasisIndexEquiv A) _
    (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a d0Right
      eDelta0 delta1Equiv) _ _ _ i0

/-- The residual bijection sends the `i0`-th mixed-right `Δ₀' = Ψ₇a` position of the `v`-block
to the `Q0` copy coordinate `cleanKPQ_Q0Index i0`. -/
theorem Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_Q0
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (i0 : Fin psi7a) :
    Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D n7 delta1 deltaTail
        omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain eDelta0 delta1Equiv
        hgamma hv hw
        (Sum.inl (Sum.inl
          ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inr (Sum.inl
              ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
                  d0Right eDelta0 delta1Equiv).symm
                (Sum.inl (Sum.inl i0))))))))) =
      Sum.inr (cleanKPQ_Q0Index i0) := by
  simp only [Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting.eq_def]
  exact Eq29.AmbientRenaming.eq29ResidualRouting_abstract_Q0 _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Eq29.AmbientRenaming.vBlockBasisIndexEquiv A) _
    (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a d0Right
      eDelta0 delta1Equiv) _ _ _ i0

/-- The residual bijection sends the `i0`-th mixed-right `Δ₀'' = d0Right` position of the
`v`-block to the `Q0''` copy coordinate `cleanKPQ_Q0ppIndex i0`. -/
theorem Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_Q0pp
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (i0 : Fin d0Right) :
    Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D n7 delta1 deltaTail
        omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain eDelta0 delta1Equiv
        hgamma hv hw
        (Sum.inl (Sum.inl
          ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inr (Sum.inl
              ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
                  d0Right eDelta0 delta1Equiv).symm
                (Sum.inl (Sum.inr i0))))))))) =
      Sum.inr (cleanKPQ_Q0ppIndex i0) := by
  simp only [Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting.eq_def]
  exact Eq29.AmbientRenaming.eq29ResidualRouting_abstract_Q0pp _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Eq29.AmbientRenaming.vBlockBasisIndexEquiv A) _
    (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a d0Right
      eDelta0 delta1Equiv) _ _ _ i0

/-- The residual bijection sends the `i0`-th mixed-right `Δ₁` position of the `v`-block to the
`Q1` copy coordinate `cleanKPQ_Q1Index i0`. -/
theorem Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_Q1
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (i0 : Fin delta1) :
    Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D n7 delta1 deltaTail
        omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain eDelta0 delta1Equiv
        hgamma hv hw
        (Sum.inl (Sum.inl
          ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
            (Sum.inr (Sum.inr (Sum.inl
              ((Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a
                  d0Right eDelta0 delta1Equiv).symm
                (Sum.inr (Sum.inl (Sum.inl (Sum.inl i0))))))))))) =
      Sum.inr (cleanKPQ_Q1Index i0) := by
  simp only [Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting.eq_def]
  exact Eq29.AmbientRenaming.eq29ResidualRouting_abstract_Q1 _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Eq29.AmbientRenaming.vBlockBasisIndexEquiv A) _
    (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a d0Right
      eDelta0 delta1Equiv) _ _ _ i0

/-- The residual bijection sends the `i0`-th `Ψ₇a` position of the `Ψ₇` tail to the `Z0` copy
coordinate `cleanKPQ_Z0Index i0`. -/
theorem Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_Z0
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (i0 : Fin psi7a) :
    Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D n7 delta1 deltaTail
        omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain eDelta0 delta1Equiv
        hgamma hv hw
        (Sum.inl (Sum.inr (hZ7Domain.symm (Sum.inl i0)))) =
      Sum.inr (cleanKPQ_Z0Index i0) := by
  simp only [Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting.eq_def]
  exact Eq29.AmbientRenaming.eq29ResidualRouting_abstract_Z0 _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Eq29.AmbientRenaming.vBlockBasisIndexEquiv A) _
    (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a d0Right
      eDelta0 delta1Equiv) _ _ _ i0

/-- The residual bijection sends each `Ψ₇b` position of the `Ψ₇` tail to some static
coordinate (`Sum.inl stat`). -/
theorem Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_static_psi7b
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (i0 : Fin psi7b) :
    ∃ stat,
      Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting A D n7 delta1
          deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right hZ7Domain
          eDelta0 delta1Equiv hgamma hv hw
          (Sum.inl (Sum.inr (hZ7Domain.symm (Sum.inr i0)))) =
        Sum.inl stat := by
  simp only [Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting.eq_def]
  exact Sum.isLeft_iff.mp
    (Eq29.AmbientRenaming.eq29ResidualRouting_abstract_psi7b _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Eq29.AmbientRenaming.vBlockBasisIndexEquiv A) _
      (Eq29.AmbientRenaming.eMixSplitRouted A D delta1 deltaTail omega1 omega2 psi7a d0Right
        eDelta0 delta1Equiv) _ _ _ i0)


end

end Grassmann.Pseudorandom
