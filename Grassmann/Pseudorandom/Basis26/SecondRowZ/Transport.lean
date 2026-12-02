import Grassmann.Pseudorandom.Basis26.SecondRowZ.Shear

/-!
# Transport of the `Z` blocks through the `A₇` step

The four `Z` blocks `Z1`, `Z3`, `Z5`, `Z7` produced by the `A₂` step are sent, by the matched
`A₇` coordinate change followed by the simultaneous `q`-side refinement, to the five
equation-(26) blocks `Z1`, `Z3`, `Z5`, `Psi7a`, `Psi7b`
(`FinePartition.SevenBlockData.a7ZActualTransport_eq_semantic`). Equation (26) is the basis of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- The matched `A₇` coordinate change followed by the simultaneous refinement sends every
`CleanKAYZCopiesIndex` coordinate to the same coordinate of the unchanged clean summand. -/
theorem FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_clean
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (x : CleanKAYZCopiesIndex S.n1 S.n2 S.n3 S.n4 S.n5 S.n6 →₀ F2) :
    S.fullA7SimultaneousCoordinateEquiv H
        (S.a7MatchedCoordinateEquiv H
          (Finsupp.mapDomain (fun c => Sum.inr (Sum.inl c)) x)) =
      Finsupp.mapDomain (fun c => Sum.inl (Sum.inl (Sum.inr c))) x := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add c a x hc ha ih =>
      simp only [Finsupp.mapDomain_add, map_add, ih]
      congr 1
      rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]
      have hmatched :
          S.a7MatchedCoordinateEquiv H
              (Finsupp.single (Sum.inr (Sum.inl c)) a) =
            Finsupp.single (Sum.inl (Sum.inr c)) a := by
        rw [FinePartition.SevenBlockData.a7MatchedCoordinateEquiv,
          LinearEquiv.trans_apply, Finsupp.domLCongr_single]
        change
          ((Finsupp.sumFinsuppLEquivProdFinsupp F2).trans
            (((LinearEquiv.refl F2 _).prodCongr
              ((Finsupp.sumFinsuppLEquivProdFinsupp F2).trans
                (S.a7CoefficientCoordinateEquiv H))).trans
                  (Finsupp.sumFinsuppLEquivProdFinsupp F2).symm))
            (Finsupp.single (Sum.inl (Sum.inr c)) a) = _
        rw [LinearEquiv.trans_apply, Basis26.sumFinsuppEquiv_single_left,
          LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
          LinearEquiv.refl_apply, map_zero,
          Basis26.sumFinsuppEquiv_symm_single_left]
      rw [hmatched]
      apply Basis26.refineLeftFinsuppEquiv_single_left
      apply Basis26.isolateAndRefineRightFinsuppEquiv_single_left
      rfl

/-- The simultaneous `q`-side refinement fixes the right `A₇` coefficient summand, including
both `Psi7a` and `Psi7b`. -/
theorem FinePartition.SevenBlockData.fullA7SimultaneousCoordinateEquiv_right
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis)
    (x : S.a7CoefficientIndex H →₀ F2) :
    S.fullA7SimultaneousCoordinateEquiv H (Finsupp.mapDomain Sum.inr x) =
      Finsupp.mapDomain Sum.inr x := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add j a x hj ha ih =>
      simp only [Finsupp.mapDomain_add, map_add, ih]
      congr 1
      rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]
      exact Basis26.refineLeftFinsuppEquiv_single_right _ j a

/-- The index type of the four `Z` blocks `Z1`, `Z3`, `Z5`, `Z7` after the `A₂` step, before
`Z7` is split into the range and kernel parts of the `A₇` step. -/
abbrev FinePartition.SevenBlockData.a2ZIndex
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis) :=
  ((Fin S.n1 ⊕ Fin S.n3) ⊕ Fin S.n5) ⊕ Fin S.n7

/-- The transport of the four `Z` blocks by the composite coordinate change: `a2ZTargetIndex`,
then the matched `A₇` coordinate change, then the simultaneous refinement. -/
noncomputable def FinePartition.SevenBlockData.a7ZActualTransport
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    (S.a2ZIndex →₀ F2) →ₗ[F2] (S.fullA7SimultaneousCoefficientIndex H →₀ F2) :=
  (S.fullA7SimultaneousCoordinateEquiv H).toLinearMap.comp
    ((S.a7MatchedCoordinateEquiv H).toLinearMap.comp
      ((Finsupp.lmapDomain F2 F2 Sum.inr).comp
        (Finsupp.lmapDomain F2 F2 S.a2ZTargetIndex)))

/-- The transport of the four `Z` blocks prescribed by equation (26): refine by
`a7ZRefinementEquiv` and send each coordinate to its block `Z1`, `Z3`, `Z5`, `Psi7a` or
`Psi7b` (`a7ZTargetIndex`). -/
noncomputable def FinePartition.SevenBlockData.a7ZSemanticTransport
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    (S.a2ZIndex →₀ F2) →ₗ[F2] (S.fullA7SimultaneousCoefficientIndex H →₀ F2) :=
  (Finsupp.lmapDomain F2 F2 (S.a7ZTargetIndex H)).comp
    (S.a7ZRefinementEquiv H).toLinearMap

/-- The composite coordinate change `a7ZActualTransport` equals the equation-(26) transport
`a7ZSemanticTransport` on all four `Z` blocks. -/
theorem FinePartition.SevenBlockData.a7ZActualTransport_eq_semantic
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
    {hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
    (S : FinePartition.SevenBlockData A hPairDis)
    (H : Basis26.FinePartition A hPairDis) :
    S.a7ZActualTransport H = S.a7ZSemanticTransport H := by
  apply Finsupp.lhom_ext
  intro j a
  change
    S.fullA7SimultaneousCoordinateEquiv H
        (S.a7MatchedCoordinateEquiv H
          (Finsupp.mapDomain Sum.inr
            (Finsupp.mapDomain S.a2ZTargetIndex (Finsupp.single j a)))) =
      Finsupp.mapDomain (S.a7ZTargetIndex H)
        (S.a7ZRefinementEquiv H (Finsupp.single j a))
  rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  rcases j with head | z7
  · rcases head with ((z1 | z3) | z5)
    · have htarget :
          S.a2ZTargetIndex (Sum.inl (Sum.inl (Sum.inl z1))) =
            Sum.inl (cleanKAYZ_Z1Index z1) := by
        rfl
      rw [htarget]
      have hclean := S.fullA7SimultaneousCoordinateEquiv_clean H
        (Finsupp.single (cleanKAYZ_Z1Index z1) a)
      rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single] at hclean
      rw [hclean]
      simp only [FinePartition.SevenBlockData.a7ZRefinementEquiv,
        LinearEquiv.trans_apply, Basis26.sumFinsuppEquiv_single_left,
        LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, map_zero]
      rw [Basis26.sumFinsuppEquiv_symm_single_left, Finsupp.mapDomain_single]
      rfl
    · have htarget :
          S.a2ZTargetIndex (Sum.inl (Sum.inl (Sum.inr z3))) =
            Sum.inl (cleanKAYZ_Z3Index z3) := by
        rfl
      rw [htarget]
      have hclean := S.fullA7SimultaneousCoordinateEquiv_clean H
        (Finsupp.single (cleanKAYZ_Z3Index z3) a)
      rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single] at hclean
      rw [hclean]
      simp only [FinePartition.SevenBlockData.a7ZRefinementEquiv,
        LinearEquiv.trans_apply, Basis26.sumFinsuppEquiv_single_left,
        LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, map_zero]
      rw [Basis26.sumFinsuppEquiv_symm_single_left, Finsupp.mapDomain_single]
      rfl
    · have htarget :
          S.a2ZTargetIndex (Sum.inl (Sum.inr z5)) =
            Sum.inl (cleanKAYZ_Z5Index z5) := by
        rfl
      rw [htarget]
      have hclean := S.fullA7SimultaneousCoordinateEquiv_clean H
        (Finsupp.single (cleanKAYZ_Z5Index z5) a)
      rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single] at hclean
      rw [hclean]
      simp only [FinePartition.SevenBlockData.a7ZRefinementEquiv,
        LinearEquiv.trans_apply, Basis26.sumFinsuppEquiv_single_left,
        LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, map_zero]
      rw [Basis26.sumFinsuppEquiv_symm_single_left, Finsupp.mapDomain_single]
      rfl
  · have htarget : S.a2ZTargetIndex (Sum.inr z7) = Sum.inr z7 := by
      rfl
    rw [htarget]
    have hsplit := LinearMap.congr_fun (S.a7Z7Shear_eq_split H)
      (Finsupp.single z7 a)
    unfold FinePartition.SevenBlockData.a7Z7Shear
      FinePartition.SevenBlockData.a7Z7Split at hsplit
    simp only [LinearMap.comp_apply, LinearMap.inl_apply] at hsplit
    change
      S.a7CoefficientCoordinateEquiv H (Finsupp.single z7 a, 0) =
        Finsupp.mapDomain Sum.inl
          (S.a7DomainCoordinateEquiv H (Finsupp.single z7 a)) at hsplit
    have hsingle :
        Finsupp.mapDomain (S.fullA2Z7Index H) (Finsupp.single z7 a) =
          Finsupp.single (Sum.inr (Sum.inr z7)) a :=
      Finsupp.mapDomain_single
    rw [← hsingle, S.a7MatchedCoordinateEquiv_z7 H]
    rw [S.fullA7SimultaneousCoordinateEquiv_right H, hsplit]
    simp only [FinePartition.SevenBlockData.a7ZRefinementEquiv,
      LinearEquiv.trans_apply, Basis26.sumFinsuppEquiv_single_right,
      LinearEquiv.prodCongr_apply, map_zero]
    let x := S.a7DomainCoordinateEquiv H (Finsupp.single z7 a)
    let split :
        (((Fin S.n1 ⊕ Fin S.n3) ⊕ Fin S.n5) ⊕ S.simultaneousZ7Index H →₀ F2) ≃ₗ[F2]
          ((((Fin S.n1 ⊕ Fin S.n3) ⊕ Fin S.n5) →₀ F2) ×
            (S.simultaneousZ7Index H →₀ F2)) :=
      Finsupp.sumFinsuppLEquivProdFinsupp F2
    change Finsupp.mapDomain Sum.inr (Finsupp.mapDomain Sum.inl x) =
      Finsupp.mapDomain (S.a7ZTargetIndex H)
        (split.symm (0, x))
    have hright : split.symm (0, x) = Finsupp.mapDomain Sum.inr x := by
      have hs := FinePartition.MatchedCoreCoordinates.sumEquiv_mapDomain_inr
        (α := (Fin S.n1 ⊕ Fin S.n3) ⊕ Fin S.n5) x
      calc
        split.symm (0, x) = split.symm (split (Finsupp.mapDomain Sum.inr x)) :=
          congrArg split.symm hs.symm
        _ = Finsupp.mapDomain Sum.inr x := split.symm_apply_apply _
    rw [hright]
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    rfl

end Grassmann.Pseudorandom
