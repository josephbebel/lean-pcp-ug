import Grassmann.Pseudorandom.Eq29.Renaming.QRouting

/-!
# Images of form-(18) positions under the named-block relabeling

These eight lemmas compute, by `rfl`, the image under
`NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv` of each kind of form-(18)
position: the `a` block, the `v`-core, mixed-left `p`, pure-left `u`, mixed-right `q` and
pure-right `w` positions of the V block, the `y`-tail, and the `z`-tail.  The results are stated
in the form that the equation-(29) routing lemmas rewrite with (V-block positions through
`Eq29.AmbientRenaming.vBlockBasisIndexEquiv`).
-/

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

/-- The `a` raw position maps to the Σ (A) block via `σ.equiv`. -/
theorem Eq29.AmbientRenaming.namedBlockEquiv_apply_ablock
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (σ : NormalForm.BlockBridge.SigmaPartition (Module.Basis.ofVectorSpaceIndex F2 U))
    (φ : NormalForm.BlockBridge.PhiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A))
    (ψ : NormalForm.BlockBridge.PsiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (aRaw : NormalForm.BlockBridge.AIndex (Module.Basis.ofVectorSpaceIndex F2 U)) :
    NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U σ φ ψ
        (Sum.inl aRaw) =
      Sum.inl (σ.equiv aRaw) := by
  rfl

/-- The `v`-core raw position maps to the V-block V-slot (in `vBlockBasisIndexEquiv`
form). -/
theorem Eq29.AmbientRenaming.namedBlockEquiv_apply_vcore
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (σ : NormalForm.BlockBridge.SigmaPartition (Module.Basis.ofVectorSpaceIndex F2 U))
    (φ : NormalForm.BlockBridge.PhiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A))
    (ψ : NormalForm.BlockBridge.PsiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (vRaw : NormalForm.BlockBridge.VIndex
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) :
    NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U σ φ ψ
        (Sum.inr (Sum.inl (Sum.inl vRaw))) =
      Sum.inr (Sum.inl ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
        (Sum.inl vRaw))) := by
  rfl

/-- The mixed-left `p` raw position maps to the V-block mixed-left slot (in
`vBlockBasisIndexEquiv` form). -/
theorem Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedLeft
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (σ : NormalForm.BlockBridge.SigmaPartition (Module.Basis.ofVectorSpaceIndex F2 U))
    (φ : NormalForm.BlockBridge.PhiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A))
    (ψ : NormalForm.BlockBridge.PsiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (mlRaw : NormalForm.BlockBridge.MixedLeftIndex
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) :
    NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U σ φ ψ
        (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inl mlRaw))))) =
      Sum.inr (Sum.inl ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
        (Sum.inr (Sum.inl (Sum.inl mlRaw))))) := by
  rfl

/-- The pure-left `u` raw position maps to the V-block pure-left slot (in
`vBlockBasisIndexEquiv` form). -/
theorem Eq29.AmbientRenaming.namedBlockEquiv_apply_pureLeft
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (σ : NormalForm.BlockBridge.SigmaPartition (Module.Basis.ofVectorSpaceIndex F2 U))
    (φ : NormalForm.BlockBridge.PhiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A))
    (ψ : NormalForm.BlockBridge.PsiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (plRaw : NormalForm.BlockBridge.PureLeftIndex
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) :
    NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U σ φ ψ
        (Sum.inr (Sum.inl (Sum.inr (Sum.inl (Sum.inr plRaw))))) =
      Sum.inr (Sum.inl ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
        (Sum.inr (Sum.inl (Sum.inr plRaw))))) := by
  rfl

/-- The `y`-tail raw position maps to the Φ (Y) block via `φ.equiv`. -/
theorem Eq29.AmbientRenaming.namedBlockEquiv_apply_yblock
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (σ : NormalForm.BlockBridge.SigmaPartition (Module.Basis.ofVectorSpaceIndex F2 U))
    (φ : NormalForm.BlockBridge.PhiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A))
    (ψ : NormalForm.BlockBridge.PsiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (yRaw : NormalForm.BlockBridge.YIndex
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) :
    NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U σ φ ψ
        (Sum.inr (Sum.inr (Sum.inl yRaw))) =
      Sum.inr (Sum.inr (Sum.inl (φ.equiv yRaw))) := by
  rfl

/-- The mixed-right `q` raw position maps to the V-block mixed-right slot (in
`vBlockBasisIndexEquiv` form). -/
theorem Eq29.AmbientRenaming.namedBlockEquiv_apply_mixedRight
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (σ : NormalForm.BlockBridge.SigmaPartition (Module.Basis.ofVectorSpaceIndex F2 U))
    (φ : NormalForm.BlockBridge.PhiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A))
    (ψ : NormalForm.BlockBridge.PsiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (mrRaw : NormalForm.BlockBridge.MixedRightIndex
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) :
    NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U σ φ ψ
        (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl mrRaw))))) =
      Sum.inr (Sum.inl ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
        (Sum.inr (Sum.inr (Sum.inl mrRaw))))) := by
  rfl

/-- The pure-right `w` raw position maps to the V-block pure-right slot (in
`vBlockBasisIndexEquiv` form). -/
theorem Eq29.AmbientRenaming.namedBlockEquiv_apply_pureRight
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (σ : NormalForm.BlockBridge.SigmaPartition (Module.Basis.ofVectorSpaceIndex F2 U))
    (φ : NormalForm.BlockBridge.PhiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A))
    (ψ : NormalForm.BlockBridge.PsiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (prRaw : NormalForm.BlockBridge.PureRightIndex
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) :
    NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U σ φ ψ
        (Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr prRaw))))) =
      Sum.inr (Sum.inl ((Eq29.AmbientRenaming.vBlockBasisIndexEquiv A).symm
        (Sum.inr (Sum.inr (Sum.inr prRaw))))) := by
  rfl

/-- The `z`-tail raw position maps to the Ψ (Z) block via `ψ.equiv`. -/
theorem Eq29.AmbientRenaming.namedBlockEquiv_apply_zblock
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    (U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A))
    (σ : NormalForm.BlockBridge.SigmaPartition (Module.Basis.ofVectorSpaceIndex F2 U))
    (φ : NormalForm.BlockBridge.PhiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A))
    (ψ : NormalForm.BlockBridge.PsiPartition
      (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (zRaw : NormalForm.BlockBridge.ZIndex
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) :
    NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U σ φ ψ
        (Sum.inr (Sum.inr (Sum.inr zRaw))) =
      Sum.inr (Sum.inr (Sum.inr (ψ.equiv zRaw))) := by
  rfl


end

end Grassmann.Pseudorandom
