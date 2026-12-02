import Grassmann.Pseudorandom.Eq29.SourceCases.M1MixedLeftCases

namespace Grassmann.Pseudorandom

open scoped BigOperators

open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe u

/-!
# `M₁` sources: the `Y`-tail case and the full case analysis

The `Y`-tail case of the `M₁` source-case theorem (the `Y₁, Y₂, Y₅, Y₆` sources go to the
corresponding `K₁` coordinates), and the theorem itself,
`Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_source_cases`: the eq. (29) ambient
renaming of Khot–Minzer–Safra (§5.5) sends every source of the first row `M₁` to a static
coordinate or to a `K₁` coordinate.
-/

/-- `namedBlockEquiv` sends the `Y`-tail variable `φ.equiv.symm y` to the `Y`-block entry
`Sum.inr (Sum.inr (Sum.inl y))`. -/
theorem Eq29.AmbientRenaming.namedBlockEquiv_apply_yblock_slot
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
    (y : ((Fin φ.phi1 ⊕ Fin φ.phi2) ⊕ Fin φ.phi5) ⊕ Fin φ.phi6) :
    NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U σ φ ψ
        (Sum.inr (Sum.inr (Sum.inl (φ.equiv.symm y)))) =
      Sum.inr (Sum.inr (Sum.inl y)) := by
  exact
    (Eq29.AmbientRenaming.namedBlockEquiv_apply_yblock A U σ φ ψ (φ.equiv.symm y)).trans
      (congrArg (fun t => Sum.inr (Sum.inr (Sum.inl t)))
        (φ.equiv.apply_symm_apply y))

/-- The `Y₁` source at `y` satisfies `ambientRenamingM1SourceCase`: it is sent to
the `K₁` coordinate `Y1`. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_y1_source_case
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (m :
      NormalForm.BlockBridge.MatchedPartition
        (Module.Basis.ofVectorSpaceIndex F2 U)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (delta1 deltaTail omega1 omega2 : ℕ)
    (gamma gammaBar : ℕ)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin m.n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (y : Fin m.n1) :
    Eq29.AmbientRenaming.ambientRenamingM1SourceCase A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw
      (Eq29.AmbientRenaming.ySource A m (Sum.inl (Sum.inl (Sum.inl y)))) := by
  have himg := Eq29.AmbientRenaming.namedBlockEquiv_apply_yblock_slot A U m.toSigma m.toPhi
    m.toPsi (Sum.inl (Sum.inl (Sum.inl y)))
  exact Or.inr ⟨eq29ClearedK1_Y1 y,
    Eq29.AmbientRenaming.blockRenaming_apply_Y1 A hPairDis m D delta1 deltaTail omega1
      omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
      eDelta0 hv hw _ y himg⟩

/-- The `Y₂` source at `y` satisfies `ambientRenamingM1SourceCase`: it is sent to
the `K₁` coordinate `Y2`. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_y2_source_case
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (m :
      NormalForm.BlockBridge.MatchedPartition
        (Module.Basis.ofVectorSpaceIndex F2 U)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (delta1 deltaTail omega1 omega2 : ℕ)
    (gamma gammaBar : ℕ)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin m.n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (y : Fin m.n2) :
    Eq29.AmbientRenaming.ambientRenamingM1SourceCase A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw
      (Eq29.AmbientRenaming.ySource A m (Sum.inl (Sum.inl (Sum.inr y)))) := by
  have himg := Eq29.AmbientRenaming.namedBlockEquiv_apply_yblock_slot A U m.toSigma m.toPhi
    m.toPsi (Sum.inl (Sum.inl (Sum.inr y)))
  exact Or.inr ⟨eq29ClearedK1_Y2 y,
    Eq29.AmbientRenaming.blockRenaming_apply_Y2 A hPairDis m D delta1 deltaTail omega1
      omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
      eDelta0 hv hw _ y himg⟩

/-- The `Y₅` source at `y` satisfies `ambientRenamingM1SourceCase`: it is sent to
the `K₁` coordinate `Y5`. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_y5_source_case
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (m :
      NormalForm.BlockBridge.MatchedPartition
        (Module.Basis.ofVectorSpaceIndex F2 U)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (delta1 deltaTail omega1 omega2 : ℕ)
    (gamma gammaBar : ℕ)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin m.n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (y : Fin m.n5) :
    Eq29.AmbientRenaming.ambientRenamingM1SourceCase A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw
      (Eq29.AmbientRenaming.ySource A m (Sum.inl (Sum.inr y))) := by
  have himg := Eq29.AmbientRenaming.namedBlockEquiv_apply_yblock_slot A U m.toSigma m.toPhi
    m.toPsi (Sum.inl (Sum.inr y))
  exact Or.inr ⟨eq29ClearedK1_Y5 y,
    Eq29.AmbientRenaming.blockRenaming_apply_Y5 A hPairDis m D delta1 deltaTail omega1
      omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
      eDelta0 hv hw _ y himg⟩

/-- The `Y₆` source at `y` satisfies `ambientRenamingM1SourceCase`: it is sent to
the `K₁` coordinate `Y6`. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_y6_source_case
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (m :
      NormalForm.BlockBridge.MatchedPartition
        (Module.Basis.ofVectorSpaceIndex F2 U)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (delta1 deltaTail omega1 omega2 : ℕ)
    (gamma gammaBar : ℕ)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin m.n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (y : Fin m.n6) :
    Eq29.AmbientRenaming.ambientRenamingM1SourceCase A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw
      (Eq29.AmbientRenaming.ySource A m (Sum.inr y)) := by
  have himg := Eq29.AmbientRenaming.namedBlockEquiv_apply_yblock_slot A U m.toSigma m.toPhi
    m.toPsi (Sum.inr y)
  exact Or.inr ⟨eq29ClearedK1_Y6 y,
    Eq29.AmbientRenaming.blockRenaming_apply_Y6 A hPairDis m D delta1 deltaTail omega1
      omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b d0Right hZ7Domain
      eDelta0 hv hw _ y himg⟩

set_option maxHeartbeats 1000000 in
/--
The `Y`-tail case of the `M₁` source-case theorem: every `Y`-tail source satisfies
`ambientRenamingM1SourceCase`, by the four cases `Y₁, Y₂, Y₅, Y₆` above.

`maxHeartbeats` is raised because at the default the four-way case split times out at `whnf`. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_y_source_cases
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (m :
      NormalForm.BlockBridge.MatchedPartition
        (Module.Basis.ofVectorSpaceIndex F2 U)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (delta1 deltaTail omega1 omega2 : ℕ)
    (gamma gammaBar : ℕ)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin m.n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (yRaw : NormalForm.BlockBridge.YIndex
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0)
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1)
        (NormalForm.Assembly.generatedFactorFirstThreeForm18Core A)) :
    Eq29.AmbientRenaming.ambientRenamingM1SourceCase A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw
      (Sum.inl (Sum.inl (Sum.inr (Sum.inr (Sum.inl yRaw))))) := by
  obtain ⟨ySlot, rfl⟩ : ∃ y, yRaw = m.toPhi.equiv.symm y :=
    ⟨m.toPhi.equiv yRaw, (m.toPhi.equiv.symm_apply_apply yRaw).symm⟩
  rcases ySlot with ((y | y) | y) | y
  · -- Φ₁ → Y1.
    exact Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_y1_source_case
      A hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma
      v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw y
  · -- Φ₂ → Y2.
    exact Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_y2_source_case
      A hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma
      v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw y
  · -- Φ₅ → Y5.
    exact Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_y5_source_case
      A hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma
      v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw y
  · -- Φ₆ → Y6.
    exact Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_y6_source_case
      A hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma
      v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw y

set_option maxHeartbeats 1000000 in
/--
**`M₁` sources go to static or `K₁` coordinates.**

The eq. (29) ambient renaming sends every source `src` with `Eq29.sourceIsM1 A U src` either to
a static coordinate (`Sum.inl …`) or to one of the seven `K₁` blocks
`Sum.inr (eq29ClearedK1Target k)`. The proof is by cases on `src`: the two intersection blocks
go to static coordinates; a form-(18) variable is classified by its position (the `v`-core,
pure-left and mixed-left `Δtail/Ω` parts go to static coordinates, the mixed-left `P0/P0''/P1`
and `Y`-tail `Y1/Y2/Y5/Y6` parts to `K₁` coordinates, and `a`/`q`/`w`/`z` are not in `M₁`). This
is the row-side statement used for the `M₁` projection in §5.5.

`maxHeartbeats` is raised because at the default the full case split times out. -/
theorem Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_source_cases
    {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
    {U : Submodule F2
      (((Fin (FullRowRankMap.fourRowSpaceDim A) → F2) ⧸
          NormalForm.Assembly.generatedFactorFourwiseIntersection A) ⧸
        NormalForm.Assembly.generatedFactorFirstThreeIntersection A)}
    (hPairDis :
      Disjoint
        (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
          NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U)
    (m :
      NormalForm.BlockBridge.MatchedPartition
        (Module.Basis.ofVectorSpaceIndex F2 U)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18YTailIndex A)
        (NormalForm.Assembly.GeneratedFactorFirstThreeForm18ZTailIndex A))
    (D : NormalForm.BlockCount.PDelta0BasisChange A hPairDis)
    (delta1 deltaTail omega1 omega2 : ℕ)
    (gamma gammaBar : ℕ)
    (delta1Equiv :
      D.delta1 ≃ (((Fin delta1 ⊕ Fin deltaTail) ⊕ Fin omega1) ⊕ Fin omega2))
    (hgamma : gamma + gammaBar = NormalForm.BlockCounts.pureLeftCount A)
    (v w psi7a psi7b d0Right : ℕ)
    (hZ7Domain : Fin m.n7 ≃ Fin psi7a ⊕ Fin psi7b)
    (eDelta0 : D.delta0 ≃ Fin psi7a ⊕ Fin d0Right)
    (hv : v = NormalForm.BlockCounts.coreIntersectionCount A)
    (hw : w = NormalForm.BlockCounts.pureRightCount A)
    (src : Eq29.AmbientSourceIndex A U)
    (hM1 : Eq29.sourceIsM1 A U src) :
    Eq29.AmbientRenaming.ambientRenamingM1SourceCase A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw src := by
  rcases src with (x | r) | g
  · -- a form-(18) variable: split by its block.
    rcases x with a | ((vRaw | ((mlRaw | plRaw) | (mrRaw | prRaw))) | (yRaw | zRaw))
    · exact absurd hM1 not_false
    · -- `v`-core → static.
      refine Or.inl ?_
      obtain ⟨stat, hs⟩ :=
        Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_static_vcore
          A D m.n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
          hZ7Domain eDelta0 delta1Equiv hgamma hv hw vRaw
      exact ⟨stat, Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
        delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
        d0Right hZ7Domain eDelta0 hv hw _ _ stat
        (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_Vblock
          (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi
            m.toPsi) _ _ _
          (Eq29.AmbientRenaming.namedBlockEquiv_apply_vcore A U m.toSigma m.toPhi m.toPsi vRaw))
        hs⟩
    · -- mixed-left `p`.
      exact Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_mixedLeft_source_cases
        A hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma
        v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw mlRaw
    · -- pure-left `u` → static.
      refine Or.inl ?_
      obtain ⟨stat, hs⟩ :=
        Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_static_pureLeft
          A D m.n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
          hZ7Domain eDelta0 delta1Equiv hgamma hv hw plRaw
      exact ⟨stat, Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
        delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
        d0Right hZ7Domain eDelta0 hv hw _ _ stat
        (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_Vblock
          (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi
            m.toPsi) _ _ _
          (Eq29.AmbientRenaming.namedBlockEquiv_apply_pureLeft A U m.toSigma m.toPhi m.toPsi
            plRaw))
        hs⟩
    · -- mixed-right `q`: not in `M₁`.
      exact absurd hM1 not_false
    · -- pure-right `w`: not in `M₁`.
      exact absurd hM1 not_false
    · -- `y`-tail.
      exact Eq29.AmbientRenaming.eq29AmbientRenaming_apply_m1_y_source_cases
        A hPairDis m D delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma
        v w psi7a psi7b d0Right hZ7Domain eDelta0 hv hw yRaw
    · -- `z`-tail: not in `M₁`.
      exact absurd hM1 not_false
  · -- first-three intersection `r` → static.
    refine Or.inl ?_
    obtain ⟨stat, hs⟩ :=
      Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_static_rRows
        A D m.n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
        hZ7Domain eDelta0 delta1Equiv hgamma hv hw r
    exact ⟨stat, Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw _ _ stat
      (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_F3
        (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi
          m.toPsi) _ r) hs⟩
  · -- fourwise intersection `g` → static.
    refine Or.inl ?_
    obtain ⟨stat, hs⟩ :=
      Eq29.AmbientRenaming.eq29AmbientResidualEquivOfSplitsWithRouting_apply_static_g
        A D m.n7 delta1 deltaTail omega1 omega2 gamma gammaBar v w psi7a psi7b d0Right
        hZ7Domain eDelta0 delta1Equiv hgamma hv hw g
    exact ⟨stat, Eq29.AmbientRenaming.blockRenaming_apply_static_of_residual A hPairDis m D
      delta1 deltaTail omega1 omega2 gamma gammaBar delta1Equiv hgamma v w psi7a psi7b
      d0Right hZ7Domain eDelta0 hv hw _ _ stat
      (Eq29.AmbientRenaming.matchedAYZCopies_withIntersections_apply_F4
        (NormalForm.BlockCount.form18FullVariableIndex_namedBlockEquiv A U m.toSigma m.toPhi
          m.toPsi) _ g) hs⟩


end

end Grassmann.Pseudorandom
