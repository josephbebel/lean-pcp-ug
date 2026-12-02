import UniqueGames.ConstantRegime.MixedGrassmann.Auxiliary.AtlasF2
import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.ComponentGamesF2
import UniqueGames.ConstantRegime.CompressedQary.FullAtlas.Robust

/-!
# Auxiliary full-atlas native component games

This file defines the auxiliary left and right consistency games and the projection game over
`AuxiliaryNativeMixedGrassmannVertex`. The consistency games use inter-patch and same-dual-fiber
edges in the full auxiliary quotient atlas.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannAuxiliaryFullAtlasNativeGames :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannAuxiliaryFullAtlasNativeGames : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r R : ℕ} {G : AffineProjectionOuter 2 D}

/-- Auxiliary left full-atlas base edge, split into inter and same-dual-fiber cases. -/
inductive AuxiliaryLeftConsistencyBaseEdge (G : AffineProjectionOuter 2 D) (r : ℕ) where
  | inter : G.U × FullAtlasInterPair G.a r →
      AuxiliaryLeftConsistencyBaseEdge G r
  | fiber : G.U × FullAtlasFiberPair G.a r →
      AuxiliaryLeftConsistencyBaseEdge G r

/-- Auxiliary right full-atlas base edge, split into inter and same-dual-fiber cases. -/
inductive AuxiliaryRightConsistencyBaseEdge (G : AffineProjectionOuter 2 D) (r : ℕ) where
  | inter : G.V × FullAtlasInterPair G.b r →
      AuxiliaryRightConsistencyBaseEdge G r
  | fiber : G.V × FullAtlasFiberPair G.b r →
      AuxiliaryRightConsistencyBaseEdge G r

namespace AuxiliaryLeftConsistencyBaseEdge

/-- Product/sum representation of auxiliary left base consistency edges. -/
def equivSum :
    AuxiliaryLeftConsistencyBaseEdge G r ≃
      Sum
        (G.U × FullAtlasInterPair G.a r)
        (G.U × FullAtlasFiberPair G.a r) where
  toFun
    | inter e => Sum.inl e
    | fiber e => Sum.inr e
  invFun
    | Sum.inl e => inter e
    | Sum.inr e => fiber e
  left_inv e := by
    cases e <;> rfl
  right_inv e := by
    cases e <;> rfl

instance instFintype
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    [Fintype (G.U × FullAtlasFiberPair G.a r)] :
    Fintype (AuxiliaryLeftConsistencyBaseEdge G r) := by
  classical
  exact Fintype.ofEquiv _ (equivSum (G := G) (r := r)).symm

/-- Source full-atlas patch of an auxiliary left base edge. -/
def srcPatch (e : AuxiliaryLeftConsistencyBaseEdge G r) :
    Σ u : G.U, LeftAtlasPatch G r u :=
  match e with
  | inter e => ⟨e.1, e.2.leftPatch⟩
  | fiber e => ⟨e.1, e.2.p1.1⟩

/-- Target full-atlas patch of an auxiliary left base edge. -/
def tgtPatch (e : AuxiliaryLeftConsistencyBaseEdge G r) :
    Σ u : G.U, LeftAtlasPatch G r u :=
  match e with
  | inter e => ⟨e.1, e.2.rightPatch⟩
  | fiber e => ⟨e.1, e.2.p2.1⟩

end AuxiliaryLeftConsistencyBaseEdge

namespace AuxiliaryRightConsistencyBaseEdge

/-- Product/sum representation of auxiliary right base consistency edges. -/
def equivSum :
    AuxiliaryRightConsistencyBaseEdge G r ≃
      Sum
        (G.V × FullAtlasInterPair G.b r)
        (G.V × FullAtlasFiberPair G.b r) where
  toFun
    | inter e => Sum.inl e
    | fiber e => Sum.inr e
  invFun
    | Sum.inl e => inter e
    | Sum.inr e => fiber e
  left_inv e := by
    cases e <;> rfl
  right_inv e := by
    cases e <;> rfl

instance instFintype
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    [Fintype (G.V × FullAtlasFiberPair G.b r)] :
    Fintype (AuxiliaryRightConsistencyBaseEdge G r) := by
  classical
  exact Fintype.ofEquiv _ (equivSum (G := G) (r := r)).symm

/-- Source full-atlas patch of an auxiliary right base edge. -/
def srcPatch (e : AuxiliaryRightConsistencyBaseEdge G r) :
    Σ v : G.V, RightAtlasPatch G r v :=
  match e with
  | inter e => ⟨e.1, e.2.leftPatch⟩
  | fiber e => ⟨e.1, e.2.p1.1⟩

/-- Target full-atlas patch of an auxiliary right base edge. -/
def tgtPatch (e : AuxiliaryRightConsistencyBaseEdge G r) :
    Σ v : G.V, RightAtlasPatch G r v :=
  match e with
  | inter e => ⟨e.1, e.2.rightPatch⟩
  | fiber e => ⟨e.1, e.2.p2.1⟩

end AuxiliaryRightConsistencyBaseEdge

/-- Auxiliary left base distribution obtained by mixing full-atlas inter and fiber samplers. -/
def auxiliaryLeftConsistencyBaseWeight
    (αLi αLf : NNReal)
    (interWeight : G.U × FullAtlasInterPair G.a r → NNReal)
    (fiberWeight : G.U × FullAtlasFiberPair G.a r → NNReal) :
    AuxiliaryLeftConsistencyBaseEdge G r → NNReal
  | AuxiliaryLeftConsistencyBaseEdge.inter e => αLi * interWeight e
  | AuxiliaryLeftConsistencyBaseEdge.fiber e => αLf * fiberWeight e

/-- Auxiliary right base distribution obtained by mixing full-atlas inter and fiber samplers. -/
def auxiliaryRightConsistencyBaseWeight
    (αRi αRf : NNReal)
    (interWeight : G.V × FullAtlasInterPair G.b r → NNReal)
    (fiberWeight : G.V × FullAtlasFiberPair G.b r → NNReal) :
    AuxiliaryRightConsistencyBaseEdge G r → NNReal
  | AuxiliaryRightConsistencyBaseEdge.inter e => αRi * interWeight e
  | AuxiliaryRightConsistencyBaseEdge.fiber e => αRf * fiberWeight e

theorem auxiliaryLeftConsistencyBaseWeight_sum_eq_inter_fiber_mix
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    [Fintype (G.U × FullAtlasFiberPair G.a r)]
    (αLi αLf : NNReal)
    (interWeight : G.U × FullAtlasInterPair G.a r → NNReal)
    (fiberWeight : G.U × FullAtlasFiberPair G.a r → NNReal) :
    (∑ e : AuxiliaryLeftConsistencyBaseEdge G r,
        (auxiliaryLeftConsistencyBaseWeight (G := G) (r := r)
          αLi αLf interWeight fiberWeight e : ℝ)) =
      (αLi : ℝ) * ∑ e : G.U × FullAtlasInterPair G.a r,
          (interWeight e : ℝ) +
        (αLf : ℝ) * ∑ e : G.U × FullAtlasFiberPair G.a r,
          (fiberWeight e : ℝ) := by
  classical
  have hsum_equiv :
      (∑ e : AuxiliaryLeftConsistencyBaseEdge G r,
          (auxiliaryLeftConsistencyBaseWeight (G := G) (r := r)
            αLi αLf interWeight fiberWeight e : ℝ)) =
        ∑ e :
            Sum
              (G.U × FullAtlasInterPair G.a r)
              (G.U × FullAtlasFiberPair G.a r),
          match e with
          | Sum.inl e => (αLi : ℝ) * (interWeight e : ℝ)
          | Sum.inr e => (αLf : ℝ) * (fiberWeight e : ℝ) := by
    exact Fintype.sum_equiv
      (AuxiliaryLeftConsistencyBaseEdge.equivSum (G := G) (r := r))
      (fun e : AuxiliaryLeftConsistencyBaseEdge G r =>
        (auxiliaryLeftConsistencyBaseWeight (G := G) (r := r)
          αLi αLf interWeight fiberWeight e : ℝ))
      (fun e :
          Sum
            (G.U × FullAtlasInterPair G.a r)
            (G.U × FullAtlasFiberPair G.a r) =>
        match e with
        | Sum.inl e => (αLi : ℝ) * (interWeight e : ℝ)
        | Sum.inr e => (αLf : ℝ) * (fiberWeight e : ℝ))
      (by intro e; cases e <;> rfl)
  rw [hsum_equiv]
  simp [Finset.mul_sum]

theorem auxiliaryRightConsistencyBaseWeight_sum_eq_inter_fiber_mix
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    [Fintype (G.V × FullAtlasFiberPair G.b r)]
    (αRi αRf : NNReal)
    (interWeight : G.V × FullAtlasInterPair G.b r → NNReal)
    (fiberWeight : G.V × FullAtlasFiberPair G.b r → NNReal) :
    (∑ e : AuxiliaryRightConsistencyBaseEdge G r,
        (auxiliaryRightConsistencyBaseWeight (G := G) (r := r)
          αRi αRf interWeight fiberWeight e : ℝ)) =
      (αRi : ℝ) * ∑ e : G.V × FullAtlasInterPair G.b r,
          (interWeight e : ℝ) +
        (αRf : ℝ) * ∑ e : G.V × FullAtlasFiberPair G.b r,
          (fiberWeight e : ℝ) := by
  classical
  have hsum_equiv :
      (∑ e : AuxiliaryRightConsistencyBaseEdge G r,
          (auxiliaryRightConsistencyBaseWeight (G := G) (r := r)
            αRi αRf interWeight fiberWeight e : ℝ)) =
        ∑ e :
            Sum
              (G.V × FullAtlasInterPair G.b r)
              (G.V × FullAtlasFiberPair G.b r),
          match e with
          | Sum.inl e => (αRi : ℝ) * (interWeight e : ℝ)
          | Sum.inr e => (αRf : ℝ) * (fiberWeight e : ℝ) := by
    exact Fintype.sum_equiv
      (AuxiliaryRightConsistencyBaseEdge.equivSum (G := G) (r := r))
      (fun e : AuxiliaryRightConsistencyBaseEdge G r =>
        (auxiliaryRightConsistencyBaseWeight (G := G) (r := r)
          αRi αRf interWeight fiberWeight e : ℝ))
      (fun e :
          Sum
            (G.V × FullAtlasInterPair G.b r)
            (G.V × FullAtlasFiberPair G.b r) =>
        match e with
        | Sum.inl e => (αRi : ℝ) * (interWeight e : ℝ)
        | Sum.inr e => (αRf : ℝ) * (fiberWeight e : ℝ))
      (by intro e; cases e <;> rfl)
  rw [hsum_equiv]
  simp [Finset.mul_sum]

/-- Source vertex of a sampled auxiliary left consistency edge. -/
def auxiliaryLeftConsistencySrc
    (e : ConsistencySubsampledEdge (AuxiliaryLeftConsistencyBaseEdge G r) r) :
    AuxiliaryNativeMixedGrassmannVertex G r :=
  let p := AuxiliaryLeftConsistencyBaseEdge.srcPatch (G := G) (r := r) e.base
  (auxiliaryLeftPatchVertex (G := G) (r := r) (u := p.1) p.2, e.srcQuery)

/-- Target vertex of a sampled auxiliary left consistency edge. -/
def auxiliaryLeftConsistencyTgt
    (e : ConsistencySubsampledEdge (AuxiliaryLeftConsistencyBaseEdge G r) r) :
    AuxiliaryNativeMixedGrassmannVertex G r :=
  let p := AuxiliaryLeftConsistencyBaseEdge.tgtPatch (G := G) (r := r) e.base
  (auxiliaryLeftPatchVertex (G := G) (r := r) (u := p.1) p.2, e.tgtQuery)

/-- Source vertex of a sampled auxiliary right consistency edge. -/
def auxiliaryRightConsistencySrc
    (e : ConsistencySubsampledEdge (AuxiliaryRightConsistencyBaseEdge G r) r) :
    AuxiliaryNativeMixedGrassmannVertex G r :=
  let p := AuxiliaryRightConsistencyBaseEdge.srcPatch (G := G) (r := r) e.base
  (auxiliaryRightPatchVertex (G := G) (r := r) (v := p.1) p.2, e.srcQuery)

/-- Target vertex of a sampled auxiliary right consistency edge. -/
def auxiliaryRightConsistencyTgt
    (e : ConsistencySubsampledEdge (AuxiliaryRightConsistencyBaseEdge G r) r) :
    AuxiliaryNativeMixedGrassmannVertex G r :=
  let p := AuxiliaryRightConsistencyBaseEdge.tgtPatch (G := G) (r := r) e.base
  (auxiliaryRightPatchVertex (G := G) (r := r) (v := p.1) p.2, e.tgtQuery)

/-- Source vertex of a sampled auxiliary projection edge. -/
def auxiliaryProjectionSrc (e : ProjectionSampledEdge G r) :
    AuxiliaryNativeMixedGrassmannVertex G r :=
  (auxiliaryLeftPatchVertex (G := G) (r := r) (u := e.base.u)
    (projectionLeftPatch (G := G) (r := r) e.base), e.srcQuery)

/-- Target vertex of a sampled auxiliary projection edge. -/
def auxiliaryProjectionTgt (e : ProjectionSampledEdge G r) :
    AuxiliaryNativeMixedGrassmannVertex G r :=
  (auxiliaryRightPatchVertex (G := G) (r := r) (v := G.edgeVertex e.base.u e.base.k)
    (projectionRightPatch (G := G) (r := r) e.base), e.tgtQuery)

/-- Auxiliary left consistency component game from a normalized full-atlas base distribution. -/
def auxiliaryLeftConsistencyGame
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal) :
    Games.Unique.UG
      (AuxiliaryNativeMixedGrassmannVertex G r)
      AuxiliaryNativeMixedGrassmannLabel
      (LeftConsistencyEdge
        (ConsistencySubsampledEdge (AuxiliaryLeftConsistencyBaseEdge G r) r)) where
  src e := auxiliaryLeftConsistencySrc (G := G) (r := r) e.edge
  tgt e := auxiliaryLeftConsistencyTgt (G := G) (r := r) e.edge
  π e := nativeAddValueEquiv e.edge.outputShift
  w e := consistencySubsampledWeight (r := r) ιA hρ baseWeight e.edge

/-- Auxiliary right consistency component game from a normalized full-atlas base distribution. -/
def auxiliaryRightConsistencyGame
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal) :
    Games.Unique.UG
      (AuxiliaryNativeMixedGrassmannVertex G r)
      AuxiliaryNativeMixedGrassmannLabel
      (RightConsistencyEdge
        (ConsistencySubsampledEdge (AuxiliaryRightConsistencyBaseEdge G r) r)) where
  src e := auxiliaryRightConsistencySrc (G := G) (r := r) e.edge
  tgt e := auxiliaryRightConsistencyTgt (G := G) (r := r) e.edge
  π e := nativeAddValueEquiv e.edge.outputShift
  w e := consistencySubsampledWeight (r := r) ιA hρ baseWeight e.edge

/-- Auxiliary projection component game over the actual quotient projection edges. -/
def auxiliaryProjectionGame
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    Games.Unique.UG
      (AuxiliaryNativeMixedGrassmannVertex G r)
      AuxiliaryNativeMixedGrassmannLabel
      (ProjectionEdge (ProjectionSampledEdge G r)) where
  src e := auxiliaryProjectionSrc (G := G) (r := r) e.edge
  tgt e := auxiliaryProjectionTgt (G := G) (r := r) e.edge
  π e := nativeAddValueEquiv e.edge.outputShift
  w e := projectionSampledWeight (G := G) (r := r) ιA hρ e.edge

theorem auxiliaryLeftConsistencyGame_tot_eq_one
    [Fintype (AuxiliaryLeftConsistencyBaseEdge G r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal)
    (hbase : (∑ e : AuxiliaryLeftConsistencyBaseEdge G r, (baseWeight e : ℝ)) = 1) :
    ((auxiliaryLeftConsistencyGame (G := G) (r := r) ιA hρ baseWeight).tot : ℝ) = 1 := by
  classical
  dsimp [auxiliaryLeftConsistencyGame, Games.Unique.UG.tot]
  rw [NNReal.coe_sum]
  have hwrap :
      (∑ e : LeftConsistencyEdge
          (ConsistencySubsampledEdge (AuxiliaryLeftConsistencyBaseEdge G r) r),
          (consistencySubsampledWeight (r := r) ιA hρ baseWeight e.edge : ℝ)) =
        ∑ e : ConsistencySubsampledEdge (AuxiliaryLeftConsistencyBaseEdge G r) r,
          (consistencySubsampledWeight (r := r) ιA hρ baseWeight e : ℝ) := by
    exact Fintype.sum_equiv
      (LeftConsistencyEdge.equiv
        (ConsistencySubsampledEdge (AuxiliaryLeftConsistencyBaseEdge G r) r))
      (fun e : LeftConsistencyEdge
          (ConsistencySubsampledEdge (AuxiliaryLeftConsistencyBaseEdge G r) r) =>
        (consistencySubsampledWeight (r := r) ιA hρ baseWeight e.edge : ℝ))
      (fun e : ConsistencySubsampledEdge (AuxiliaryLeftConsistencyBaseEdge G r) r =>
        (consistencySubsampledWeight (r := r) ιA hρ baseWeight e : ℝ))
      (by intro e; rfl)
  rw [hwrap, consistencySubsampledWeight_sum_eq_baseWeight_sum, hbase]

theorem auxiliaryRightConsistencyGame_tot_eq_one
    [Fintype (AuxiliaryRightConsistencyBaseEdge G r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal)
    (hbase : (∑ e : AuxiliaryRightConsistencyBaseEdge G r, (baseWeight e : ℝ)) = 1) :
    ((auxiliaryRightConsistencyGame (G := G) (r := r) ιA hρ baseWeight).tot : ℝ) = 1 := by
  classical
  dsimp [auxiliaryRightConsistencyGame, Games.Unique.UG.tot]
  rw [NNReal.coe_sum]
  have hwrap :
      (∑ e : RightConsistencyEdge
          (ConsistencySubsampledEdge (AuxiliaryRightConsistencyBaseEdge G r) r),
          (consistencySubsampledWeight (r := r) ιA hρ baseWeight e.edge : ℝ)) =
        ∑ e : ConsistencySubsampledEdge (AuxiliaryRightConsistencyBaseEdge G r) r,
          (consistencySubsampledWeight (r := r) ιA hρ baseWeight e : ℝ) := by
    exact Fintype.sum_equiv
      (RightConsistencyEdge.equiv
        (ConsistencySubsampledEdge (AuxiliaryRightConsistencyBaseEdge G r) r))
      (fun e : RightConsistencyEdge
          (ConsistencySubsampledEdge (AuxiliaryRightConsistencyBaseEdge G r) r) =>
        (consistencySubsampledWeight (r := r) ιA hρ baseWeight e.edge : ℝ))
      (fun e : ConsistencySubsampledEdge (AuxiliaryRightConsistencyBaseEdge G r) r =>
        (consistencySubsampledWeight (r := r) ιA hρ baseWeight e : ℝ))
      (by intro e; rfl)
  rw [hwrap, consistencySubsampledWeight_sum_eq_baseWeight_sum, hbase]

theorem auxiliaryProjectionGame_tot_eq_one
    [Nonempty (AffineProjectionQuotientEdge G r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    ((auxiliaryProjectionGame (G := G) (r := r) ιA hρ).tot : ℝ) = 1 := by
  classical
  dsimp [auxiliaryProjectionGame, Games.Unique.UG.tot]
  rw [NNReal.coe_sum]
  have hwrap :
      (∑ e : ProjectionEdge (ProjectionSampledEdge G r),
          (projectionSampledWeight (G := G) (r := r) ιA hρ e.edge : ℝ)) =
        ∑ e : ProjectionSampledEdge G r,
          (projectionSampledWeight (G := G) (r := r) ιA hρ e : ℝ) := by
    exact Fintype.sum_equiv
      (ProjectionEdge.equiv (ProjectionSampledEdge G r))
      (fun e : ProjectionEdge (ProjectionSampledEdge G r) =>
        (projectionSampledWeight (G := G) (r := r) ιA hρ e.edge : ℝ))
      (fun e : ProjectionSampledEdge G r =>
        (projectionSampledWeight (G := G) (r := r) ιA hρ e : ℝ))
      (by intro e; rfl)
  rw [hwrap, projectionSampledWeight_sum_eq_one]

/-- Auxiliary native mixed-Grassmann game with chosen component weights. -/
def auxiliaryNativeMixedGrassmannChosenUG
    [Nonempty (AffineProjectionQuotientEdge G r)]
    {K ρ : ℝ} (hK0 : 0 ≤ K)
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (leftBaseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal)
    (rightBaseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal) :
    Games.Unique.UG
      (AuxiliaryNativeMixedGrassmannVertex G r)
      AuxiliaryNativeMixedGrassmannLabel
      (MixedGrassmannEdge
        (ConsistencySubsampledEdge (AuxiliaryLeftConsistencyBaseEdge G r) r)
        (ConsistencySubsampledEdge (AuxiliaryRightConsistencyBaseEdge G r) r)
        (ProjectionSampledEdge G r)) :=
  nativeMixedGrassmannChosenUG K hK0
    (auxiliaryLeftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight)
    (auxiliaryRightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight)
    (auxiliaryProjectionGame (G := G) (r := r) ιA hρ)

theorem auxiliaryNativeMixedGrassmannChosenUG_value_eq_chosenWeights
    [Nonempty (AffineProjectionQuotientEdge G r)]
    [Fintype (AuxiliaryLeftConsistencyBaseEdge G r)]
    [Fintype (AuxiliaryRightConsistencyBaseEdge G r)]
    {K ρ : ℝ} (hK0 : 0 ≤ K)
    (ιA : SmallLabelSpace 2 r ≃ Fin R)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (leftBaseWeight : AuxiliaryLeftConsistencyBaseEdge G r → NNReal)
    (rightBaseWeight : AuxiliaryRightConsistencyBaseEdge G r → NNReal)
    (hleftBase :
      (∑ e : AuxiliaryLeftConsistencyBaseEdge G r, (leftBaseWeight e : ℝ)) = 1)
    (hrightBase :
      (∑ e : AuxiliaryRightConsistencyBaseEdge G r, (rightBaseWeight e : ℝ)) = 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    (auxiliaryNativeMixedGrassmannChosenUG
      (G := G) (r := r) hK0 ιA hρ leftBaseWeight rightBaseWeight).val ℓ =
      (mixedGrassmannUGChosenWeights K
        (auxiliaryLeftConsistencyGame (G := G) (r := r) ιA hρ leftBaseWeight).val
        (auxiliaryRightConsistencyGame (G := G) (r := r) ιA hρ rightBaseWeight).val
        (auxiliaryProjectionGame (G := G) (r := r) ιA hρ).val).value ℓ := by
  exact nativeMixedGrassmannChosenUG_value_eq_chosenWeights
    (hK0 := hK0)
    (hleftTot := auxiliaryLeftConsistencyGame_tot_eq_one
      (G := G) (r := r) ιA hρ leftBaseWeight hleftBase)
    (hrightTot := auxiliaryRightConsistencyGame_tot_eq_one
      (G := G) (r := r) ιA hρ rightBaseWeight hrightBase)
    (hprojectionTot := auxiliaryProjectionGame_tot_eq_one
      (G := G) (r := r) ιA hρ)
    ℓ

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
