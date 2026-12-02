import UniqueGames.ConstantRegime.MixedGrassmann.FullAtlas.NativeGamesF2
import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.ComponentSplitF2

/-!
# Auxiliary full-atlas inter/fiber value split

This file exposes the proof-level split of the auxiliary full-atlas left and right consistency
components into inter-dual-image and same-dual-image fiber checks.  The public auxiliary native
game remains three-component; this module supplies the `ConsistencySplit` bookkeeping needed by
the final full-atlas decoded-split route.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannAuxiliaryFullAtlasComponentSplit :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannAuxiliaryFullAtlasComponentSplit : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r R : ℕ} {G : AffineProjectionOuter 2 D}

abbrev AuxiliaryLeftConsistencySampledEdge (G : AffineProjectionOuter 2 D) (r : ℕ) :=
  ConsistencySubsampledEdge (AuxiliaryLeftConsistencyBaseEdge G r) r

abbrev AuxiliaryRightConsistencySampledEdge (G : AffineProjectionOuter 2 D) (r : ℕ) :=
  ConsistencySubsampledEdge (AuxiliaryRightConsistencyBaseEdge G r) r

abbrev AuxiliaryLeftInterConsistencySubedge (G : AffineProjectionOuter 2 D) (r : ℕ) :=
  ConsistencySubsampledEdge (G.U × FullAtlasInterPair G.a r) r

abbrev AuxiliaryLeftFiberConsistencySubedge (G : AffineProjectionOuter 2 D) (r : ℕ) :=
  ConsistencySubsampledEdge (G.U × FullAtlasFiberPair G.a r) r

abbrev AuxiliaryRightInterConsistencySubedge (G : AffineProjectionOuter 2 D) (r : ℕ) :=
  ConsistencySubsampledEdge (G.V × FullAtlasInterPair G.b r) r

abbrev AuxiliaryRightFiberConsistencySubedge (G : AffineProjectionOuter 2 D) (r : ℕ) :=
  ConsistencySubsampledEdge (G.V × FullAtlasFiberPair G.b r) r

/-- Embed an auxiliary left inter subedge into the auxiliary left consistency edge surface. -/
def auxiliaryLeftInterToConsistencySubsampledEdge
    (e : AuxiliaryLeftInterConsistencySubedge G r) :
    AuxiliaryLeftConsistencySampledEdge G r where
  base := AuxiliaryLeftConsistencyBaseEdge.inter e.base
  srcRaw := e.srcRaw
  noise := e.noise

/-- Embed an auxiliary left fiber subedge into the auxiliary left consistency edge surface. -/
def auxiliaryLeftFiberToConsistencySubsampledEdge
    (e : AuxiliaryLeftFiberConsistencySubedge G r) :
    AuxiliaryLeftConsistencySampledEdge G r where
  base := AuxiliaryLeftConsistencyBaseEdge.fiber e.base
  srcRaw := e.srcRaw
  noise := e.noise

/-- Embed an auxiliary right inter subedge into the auxiliary right consistency edge surface. -/
def auxiliaryRightInterToConsistencySubsampledEdge
    (e : AuxiliaryRightInterConsistencySubedge G r) :
    AuxiliaryRightConsistencySampledEdge G r where
  base := AuxiliaryRightConsistencyBaseEdge.inter e.base
  srcRaw := e.srcRaw
  noise := e.noise

/-- Embed an auxiliary right fiber subedge into the auxiliary right consistency edge surface. -/
def auxiliaryRightFiberToConsistencySubsampledEdge
    (e : AuxiliaryRightFiberConsistencySubedge G r) :
    AuxiliaryRightConsistencySampledEdge G r where
  base := AuxiliaryRightConsistencyBaseEdge.fiber e.base
  srcRaw := e.srcRaw
  noise := e.noise

/-- Split a sampled auxiliary left consistency edge into its inter/fiber subedge. -/
def auxiliaryLeftConsistencySubsampledEdgeEquivInterFiber :
    AuxiliaryLeftConsistencySampledEdge G r ≃
      Sum
        (AuxiliaryLeftInterConsistencySubedge G r)
        (AuxiliaryLeftFiberConsistencySubedge G r) where
  toFun e :=
    match e.base with
    | AuxiliaryLeftConsistencyBaseEdge.inter base =>
        Sum.inl ⟨base, e.srcRaw, e.noise⟩
    | AuxiliaryLeftConsistencyBaseEdge.fiber base =>
        Sum.inr ⟨base, e.srcRaw, e.noise⟩
  invFun
    | Sum.inl e => auxiliaryLeftInterToConsistencySubsampledEdge (G := G) (r := r) e
    | Sum.inr e => auxiliaryLeftFiberToConsistencySubsampledEdge (G := G) (r := r) e
  left_inv e := by
    cases e with
    | mk base srcRaw noise =>
      cases base <;> rfl
  right_inv e := by
    cases e with
    | inl e =>
      cases e
      rfl
    | inr e =>
      cases e
      rfl

/-- Split a sampled auxiliary right consistency edge into its inter/fiber subedge. -/
def auxiliaryRightConsistencySubsampledEdgeEquivInterFiber :
    AuxiliaryRightConsistencySampledEdge G r ≃
      Sum
        (AuxiliaryRightInterConsistencySubedge G r)
        (AuxiliaryRightFiberConsistencySubedge G r) where
  toFun e :=
    match e.base with
    | AuxiliaryRightConsistencyBaseEdge.inter base =>
        Sum.inl ⟨base, e.srcRaw, e.noise⟩
    | AuxiliaryRightConsistencyBaseEdge.fiber base =>
        Sum.inr ⟨base, e.srcRaw, e.noise⟩
  invFun
    | Sum.inl e => auxiliaryRightInterToConsistencySubsampledEdge (G := G) (r := r) e
    | Sum.inr e => auxiliaryRightFiberToConsistencySubsampledEdge (G := G) (r := r) e
  left_inv e := by
    cases e with
    | mk base srcRaw noise =>
      cases base <;> rfl
  right_inv e := by
    cases e with
    | inl e =>
      cases e
      rfl
    | inr e =>
      cases e
      rfl

/-- Satisfaction predicate of an auxiliary left inter consistency subedge. -/
def auxiliaryLeftInterConsistencySat
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (e : AuxiliaryLeftInterConsistencySubedge G r) : Prop :=
  let e' := auxiliaryLeftInterToConsistencySubsampledEdge (G := G) (r := r) e
  ℓ (auxiliaryLeftConsistencyTgt (G := G) (r := r) e') =
    nativeAddValueEquiv e'.outputShift
      (ℓ (auxiliaryLeftConsistencySrc (G := G) (r := r) e'))

/-- Satisfaction predicate of an auxiliary left fiber consistency subedge. -/
def auxiliaryLeftFiberConsistencySat
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (e : AuxiliaryLeftFiberConsistencySubedge G r) : Prop :=
  let e' := auxiliaryLeftFiberToConsistencySubsampledEdge (G := G) (r := r) e
  ℓ (auxiliaryLeftConsistencyTgt (G := G) (r := r) e') =
    nativeAddValueEquiv e'.outputShift
      (ℓ (auxiliaryLeftConsistencySrc (G := G) (r := r) e'))

/-- Satisfaction predicate of an auxiliary right inter consistency subedge. -/
def auxiliaryRightInterConsistencySat
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (e : AuxiliaryRightInterConsistencySubedge G r) : Prop :=
  let e' := auxiliaryRightInterToConsistencySubsampledEdge (G := G) (r := r) e
  ℓ (auxiliaryRightConsistencyTgt (G := G) (r := r) e') =
    nativeAddValueEquiv e'.outputShift
      (ℓ (auxiliaryRightConsistencySrc (G := G) (r := r) e'))

/-- Satisfaction predicate of an auxiliary right fiber consistency subedge. -/
def auxiliaryRightFiberConsistencySat
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel)
    (e : AuxiliaryRightFiberConsistencySubedge G r) : Prop :=
  let e' := auxiliaryRightFiberToConsistencySubsampledEdge (G := G) (r := r) e
  ℓ (auxiliaryRightConsistencyTgt (G := G) (r := r) e') =
    nativeAddValueEquiv e'.outputShift
      (ℓ (auxiliaryRightConsistencySrc (G := G) (r := r) e'))

/-- Auxiliary left inter-dual-image consistency value. -/
def auxiliaryLeftInterConsistencyValue
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (interWeight : G.U × FullAtlasInterPair G.a r → NNReal)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) : ℝ :=
  CompatibleEdgeMass.weightedMass
    (consistencySubsampledWeight (r := r) ιA hρ interWeight)
    (auxiliaryLeftInterConsistencySat (G := G) (r := r) ℓ)

/-- Auxiliary left same-dual-fiber consistency value. -/
def auxiliaryLeftFiberConsistencyValue
    [Fintype (G.U × FullAtlasFiberPair G.a r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (fiberWeight : G.U × FullAtlasFiberPair G.a r → NNReal)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) : ℝ :=
  CompatibleEdgeMass.weightedMass
    (consistencySubsampledWeight (r := r) ιA hρ fiberWeight)
    (auxiliaryLeftFiberConsistencySat (G := G) (r := r) ℓ)

/-- Auxiliary right inter-dual-image consistency value. -/
def auxiliaryRightInterConsistencyValue
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (interWeight : G.V × FullAtlasInterPair G.b r → NNReal)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) : ℝ :=
  CompatibleEdgeMass.weightedMass
    (consistencySubsampledWeight (r := r) ιA hρ interWeight)
    (auxiliaryRightInterConsistencySat (G := G) (r := r) ℓ)

/-- Auxiliary right same-dual-fiber consistency value. -/
def auxiliaryRightFiberConsistencyValue
    [Fintype (G.V × FullAtlasFiberPair G.b r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (fiberWeight : G.V × FullAtlasFiberPair G.b r → NNReal)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) : ℝ :=
  CompatibleEdgeMass.weightedMass
    (consistencySubsampledWeight (r := r) ιA hρ fiberWeight)
    (auxiliaryRightFiberConsistencySat (G := G) (r := r) ℓ)

theorem auxiliaryLeftInterConsistencyValue_le_one
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (interWeight : G.U × FullAtlasInterPair G.a r → NNReal)
    (hinter :
      (∑ e : G.U × FullAtlasInterPair G.a r, (interWeight e : ℝ)) = 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    auxiliaryLeftInterConsistencyValue (G := G) (r := r) ιA hρ interWeight ℓ ≤ 1 := by
  classical
  unfold auxiliaryLeftInterConsistencyValue
  exact le_trans
    (CompatibleEdgeMass.weightedMass_le_total
      (consistencySubsampledWeight (r := r) ιA hρ interWeight)
      (auxiliaryLeftInterConsistencySat (G := G) (r := r) ℓ))
    (by
      rw [consistencySubsampledWeight_sum_eq_baseWeight_sum]
      exact le_of_eq hinter)

theorem auxiliaryLeftFiberConsistencyValue_le_one
    [Fintype (G.U × FullAtlasFiberPair G.a r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (fiberWeight : G.U × FullAtlasFiberPair G.a r → NNReal)
    (hfiber :
      (∑ e : G.U × FullAtlasFiberPair G.a r, (fiberWeight e : ℝ)) = 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    auxiliaryLeftFiberConsistencyValue (G := G) (r := r) ιA hρ fiberWeight ℓ ≤ 1 := by
  classical
  unfold auxiliaryLeftFiberConsistencyValue
  exact le_trans
    (CompatibleEdgeMass.weightedMass_le_total
      (consistencySubsampledWeight (r := r) ιA hρ fiberWeight)
      (auxiliaryLeftFiberConsistencySat (G := G) (r := r) ℓ))
    (by
      rw [consistencySubsampledWeight_sum_eq_baseWeight_sum]
      exact le_of_eq hfiber)

theorem auxiliaryRightInterConsistencyValue_le_one
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (interWeight : G.V × FullAtlasInterPair G.b r → NNReal)
    (hinter :
      (∑ e : G.V × FullAtlasInterPair G.b r, (interWeight e : ℝ)) = 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    auxiliaryRightInterConsistencyValue (G := G) (r := r) ιA hρ interWeight ℓ ≤ 1 := by
  classical
  unfold auxiliaryRightInterConsistencyValue
  exact le_trans
    (CompatibleEdgeMass.weightedMass_le_total
      (consistencySubsampledWeight (r := r) ιA hρ interWeight)
      (auxiliaryRightInterConsistencySat (G := G) (r := r) ℓ))
    (by
      rw [consistencySubsampledWeight_sum_eq_baseWeight_sum]
      exact le_of_eq hinter)

theorem auxiliaryRightFiberConsistencyValue_le_one
    [Fintype (G.V × FullAtlasFiberPair G.b r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (fiberWeight : G.V × FullAtlasFiberPair G.b r → NNReal)
    (hfiber :
      (∑ e : G.V × FullAtlasFiberPair G.b r, (fiberWeight e : ℝ)) = 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    auxiliaryRightFiberConsistencyValue (G := G) (r := r) ιA hρ fiberWeight ℓ ≤ 1 := by
  classical
  unfold auxiliaryRightFiberConsistencyValue
  exact le_trans
    (CompatibleEdgeMass.weightedMass_le_total
      (consistencySubsampledWeight (r := r) ιA hρ fiberWeight)
      (auxiliaryRightFiberConsistencySat (G := G) (r := r) ℓ))
    (by
      rw [consistencySubsampledWeight_sum_eq_baseWeight_sum]
      exact le_of_eq hfiber)

theorem auxiliaryLeftConsistencyGame_satWeight_eq_inter_fiber_mix
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    [Fintype (G.U × FullAtlasFiberPair G.a r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (αLi αLf : NNReal)
    (interWeight : G.U × FullAtlasInterPair G.a r → NNReal)
    (fiberWeight : G.U × FullAtlasFiberPair G.a r → NNReal)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    ((auxiliaryLeftConsistencyGame (G := G) (r := r) ιA hρ
        (auxiliaryLeftConsistencyBaseWeight (G := G) (r := r)
          αLi αLf interWeight fiberWeight)).satWeight ℓ : ℝ) =
      (αLi : ℝ) *
          auxiliaryLeftInterConsistencyValue (G := G) (r := r) ιA hρ interWeight ℓ +
        (αLf : ℝ) *
          auxiliaryLeftFiberConsistencyValue (G := G) (r := r) ιA hρ fiberWeight ℓ := by
  classical
  let L : Games.Unique.UG
      (AuxiliaryNativeMixedGrassmannVertex G r)
      AuxiliaryNativeMixedGrassmannLabel
      (LeftConsistencyEdge (AuxiliaryLeftConsistencySampledEdge G r)) :=
    auxiliaryLeftConsistencyGame (G := G) (r := r) ιA hρ
      (auxiliaryLeftConsistencyBaseWeight (G := G) (r := r)
        αLi αLf interWeight fiberWeight)
  change (L.satWeight ℓ : ℝ) =
    (αLi : ℝ) *
        auxiliaryLeftInterConsistencyValue (G := G) (r := r) ιA hρ interWeight ℓ +
      (αLf : ℝ) *
        auxiliaryLeftFiberConsistencyValue (G := G) (r := r) ιA hρ fiberWeight ℓ
  dsimp [Games.Unique.UG.satWeight]
  rw [NNReal.coe_sum]
  have hwrap :
      (∑ e : LeftConsistencyEdge (AuxiliaryLeftConsistencySampledEdge G r),
          ((if L.sat ℓ e then L.w e else 0 : NNReal) : ℝ)) =
        ∑ e : AuxiliaryLeftConsistencySampledEdge G r,
          ((if L.sat ℓ ({ edge := e } :
              LeftConsistencyEdge (AuxiliaryLeftConsistencySampledEdge G r))
            then L.w ({ edge := e } :
              LeftConsistencyEdge (AuxiliaryLeftConsistencySampledEdge G r))
            else 0 : NNReal) : ℝ) := by
    exact Fintype.sum_equiv
      (LeftConsistencyEdge.equiv (AuxiliaryLeftConsistencySampledEdge G r))
      (fun e : LeftConsistencyEdge (AuxiliaryLeftConsistencySampledEdge G r) =>
        ((if L.sat ℓ e then L.w e else 0 : NNReal) : ℝ))
      (fun e : AuxiliaryLeftConsistencySampledEdge G r =>
        ((if L.sat ℓ ({ edge := e } :
            LeftConsistencyEdge (AuxiliaryLeftConsistencySampledEdge G r))
          then L.w ({ edge := e } :
            LeftConsistencyEdge (AuxiliaryLeftConsistencySampledEdge G r))
          else 0 : NNReal) : ℝ))
      (by intro e; rfl)
  -- The goal's `ite` carries the `Classical.propDecidable` instance baked into
  -- `Games.Unique.UG.satWeight`, while `hwrap` is elaborated with the real `Games.Unique.UG.satDecidable`;
  -- `congr!` bridges the (subsingleton) `Decidable` argument.
  refine Eq.trans (by congr!) (hwrap.trans ?_)
  have hsplit :
      (∑ e : AuxiliaryLeftConsistencySampledEdge G r,
          ((if L.sat ℓ ({ edge := e } :
              LeftConsistencyEdge (AuxiliaryLeftConsistencySampledEdge G r))
            then L.w ({ edge := e } :
              LeftConsistencyEdge (AuxiliaryLeftConsistencySampledEdge G r))
            else 0 : NNReal) : ℝ)) =
        ∑ e :
            Sum
              (AuxiliaryLeftInterConsistencySubedge G r)
              (AuxiliaryLeftFiberConsistencySubedge G r),
          match e with
          | Sum.inl e =>
              (αLi : ℝ) *
                ((if auxiliaryLeftInterConsistencySat (G := G) (r := r) ℓ e then
                    consistencySubsampledWeight (r := r) ιA hρ interWeight e
                  else 0 : NNReal) : ℝ)
          | Sum.inr e =>
              (αLf : ℝ) *
                ((if auxiliaryLeftFiberConsistencySat (G := G) (r := r) ℓ e then
                    consistencySubsampledWeight (r := r) ιA hρ fiberWeight e
                  else 0 : NNReal) : ℝ) := by
    exact Fintype.sum_equiv
      (auxiliaryLeftConsistencySubsampledEdgeEquivInterFiber (G := G) (r := r))
      (fun e : AuxiliaryLeftConsistencySampledEdge G r =>
        ((if L.sat ℓ ({ edge := e } :
            LeftConsistencyEdge (AuxiliaryLeftConsistencySampledEdge G r))
          then L.w ({ edge := e } :
            LeftConsistencyEdge (AuxiliaryLeftConsistencySampledEdge G r))
          else 0 : NNReal) : ℝ))
      (fun e :
          Sum
            (AuxiliaryLeftInterConsistencySubedge G r)
            (AuxiliaryLeftFiberConsistencySubedge G r) =>
        match e with
        | Sum.inl e =>
            (αLi : ℝ) *
              ((if auxiliaryLeftInterConsistencySat (G := G) (r := r) ℓ e then
                  consistencySubsampledWeight (r := r) ιA hρ interWeight e
                else 0 : NNReal) : ℝ)
        | Sum.inr e =>
            (αLf : ℝ) *
              ((if auxiliaryLeftFiberConsistencySat (G := G) (r := r) ℓ e then
                  consistencySubsampledWeight (r := r) ιA hρ fiberWeight e
                else 0 : NNReal) : ℝ))
      (by
        intro e
        cases e with
        | mk base srcRaw noise =>
          cases base with
          | inter base =>
            let e' : AuxiliaryLeftConsistencySampledEdge G r :=
              { base := AuxiliaryLeftConsistencyBaseEdge.inter base,
                srcRaw := srcRaw, noise := noise }
            by_cases h :
                ℓ (auxiliaryLeftConsistencyTgt (G := G) (r := r) e') =
                  nativeAddValueEquiv e'.outputShift
                    (ℓ (auxiliaryLeftConsistencySrc (G := G) (r := r) e'))
            · simp [L, Games.Unique.UG.sat, auxiliaryLeftConsistencyGame,
                auxiliaryLeftConsistencySubsampledEdgeEquivInterFiber,
                auxiliaryLeftInterConsistencySat,
                auxiliaryLeftInterToConsistencySubsampledEdge, e', h,
                auxiliaryLeftConsistencyBaseWeight, consistencySubsampledWeight, mul_assoc]
            · simp [L, Games.Unique.UG.sat, auxiliaryLeftConsistencyGame,
                auxiliaryLeftConsistencySubsampledEdgeEquivInterFiber,
                auxiliaryLeftInterConsistencySat,
                auxiliaryLeftInterToConsistencySubsampledEdge, e', h]
          | fiber base =>
            let e' : AuxiliaryLeftConsistencySampledEdge G r :=
              { base := AuxiliaryLeftConsistencyBaseEdge.fiber base,
                srcRaw := srcRaw, noise := noise }
            by_cases h :
                ℓ (auxiliaryLeftConsistencyTgt (G := G) (r := r) e') =
                  nativeAddValueEquiv e'.outputShift
                    (ℓ (auxiliaryLeftConsistencySrc (G := G) (r := r) e'))
            · simp [L, Games.Unique.UG.sat, auxiliaryLeftConsistencyGame,
                auxiliaryLeftConsistencySubsampledEdgeEquivInterFiber,
                auxiliaryLeftFiberConsistencySat,
                auxiliaryLeftFiberToConsistencySubsampledEdge, e', h,
                auxiliaryLeftConsistencyBaseWeight, consistencySubsampledWeight, mul_assoc]
            · simp [L, Games.Unique.UG.sat, auxiliaryLeftConsistencyGame,
                auxiliaryLeftConsistencySubsampledEdgeEquivInterFiber,
                auxiliaryLeftFiberConsistencySat,
                auxiliaryLeftFiberToConsistencySubsampledEdge, e', h])
  refine hsplit.trans ?_
  simp [auxiliaryLeftInterConsistencyValue, auxiliaryLeftFiberConsistencyValue,
    CompatibleEdgeMass.weightedMass_eq_sum_if, Finset.mul_sum]

theorem auxiliaryRightConsistencyGame_satWeight_eq_inter_fiber_mix
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    [Fintype (G.V × FullAtlasFiberPair G.b r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (αRi αRf : NNReal)
    (interWeight : G.V × FullAtlasInterPair G.b r → NNReal)
    (fiberWeight : G.V × FullAtlasFiberPair G.b r → NNReal)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    ((auxiliaryRightConsistencyGame (G := G) (r := r) ιA hρ
        (auxiliaryRightConsistencyBaseWeight (G := G) (r := r)
          αRi αRf interWeight fiberWeight)).satWeight ℓ : ℝ) =
      (αRi : ℝ) *
          auxiliaryRightInterConsistencyValue (G := G) (r := r) ιA hρ interWeight ℓ +
        (αRf : ℝ) *
          auxiliaryRightFiberConsistencyValue (G := G) (r := r) ιA hρ fiberWeight ℓ := by
  classical
  let Rg : Games.Unique.UG
      (AuxiliaryNativeMixedGrassmannVertex G r)
      AuxiliaryNativeMixedGrassmannLabel
      (RightConsistencyEdge (AuxiliaryRightConsistencySampledEdge G r)) :=
    auxiliaryRightConsistencyGame (G := G) (r := r) ιA hρ
      (auxiliaryRightConsistencyBaseWeight (G := G) (r := r)
        αRi αRf interWeight fiberWeight)
  change (Rg.satWeight ℓ : ℝ) =
    (αRi : ℝ) *
        auxiliaryRightInterConsistencyValue (G := G) (r := r) ιA hρ interWeight ℓ +
      (αRf : ℝ) *
        auxiliaryRightFiberConsistencyValue (G := G) (r := r) ιA hρ fiberWeight ℓ
  dsimp [Games.Unique.UG.satWeight]
  rw [NNReal.coe_sum]
  have hwrap :
      (∑ e : RightConsistencyEdge (AuxiliaryRightConsistencySampledEdge G r),
          ((if Rg.sat ℓ e then Rg.w e else 0 : NNReal) : ℝ)) =
        ∑ e : AuxiliaryRightConsistencySampledEdge G r,
          ((if Rg.sat ℓ ({ edge := e } :
              RightConsistencyEdge (AuxiliaryRightConsistencySampledEdge G r))
            then Rg.w ({ edge := e } :
              RightConsistencyEdge (AuxiliaryRightConsistencySampledEdge G r))
            else 0 : NNReal) : ℝ) := by
    exact Fintype.sum_equiv
      (RightConsistencyEdge.equiv (AuxiliaryRightConsistencySampledEdge G r))
      (fun e : RightConsistencyEdge (AuxiliaryRightConsistencySampledEdge G r) =>
        ((if Rg.sat ℓ e then Rg.w e else 0 : NNReal) : ℝ))
      (fun e : AuxiliaryRightConsistencySampledEdge G r =>
        ((if Rg.sat ℓ ({ edge := e } :
            RightConsistencyEdge (AuxiliaryRightConsistencySampledEdge G r))
          then Rg.w ({ edge := e } :
            RightConsistencyEdge (AuxiliaryRightConsistencySampledEdge G r))
          else 0 : NNReal) : ℝ))
      (by intro e; rfl)
  -- The goal's `ite` carries the `Classical.propDecidable` instance baked into
  -- `Games.Unique.UG.satWeight`, while `hwrap` is elaborated with the real `Games.Unique.UG.satDecidable`;
  -- `congr!` bridges the (subsingleton) `Decidable` argument.
  refine Eq.trans (by congr!) (hwrap.trans ?_)
  have hsplit :
      (∑ e : AuxiliaryRightConsistencySampledEdge G r,
          ((if Rg.sat ℓ ({ edge := e } :
              RightConsistencyEdge (AuxiliaryRightConsistencySampledEdge G r))
            then Rg.w ({ edge := e } :
              RightConsistencyEdge (AuxiliaryRightConsistencySampledEdge G r))
            else 0 : NNReal) : ℝ)) =
        ∑ e :
            Sum
              (AuxiliaryRightInterConsistencySubedge G r)
              (AuxiliaryRightFiberConsistencySubedge G r),
          match e with
          | Sum.inl e =>
              (αRi : ℝ) *
                ((if auxiliaryRightInterConsistencySat (G := G) (r := r) ℓ e then
                    consistencySubsampledWeight (r := r) ιA hρ interWeight e
                  else 0 : NNReal) : ℝ)
          | Sum.inr e =>
              (αRf : ℝ) *
                ((if auxiliaryRightFiberConsistencySat (G := G) (r := r) ℓ e then
                    consistencySubsampledWeight (r := r) ιA hρ fiberWeight e
                  else 0 : NNReal) : ℝ) := by
    exact Fintype.sum_equiv
      (auxiliaryRightConsistencySubsampledEdgeEquivInterFiber (G := G) (r := r))
      (fun e : AuxiliaryRightConsistencySampledEdge G r =>
        ((if Rg.sat ℓ ({ edge := e } :
            RightConsistencyEdge (AuxiliaryRightConsistencySampledEdge G r))
          then Rg.w ({ edge := e } :
            RightConsistencyEdge (AuxiliaryRightConsistencySampledEdge G r))
          else 0 : NNReal) : ℝ))
      (fun e :
          Sum
            (AuxiliaryRightInterConsistencySubedge G r)
            (AuxiliaryRightFiberConsistencySubedge G r) =>
        match e with
        | Sum.inl e =>
            (αRi : ℝ) *
              ((if auxiliaryRightInterConsistencySat (G := G) (r := r) ℓ e then
                  consistencySubsampledWeight (r := r) ιA hρ interWeight e
                else 0 : NNReal) : ℝ)
        | Sum.inr e =>
            (αRf : ℝ) *
              ((if auxiliaryRightFiberConsistencySat (G := G) (r := r) ℓ e then
                  consistencySubsampledWeight (r := r) ιA hρ fiberWeight e
                else 0 : NNReal) : ℝ))
      (by
        intro e
        cases e with
        | mk base srcRaw noise =>
          cases base with
          | inter base =>
            let e' : AuxiliaryRightConsistencySampledEdge G r :=
              { base := AuxiliaryRightConsistencyBaseEdge.inter base,
                srcRaw := srcRaw, noise := noise }
            by_cases h :
                ℓ (auxiliaryRightConsistencyTgt (G := G) (r := r) e') =
                  nativeAddValueEquiv e'.outputShift
                    (ℓ (auxiliaryRightConsistencySrc (G := G) (r := r) e'))
            · simp [Rg, Games.Unique.UG.sat, auxiliaryRightConsistencyGame,
                auxiliaryRightConsistencySubsampledEdgeEquivInterFiber,
                auxiliaryRightInterConsistencySat,
                auxiliaryRightInterToConsistencySubsampledEdge, e', h,
                auxiliaryRightConsistencyBaseWeight, consistencySubsampledWeight, mul_assoc]
            · simp [Rg, Games.Unique.UG.sat, auxiliaryRightConsistencyGame,
                auxiliaryRightConsistencySubsampledEdgeEquivInterFiber,
                auxiliaryRightInterConsistencySat,
                auxiliaryRightInterToConsistencySubsampledEdge, e', h]
          | fiber base =>
            let e' : AuxiliaryRightConsistencySampledEdge G r :=
              { base := AuxiliaryRightConsistencyBaseEdge.fiber base,
                srcRaw := srcRaw, noise := noise }
            by_cases h :
                ℓ (auxiliaryRightConsistencyTgt (G := G) (r := r) e') =
                  nativeAddValueEquiv e'.outputShift
                    (ℓ (auxiliaryRightConsistencySrc (G := G) (r := r) e'))
            · simp [Rg, Games.Unique.UG.sat, auxiliaryRightConsistencyGame,
                auxiliaryRightConsistencySubsampledEdgeEquivInterFiber,
                auxiliaryRightFiberConsistencySat,
                auxiliaryRightFiberToConsistencySubsampledEdge, e', h,
                auxiliaryRightConsistencyBaseWeight, consistencySubsampledWeight, mul_assoc]
            · simp [Rg, Games.Unique.UG.sat, auxiliaryRightConsistencyGame,
                auxiliaryRightConsistencySubsampledEdgeEquivInterFiber,
                auxiliaryRightFiberConsistencySat,
                auxiliaryRightFiberToConsistencySubsampledEdge, e', h])
  refine hsplit.trans ?_
  simp [auxiliaryRightInterConsistencyValue, auxiliaryRightFiberConsistencyValue,
    CompatibleEdgeMass.weightedMass_eq_sum_if, Finset.mul_sum]

theorem auxiliaryLeftConsistencyGame_value_eq_inter_fiber_mix
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    [Fintype (G.U × FullAtlasFiberPair G.a r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (αLi αLf : NNReal)
    (interWeight : G.U × FullAtlasInterPair G.a r → NNReal)
    (fiberWeight : G.U × FullAtlasFiberPair G.a r → NNReal)
    (hα : (αLi : ℝ) + (αLf : ℝ) = 1)
    (hinter : (∑ e : G.U × FullAtlasInterPair G.a r, (interWeight e : ℝ)) = 1)
    (hfiber : (∑ e : G.U × FullAtlasFiberPair G.a r, (fiberWeight e : ℝ)) = 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    (auxiliaryLeftConsistencyGame (G := G) (r := r) ιA hρ
        (auxiliaryLeftConsistencyBaseWeight (G := G) (r := r)
          αLi αLf interWeight fiberWeight)).val ℓ =
      (αLi : ℝ) *
          auxiliaryLeftInterConsistencyValue (G := G) (r := r) ιA hρ interWeight ℓ +
        (αLf : ℝ) *
          auxiliaryLeftFiberConsistencyValue (G := G) (r := r) ιA hρ fiberWeight ℓ := by
  classical
  let L : Games.Unique.UG
      (AuxiliaryNativeMixedGrassmannVertex G r)
      AuxiliaryNativeMixedGrassmannLabel
      (LeftConsistencyEdge (AuxiliaryLeftConsistencySampledEdge G r)) :=
    auxiliaryLeftConsistencyGame (G := G) (r := r) ιA hρ
      (auxiliaryLeftConsistencyBaseWeight (G := G) (r := r)
        αLi αLf interWeight fiberWeight)
  have hbase :
      (∑ e : AuxiliaryLeftConsistencyBaseEdge G r,
          (auxiliaryLeftConsistencyBaseWeight (G := G) (r := r)
            αLi αLf interWeight fiberWeight e : ℝ)) = 1 := by
    rw [auxiliaryLeftConsistencyBaseWeight_sum_eq_inter_fiber_mix, hinter, hfiber]
    linarith
  have htot : (L.tot : ℝ) = 1 := by
    exact auxiliaryLeftConsistencyGame_tot_eq_one (G := G) (r := r) ιA hρ
      (auxiliaryLeftConsistencyBaseWeight (G := G) (r := r)
        αLi αLf interWeight fiberWeight)
      hbase
  have hsat :
      (L.satWeight ℓ : ℝ) =
        (αLi : ℝ) *
            auxiliaryLeftInterConsistencyValue (G := G) (r := r) ιA hρ interWeight ℓ +
          (αLf : ℝ) *
            auxiliaryLeftFiberConsistencyValue (G := G) (r := r) ιA hρ fiberWeight ℓ := by
    exact auxiliaryLeftConsistencyGame_satWeight_eq_inter_fiber_mix
      (G := G) (r := r) ιA hρ αLi αLf interWeight fiberWeight ℓ
  have hmul := L.tot_mul_val_eq_sat ℓ
  change (L.tot : ℝ) * L.val ℓ = (L.satWeight ℓ : ℝ) at hmul
  rw [htot, one_mul, hsat] at hmul
  exact hmul

theorem auxiliaryRightConsistencyGame_value_eq_inter_fiber_mix
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    [Fintype (G.V × FullAtlasFiberPair G.b r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (αRi αRf : NNReal)
    (interWeight : G.V × FullAtlasInterPair G.b r → NNReal)
    (fiberWeight : G.V × FullAtlasFiberPair G.b r → NNReal)
    (hα : (αRi : ℝ) + (αRf : ℝ) = 1)
    (hinter : (∑ e : G.V × FullAtlasInterPair G.b r, (interWeight e : ℝ)) = 1)
    (hfiber : (∑ e : G.V × FullAtlasFiberPair G.b r, (fiberWeight e : ℝ)) = 1)
    (ℓ : AuxiliaryNativeMixedGrassmannVertex G r → AuxiliaryNativeMixedGrassmannLabel) :
    (auxiliaryRightConsistencyGame (G := G) (r := r) ιA hρ
        (auxiliaryRightConsistencyBaseWeight (G := G) (r := r)
          αRi αRf interWeight fiberWeight)).val ℓ =
      (αRi : ℝ) *
          auxiliaryRightInterConsistencyValue (G := G) (r := r) ιA hρ interWeight ℓ +
        (αRf : ℝ) *
          auxiliaryRightFiberConsistencyValue (G := G) (r := r) ιA hρ fiberWeight ℓ := by
  classical
  let Rg : Games.Unique.UG
      (AuxiliaryNativeMixedGrassmannVertex G r)
      AuxiliaryNativeMixedGrassmannLabel
      (RightConsistencyEdge (AuxiliaryRightConsistencySampledEdge G r)) :=
    auxiliaryRightConsistencyGame (G := G) (r := r) ιA hρ
      (auxiliaryRightConsistencyBaseWeight (G := G) (r := r)
        αRi αRf interWeight fiberWeight)
  have hbase :
      (∑ e : AuxiliaryRightConsistencyBaseEdge G r,
          (auxiliaryRightConsistencyBaseWeight (G := G) (r := r)
            αRi αRf interWeight fiberWeight e : ℝ)) = 1 := by
    rw [auxiliaryRightConsistencyBaseWeight_sum_eq_inter_fiber_mix, hinter, hfiber]
    linarith
  have htot : (Rg.tot : ℝ) = 1 := by
    exact auxiliaryRightConsistencyGame_tot_eq_one (G := G) (r := r) ιA hρ
      (auxiliaryRightConsistencyBaseWeight (G := G) (r := r)
        αRi αRf interWeight fiberWeight)
      hbase
  have hsat :
      (Rg.satWeight ℓ : ℝ) =
        (αRi : ℝ) *
            auxiliaryRightInterConsistencyValue (G := G) (r := r) ιA hρ interWeight ℓ +
          (αRf : ℝ) *
            auxiliaryRightFiberConsistencyValue (G := G) (r := r) ιA hρ fiberWeight ℓ := by
    exact auxiliaryRightConsistencyGame_satWeight_eq_inter_fiber_mix
      (G := G) (r := r) ιA hρ αRi αRf interWeight fiberWeight ℓ
  have hmul := Rg.tot_mul_val_eq_sat ℓ
  change (Rg.tot : ℝ) * Rg.val ℓ = (Rg.satWeight ℓ : ℝ) at hmul
  rw [htot, one_mul, hsat] at hmul
  exact hmul

/--
Auxiliary consistency split for the chosen-weight native mixed value surface, once the full-atlas
inter/fiber base distributions on both sides are normalized.
-/
def auxiliaryFullAtlasMixedGrassmannConsistencySplit
    [Fintype (G.U × FullAtlasInterPair G.a r)]
    [Fintype (G.U × FullAtlasFiberPair G.a r)]
    [Fintype (G.V × FullAtlasInterPair G.b r)]
    [Fintype (G.V × FullAtlasFiberPair G.b r)]
    (K : ℝ)
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (αLi αLf αRi αRf : NNReal)
    (leftInterWeight : G.U × FullAtlasInterPair G.a r → NNReal)
    (leftFiberWeight : G.U × FullAtlasFiberPair G.a r → NNReal)
    (rightInterWeight : G.V × FullAtlasInterPair G.b r → NNReal)
    (rightFiberWeight : G.V × FullAtlasFiberPair G.b r → NNReal)
    (hleftα : (αLi : ℝ) + (αLf : ℝ) = 1)
    (hrightα : (αRi : ℝ) + (αRf : ℝ) = 1)
    (hleftInter : (∑ e : G.U × FullAtlasInterPair G.a r,
      (leftInterWeight e : ℝ)) = 1)
    (hleftFiber : (∑ e : G.U × FullAtlasFiberPair G.a r,
      (leftFiberWeight e : ℝ)) = 1)
    (hrightInter : (∑ e : G.V × FullAtlasInterPair G.b r,
      (rightInterWeight e : ℝ)) = 1)
    (hrightFiber : (∑ e : G.V × FullAtlasFiberPair G.b r,
      (rightFiberWeight e : ℝ)) = 1) :
    (mixedGrassmannUGChosenWeights K
      (auxiliaryLeftConsistencyGame (G := G) (r := r) ιA hρ
        (auxiliaryLeftConsistencyBaseWeight (G := G) (r := r)
          αLi αLf leftInterWeight leftFiberWeight)).val
      (auxiliaryRightConsistencyGame (G := G) (r := r) ιA hρ
        (auxiliaryRightConsistencyBaseWeight (G := G) (r := r)
          αRi αRf rightInterWeight rightFiberWeight)).val
      (auxiliaryProjectionGame (G := G) (r := r) ιA hρ).val).ConsistencySplit where
  αLi := (αLi : ℝ)
  αLf := (αLf : ℝ)
  αRi := (αRi : ℝ)
  αRf := (αRf : ℝ)
  leftInterConsistencyValue :=
    auxiliaryLeftInterConsistencyValue (G := G) (r := r) ιA hρ leftInterWeight
  leftFiberConsistencyValue :=
    auxiliaryLeftFiberConsistencyValue (G := G) (r := r) ιA hρ leftFiberWeight
  rightInterConsistencyValue :=
    auxiliaryRightInterConsistencyValue (G := G) (r := r) ιA hρ rightInterWeight
  rightFiberConsistencyValue :=
    auxiliaryRightFiberConsistencyValue (G := G) (r := r) ιA hρ rightFiberWeight
  leftWeights_sum := hleftα
  rightWeights_sum := hrightα
  leftMix := by
    intro ℓ
    exact auxiliaryLeftConsistencyGame_value_eq_inter_fiber_mix
      (G := G) (r := r) ιA hρ αLi αLf leftInterWeight leftFiberWeight
      hleftα hleftInter hleftFiber ℓ
  rightMix := by
    intro ℓ
    exact auxiliaryRightConsistencyGame_value_eq_inter_fiber_mix
      (G := G) (r := r) ιA hρ αRi αRf rightInterWeight rightFiberWeight
      hrightα hrightInter hrightFiber ℓ

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
