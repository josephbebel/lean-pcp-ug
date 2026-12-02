import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.ComponentGamesF2
import UniqueGames.ConstantRegime.MixedGrassmann.ConsistencySplitF2

/-!
# Concrete inter/fiber value split for the binary mixed-Grassmann components

This file keeps the public native game three-component, but exposes the proof-level split of the
left and right consistency components into inter-dual-image and same-dual-image fiber checks.
The subcomponent values are defined directly as weighted satisfied masses over the sampled
subedges; the main theorems prove that the concrete component games from
`LongCodeVerifierCompressedQaryMixedGrassmannConcreteComponentGamesF2` have exactly those mixed
values.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannConcreteComponentSplit :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannConcreteComponentSplit : NeZero 2 :=
  ⟨by decide⟩

namespace CompatibleEdgeMass

/-- Predicate mass as a sum of NNReal-valued indicators, coerced to `ℝ`. -/
theorem weightedMass_eq_sum_if {E : Type*} [Fintype E]
    (w : E → NNReal) (p : E → Prop) [DecidablePred p] :
    weightedMass w p =
      ∑ e : E, ((if p e then w e else 0 : NNReal) : ℝ) := by
  classical
  unfold weightedMass weightedValue
  apply Finset.sum_congr rfl
  intro e _he
  by_cases hp : p e <;> simp [hp]

end CompatibleEdgeMass

namespace AffineProjectionQuotientEdge

variable {D r R : ℕ} {G : AffineProjectionOuter 2 D}

abbrev LeftInterConsistencySubedge (G : AffineProjectionOuter 2 D) (r : ℕ) :=
  ConsistencySubsampledEdge
    (Σ u : G.U, LeftInterPair (G := G) (r := r) u) r

abbrev LeftFiberConsistencySubedge (G : AffineProjectionOuter 2 D) (r : ℕ) :=
  ConsistencySubsampledEdge
    (Σ u : G.U, LeftFiberPair (G := G) (r := r) u) r

abbrev RightInterConsistencySubedge (G : AffineProjectionOuter 2 D) (r : ℕ) :=
  ConsistencySubsampledEdge
    (Σ v : G.V, RightInterPair (G := G) (r := r) v) r

abbrev RightFiberConsistencySubedge (G : AffineProjectionOuter 2 D) (r : ℕ) :=
  ConsistencySubsampledEdge
    (Σ v : G.V, RightFiberPair (G := G) (r := r) v) r

/-- Embed a left inter subedge into the concrete left consistency edge surface. -/
def leftInterToConsistencySampledEdge
    (e : LeftInterConsistencySubedge G r) : LeftConsistencySampledEdge G r where
  base := LeftConsistencyBaseEdge.inter e.base
  srcRaw := e.srcRaw
  noise := e.noise

/-- Embed a left fiber subedge into the concrete left consistency edge surface. -/
def leftFiberToConsistencySampledEdge
    (e : LeftFiberConsistencySubedge G r) : LeftConsistencySampledEdge G r where
  base := LeftConsistencyBaseEdge.fiber e.base
  srcRaw := e.srcRaw
  noise := e.noise

/-- Embed a right inter subedge into the concrete right consistency edge surface. -/
def rightInterToConsistencySampledEdge
    (e : RightInterConsistencySubedge G r) : RightConsistencySampledEdge G r where
  base := RightConsistencyBaseEdge.inter e.base
  srcRaw := e.srcRaw
  noise := e.noise

/-- Embed a right fiber subedge into the concrete right consistency edge surface. -/
def rightFiberToConsistencySampledEdge
    (e : RightFiberConsistencySubedge G r) : RightConsistencySampledEdge G r where
  base := RightConsistencyBaseEdge.fiber e.base
  srcRaw := e.srcRaw
  noise := e.noise

/-- Split a sampled left consistency edge into its proof-level inter/fiber subedge. -/
def leftConsistencySampledEdgeEquivInterFiber :
    LeftConsistencySampledEdge G r ≃
      Sum (LeftInterConsistencySubedge G r) (LeftFiberConsistencySubedge G r) where
  toFun e :=
    match e.base with
    | LeftConsistencyBaseEdge.inter base =>
        Sum.inl ⟨base, e.srcRaw, e.noise⟩
    | LeftConsistencyBaseEdge.fiber base =>
        Sum.inr ⟨base, e.srcRaw, e.noise⟩
  invFun
    | Sum.inl e => leftInterToConsistencySampledEdge (G := G) (r := r) e
    | Sum.inr e => leftFiberToConsistencySampledEdge (G := G) (r := r) e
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

/-- Split a sampled right consistency edge into its proof-level inter/fiber subedge. -/
def rightConsistencySampledEdgeEquivInterFiber :
    RightConsistencySampledEdge G r ≃
      Sum (RightInterConsistencySubedge G r) (RightFiberConsistencySubedge G r) where
  toFun e :=
    match e.base with
    | RightConsistencyBaseEdge.inter base =>
        Sum.inl ⟨base, e.srcRaw, e.noise⟩
    | RightConsistencyBaseEdge.fiber base =>
        Sum.inr ⟨base, e.srcRaw, e.noise⟩
  invFun
    | Sum.inl e => rightInterToConsistencySampledEdge (G := G) (r := r) e
    | Sum.inr e => rightFiberToConsistencySampledEdge (G := G) (r := r) e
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

/-- Satisfaction predicate of a left inter consistency subedge under a native labeling. -/
def leftInterConsistencySat
    (ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel)
    (e : LeftInterConsistencySubedge G r) : Prop :=
  let e' := leftInterToConsistencySampledEdge (G := G) (r := r) e
  ℓ (leftConsistencyTgt (G := G) (r := r) e') =
    nativeAddValueEquiv e'.outputShift (ℓ (leftConsistencySrc (G := G) (r := r) e'))

/-- Satisfaction predicate of a left fiber consistency subedge under a native labeling. -/
def leftFiberConsistencySat
    (ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel)
    (e : LeftFiberConsistencySubedge G r) : Prop :=
  let e' := leftFiberToConsistencySampledEdge (G := G) (r := r) e
  ℓ (leftConsistencyTgt (G := G) (r := r) e') =
    nativeAddValueEquiv e'.outputShift (ℓ (leftConsistencySrc (G := G) (r := r) e'))

/-- Satisfaction predicate of a right inter consistency subedge under a native labeling. -/
def rightInterConsistencySat
    (ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel)
    (e : RightInterConsistencySubedge G r) : Prop :=
  let e' := rightInterToConsistencySampledEdge (G := G) (r := r) e
  ℓ (rightConsistencyTgt (G := G) (r := r) e') =
    nativeAddValueEquiv e'.outputShift (ℓ (rightConsistencySrc (G := G) (r := r) e'))

/-- Satisfaction predicate of a right fiber consistency subedge under a native labeling. -/
def rightFiberConsistencySat
    (ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel)
    (e : RightFiberConsistencySubedge G r) : Prop :=
  let e' := rightFiberToConsistencySampledEdge (G := G) (r := r) e
  ℓ (rightConsistencyTgt (G := G) (r := r) e') =
    nativeAddValueEquiv e'.outputShift (ℓ (rightConsistencySrc (G := G) (r := r) e'))

/-- Concrete left inter-dual-image consistency value. -/
def leftInterConsistencyValueConcrete
    [∀ u : G.U, Fintype (LeftInterPair (G := G) (r := r) u)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (interWeight : (Σ u : G.U, LeftInterPair (G := G) (r := r) u) → NNReal)
    (ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel) : ℝ :=
  CompatibleEdgeMass.weightedMass
    (consistencySubsampledWeight (r := r) ιA hρ interWeight)
    (leftInterConsistencySat (G := G) (r := r) ℓ)

/-- Concrete left same-dual fiber consistency value. -/
def leftFiberConsistencyValueConcrete
    [∀ u : G.U, Fintype (LeftFiberPair (G := G) (r := r) u)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (fiberWeight : (Σ u : G.U, LeftFiberPair (G := G) (r := r) u) → NNReal)
    (ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel) : ℝ :=
  CompatibleEdgeMass.weightedMass
    (consistencySubsampledWeight (r := r) ιA hρ fiberWeight)
    (leftFiberConsistencySat (G := G) (r := r) ℓ)

/-- Concrete right inter-dual-image consistency value. -/
def rightInterConsistencyValueConcrete
    [∀ v : G.V, Fintype (RightInterPair (G := G) (r := r) v)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (interWeight : (Σ v : G.V, RightInterPair (G := G) (r := r) v) → NNReal)
    (ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel) : ℝ :=
  CompatibleEdgeMass.weightedMass
    (consistencySubsampledWeight (r := r) ιA hρ interWeight)
    (rightInterConsistencySat (G := G) (r := r) ℓ)

/-- Concrete right same-dual fiber consistency value. -/
def rightFiberConsistencyValueConcrete
    [∀ v : G.V, Fintype (RightFiberPair (G := G) (r := r) v)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (fiberWeight : (Σ v : G.V, RightFiberPair (G := G) (r := r) v) → NNReal)
    (ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel) : ℝ :=
  CompatibleEdgeMass.weightedMass
    (consistencySubsampledWeight (r := r) ιA hρ fiberWeight)
    (rightFiberConsistencySat (G := G) (r := r) ℓ)

theorem leftConsistencyGame_satWeight_eq_inter_fiber_mix_concrete
    [∀ u : G.U, Fintype (LeftInterPair (G := G) (r := r) u)]
    [∀ u : G.U, Fintype (LeftFiberPair (G := G) (r := r) u)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (αLi αLf : NNReal)
    (interWeight : (Σ u : G.U, LeftInterPair (G := G) (r := r) u) → NNReal)
    (fiberWeight : (Σ u : G.U, LeftFiberPair (G := G) (r := r) u) → NNReal)
    (ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel) :
    ((leftConsistencyGame (G := G) (r := r) ιA hρ
        (leftConsistencyBaseWeight (G := G) (r := r) αLi αLf interWeight fiberWeight)
        ).satWeight ℓ : ℝ) =
      (αLi : ℝ) *
          leftInterConsistencyValueConcrete (G := G) (r := r) ιA hρ interWeight ℓ +
        (αLf : ℝ) *
          leftFiberConsistencyValueConcrete (G := G) (r := r) ιA hρ fiberWeight ℓ := by
  classical
  let L : Games.Unique.UG
      (NativeMixedGrassmannVertex G r)
      NativeMixedGrassmannLabel
      (LeftConsistencyEdge (LeftConsistencySampledEdge G r)) :=
    leftConsistencyGame (G := G) (r := r) ιA hρ
      (leftConsistencyBaseWeight (G := G) (r := r) αLi αLf interWeight fiberWeight)
  change (L.satWeight ℓ : ℝ) =
    (αLi : ℝ) *
        leftInterConsistencyValueConcrete (G := G) (r := r) ιA hρ interWeight ℓ +
      (αLf : ℝ) *
        leftFiberConsistencyValueConcrete (G := G) (r := r) ιA hρ fiberWeight ℓ
  dsimp [Games.Unique.UG.satWeight]
  rw [NNReal.coe_sum]
  have hwrap :
      (∑ e : LeftConsistencyEdge (LeftConsistencySampledEdge G r),
          ((if L.sat ℓ e then L.w e else 0 : NNReal) : ℝ)) =
        ∑ e : LeftConsistencySampledEdge G r,
          ((if L.sat ℓ ({ edge := e } : LeftConsistencyEdge (LeftConsistencySampledEdge G r))
            then L.w ({ edge := e } : LeftConsistencyEdge (LeftConsistencySampledEdge G r))
            else 0 : NNReal) : ℝ) := by
    exact Fintype.sum_equiv
      (LeftConsistencyEdge.equiv (LeftConsistencySampledEdge G r))
      (fun e : LeftConsistencyEdge (LeftConsistencySampledEdge G r) =>
        ((if L.sat ℓ e then L.w e else 0 : NNReal) : ℝ))
      (fun e : LeftConsistencySampledEdge G r =>
        ((if L.sat ℓ ({ edge := e } : LeftConsistencyEdge (LeftConsistencySampledEdge G r))
          then L.w ({ edge := e } : LeftConsistencyEdge (LeftConsistencySampledEdge G r))
          else 0 : NNReal) : ℝ))
      (by intro e; rfl)
  -- The goal's `ite` carries the `Classical.propDecidable` instance baked into
  -- `Games.Unique.UG.satWeight`, while `hwrap` is elaborated with the real `Games.Unique.UG.satDecidable`;
  -- `congr!` bridges the (subsingleton) `Decidable` argument.
  refine Eq.trans (by congr!) (hwrap.trans ?_)
  have hsplit :
      (∑ e : LeftConsistencySampledEdge G r,
          ((if L.sat ℓ ({ edge := e } : LeftConsistencyEdge (LeftConsistencySampledEdge G r))
            then L.w ({ edge := e } : LeftConsistencyEdge (LeftConsistencySampledEdge G r))
            else 0 : NNReal) : ℝ)) =
        ∑ e : Sum (LeftInterConsistencySubedge G r) (LeftFiberConsistencySubedge G r),
          match e with
          | Sum.inl e =>
              (αLi : ℝ) *
                ((if leftInterConsistencySat (G := G) (r := r) ℓ e then
                    consistencySubsampledWeight (r := r) ιA hρ interWeight e
                  else 0 : NNReal) : ℝ)
          | Sum.inr e =>
              (αLf : ℝ) *
                ((if leftFiberConsistencySat (G := G) (r := r) ℓ e then
                    consistencySubsampledWeight (r := r) ιA hρ fiberWeight e
                  else 0 : NNReal) : ℝ) := by
    exact Fintype.sum_equiv
      (leftConsistencySampledEdgeEquivInterFiber (G := G) (r := r))
      (fun e : LeftConsistencySampledEdge G r =>
        ((if L.sat ℓ ({ edge := e } : LeftConsistencyEdge (LeftConsistencySampledEdge G r))
          then L.w ({ edge := e } : LeftConsistencyEdge (LeftConsistencySampledEdge G r))
          else 0 : NNReal) : ℝ))
      (fun e : Sum (LeftInterConsistencySubedge G r) (LeftFiberConsistencySubedge G r) =>
        match e with
        | Sum.inl e =>
            (αLi : ℝ) *
              ((if leftInterConsistencySat (G := G) (r := r) ℓ e then
                  consistencySubsampledWeight (r := r) ιA hρ interWeight e
                else 0 : NNReal) : ℝ)
        | Sum.inr e =>
            (αLf : ℝ) *
              ((if leftFiberConsistencySat (G := G) (r := r) ℓ e then
                  consistencySubsampledWeight (r := r) ιA hρ fiberWeight e
                else 0 : NNReal) : ℝ))
      (by
        intro e
        cases e with
        | mk base srcRaw noise =>
          cases base with
          | inter base =>
            let e' : LeftConsistencySampledEdge G r :=
              { base := LeftConsistencyBaseEdge.inter base, srcRaw := srcRaw, noise := noise }
            by_cases h :
                ℓ (leftConsistencyTgt (G := G) (r := r) e') =
                  nativeAddValueEquiv e'.outputShift
                    (ℓ (leftConsistencySrc (G := G) (r := r) e'))
            · simp [L, Games.Unique.UG.sat, leftConsistencyGame,
                leftConsistencySampledEdgeEquivInterFiber, leftInterConsistencySat,
                leftInterToConsistencySampledEdge, e', h,
                leftConsistencySampledWeight, leftConsistencyBaseWeight,
                consistencySubsampledWeight, mul_assoc]
            · simp [L, Games.Unique.UG.sat, leftConsistencyGame,
                leftConsistencySampledEdgeEquivInterFiber, leftInterConsistencySat,
                leftInterToConsistencySampledEdge, e', h,
                leftConsistencySampledWeight]
          | fiber base =>
            let e' : LeftConsistencySampledEdge G r :=
              { base := LeftConsistencyBaseEdge.fiber base, srcRaw := srcRaw, noise := noise }
            by_cases h :
                ℓ (leftConsistencyTgt (G := G) (r := r) e') =
                  nativeAddValueEquiv e'.outputShift
                    (ℓ (leftConsistencySrc (G := G) (r := r) e'))
            · simp [L, Games.Unique.UG.sat, leftConsistencyGame,
                leftConsistencySampledEdgeEquivInterFiber, leftFiberConsistencySat,
                leftFiberToConsistencySampledEdge, e', h,
                leftConsistencySampledWeight, leftConsistencyBaseWeight,
                consistencySubsampledWeight, mul_assoc]
            · simp [L, Games.Unique.UG.sat, leftConsistencyGame,
                leftConsistencySampledEdgeEquivInterFiber, leftFiberConsistencySat,
                leftFiberToConsistencySampledEdge, e', h,
                leftConsistencySampledWeight])
  refine hsplit.trans ?_
  simp [leftInterConsistencyValueConcrete, leftFiberConsistencyValueConcrete,
    CompatibleEdgeMass.weightedMass_eq_sum_if, Finset.mul_sum]

theorem rightConsistencyGame_satWeight_eq_inter_fiber_mix_concrete
    [∀ v : G.V, Fintype (RightInterPair (G := G) (r := r) v)]
    [∀ v : G.V, Fintype (RightFiberPair (G := G) (r := r) v)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (αRi αRf : NNReal)
    (interWeight : (Σ v : G.V, RightInterPair (G := G) (r := r) v) → NNReal)
    (fiberWeight : (Σ v : G.V, RightFiberPair (G := G) (r := r) v) → NNReal)
    (ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel) :
    ((rightConsistencyGame (G := G) (r := r) ιA hρ
        (rightConsistencyBaseWeight (G := G) (r := r) αRi αRf interWeight fiberWeight)
        ).satWeight ℓ : ℝ) =
      (αRi : ℝ) *
          rightInterConsistencyValueConcrete (G := G) (r := r) ιA hρ interWeight ℓ +
        (αRf : ℝ) *
          rightFiberConsistencyValueConcrete (G := G) (r := r) ιA hρ fiberWeight ℓ := by
  classical
  let Rg : Games.Unique.UG
      (NativeMixedGrassmannVertex G r)
      NativeMixedGrassmannLabel
      (RightConsistencyEdge (RightConsistencySampledEdge G r)) :=
    rightConsistencyGame (G := G) (r := r) ιA hρ
      (rightConsistencyBaseWeight (G := G) (r := r) αRi αRf interWeight fiberWeight)
  change (Rg.satWeight ℓ : ℝ) =
    (αRi : ℝ) *
        rightInterConsistencyValueConcrete (G := G) (r := r) ιA hρ interWeight ℓ +
      (αRf : ℝ) *
        rightFiberConsistencyValueConcrete (G := G) (r := r) ιA hρ fiberWeight ℓ
  dsimp [Games.Unique.UG.satWeight]
  rw [NNReal.coe_sum]
  have hwrap :
      (∑ e : RightConsistencyEdge (RightConsistencySampledEdge G r),
          ((if Rg.sat ℓ e then Rg.w e else 0 : NNReal) : ℝ)) =
        ∑ e : RightConsistencySampledEdge G r,
          ((if Rg.sat ℓ ({ edge := e } : RightConsistencyEdge (RightConsistencySampledEdge G r))
            then Rg.w ({ edge := e } : RightConsistencyEdge (RightConsistencySampledEdge G r))
            else 0 : NNReal) : ℝ) := by
    exact Fintype.sum_equiv
      (RightConsistencyEdge.equiv (RightConsistencySampledEdge G r))
      (fun e : RightConsistencyEdge (RightConsistencySampledEdge G r) =>
        ((if Rg.sat ℓ e then Rg.w e else 0 : NNReal) : ℝ))
      (fun e : RightConsistencySampledEdge G r =>
        ((if Rg.sat ℓ ({ edge := e } : RightConsistencyEdge (RightConsistencySampledEdge G r))
          then Rg.w ({ edge := e } : RightConsistencyEdge (RightConsistencySampledEdge G r))
          else 0 : NNReal) : ℝ))
      (by intro e; rfl)
  -- The goal's `ite` carries the `Classical.propDecidable` instance baked into
  -- `Games.Unique.UG.satWeight`, while `hwrap` is elaborated with the real `Games.Unique.UG.satDecidable`;
  -- `congr!` bridges the (subsingleton) `Decidable` argument.
  refine Eq.trans (by congr!) (hwrap.trans ?_)
  have hsplit :
      (∑ e : RightConsistencySampledEdge G r,
          ((if Rg.sat ℓ ({ edge := e } : RightConsistencyEdge (RightConsistencySampledEdge G r))
            then Rg.w ({ edge := e } : RightConsistencyEdge (RightConsistencySampledEdge G r))
            else 0 : NNReal) : ℝ)) =
        ∑ e : Sum (RightInterConsistencySubedge G r) (RightFiberConsistencySubedge G r),
          match e with
          | Sum.inl e =>
              (αRi : ℝ) *
                ((if rightInterConsistencySat (G := G) (r := r) ℓ e then
                    consistencySubsampledWeight (r := r) ιA hρ interWeight e
                  else 0 : NNReal) : ℝ)
          | Sum.inr e =>
              (αRf : ℝ) *
                ((if rightFiberConsistencySat (G := G) (r := r) ℓ e then
                    consistencySubsampledWeight (r := r) ιA hρ fiberWeight e
                  else 0 : NNReal) : ℝ) := by
    exact Fintype.sum_equiv
      (rightConsistencySampledEdgeEquivInterFiber (G := G) (r := r))
      (fun e : RightConsistencySampledEdge G r =>
        ((if Rg.sat ℓ ({ edge := e } : RightConsistencyEdge (RightConsistencySampledEdge G r))
          then Rg.w ({ edge := e } : RightConsistencyEdge (RightConsistencySampledEdge G r))
          else 0 : NNReal) : ℝ))
      (fun e : Sum (RightInterConsistencySubedge G r) (RightFiberConsistencySubedge G r) =>
        match e with
        | Sum.inl e =>
            (αRi : ℝ) *
              ((if rightInterConsistencySat (G := G) (r := r) ℓ e then
                  consistencySubsampledWeight (r := r) ιA hρ interWeight e
                else 0 : NNReal) : ℝ)
        | Sum.inr e =>
            (αRf : ℝ) *
              ((if rightFiberConsistencySat (G := G) (r := r) ℓ e then
                  consistencySubsampledWeight (r := r) ιA hρ fiberWeight e
                else 0 : NNReal) : ℝ))
      (by
        intro e
        cases e with
        | mk base srcRaw noise =>
          cases base with
          | inter base =>
            let e' : RightConsistencySampledEdge G r :=
              { base := RightConsistencyBaseEdge.inter base, srcRaw := srcRaw, noise := noise }
            by_cases h :
                ℓ (rightConsistencyTgt (G := G) (r := r) e') =
                  nativeAddValueEquiv e'.outputShift
                    (ℓ (rightConsistencySrc (G := G) (r := r) e'))
            · simp [Rg, Games.Unique.UG.sat, rightConsistencyGame,
                rightConsistencySampledEdgeEquivInterFiber, rightInterConsistencySat,
                rightInterToConsistencySampledEdge, e', h,
                rightConsistencySampledWeight, rightConsistencyBaseWeight,
                consistencySubsampledWeight, mul_assoc]
            · simp [Rg, Games.Unique.UG.sat, rightConsistencyGame,
                rightConsistencySampledEdgeEquivInterFiber, rightInterConsistencySat,
                rightInterToConsistencySampledEdge, e', h,
                rightConsistencySampledWeight]
          | fiber base =>
            let e' : RightConsistencySampledEdge G r :=
              { base := RightConsistencyBaseEdge.fiber base, srcRaw := srcRaw, noise := noise }
            by_cases h :
                ℓ (rightConsistencyTgt (G := G) (r := r) e') =
                  nativeAddValueEquiv e'.outputShift
                    (ℓ (rightConsistencySrc (G := G) (r := r) e'))
            · simp [Rg, Games.Unique.UG.sat, rightConsistencyGame,
                rightConsistencySampledEdgeEquivInterFiber, rightFiberConsistencySat,
                rightFiberToConsistencySampledEdge, e', h,
                rightConsistencySampledWeight, rightConsistencyBaseWeight,
                consistencySubsampledWeight, mul_assoc]
            · simp [Rg, Games.Unique.UG.sat, rightConsistencyGame,
                rightConsistencySampledEdgeEquivInterFiber, rightFiberConsistencySat,
                rightFiberToConsistencySampledEdge, e', h,
                rightConsistencySampledWeight])
  refine hsplit.trans ?_
  simp [rightInterConsistencyValueConcrete, rightFiberConsistencyValueConcrete,
    CompatibleEdgeMass.weightedMass_eq_sum_if, Finset.mul_sum]

theorem leftConsistencyGame_value_eq_inter_fiber_mix_concrete
    [∀ u : G.U, Fintype (LeftInterPair (G := G) (r := r) u)]
    [∀ u : G.U, Fintype (LeftFiberPair (G := G) (r := r) u)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (αLi αLf : NNReal)
    (interWeight : (Σ u : G.U, LeftInterPair (G := G) (r := r) u) → NNReal)
    (fiberWeight : (Σ u : G.U, LeftFiberPair (G := G) (r := r) u) → NNReal)
    (hα : (αLi : ℝ) + (αLf : ℝ) = 1)
    (hinter :
      (∑ e : (Σ u : G.U, LeftInterPair (G := G) (r := r) u),
        (interWeight e : ℝ)) = 1)
    (hfiber :
      (∑ e : (Σ u : G.U, LeftFiberPair (G := G) (r := r) u),
        (fiberWeight e : ℝ)) = 1)
    (ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel) :
    (leftConsistencyGame (G := G) (r := r) ιA hρ
        (leftConsistencyBaseWeight (G := G) (r := r) αLi αLf interWeight fiberWeight)
        ).val ℓ =
      (αLi : ℝ) *
          leftInterConsistencyValueConcrete (G := G) (r := r) ιA hρ interWeight ℓ +
        (αLf : ℝ) *
          leftFiberConsistencyValueConcrete (G := G) (r := r) ιA hρ fiberWeight ℓ := by
  classical
  let L : Games.Unique.UG
      (NativeMixedGrassmannVertex G r)
      NativeMixedGrassmannLabel
      (LeftConsistencyEdge (LeftConsistencySampledEdge G r)) :=
    leftConsistencyGame (G := G) (r := r) ιA hρ
      (leftConsistencyBaseWeight (G := G) (r := r) αLi αLf interWeight fiberWeight)
  have hbase :
      (∑ e : LeftConsistencyBaseEdge G r,
          (leftConsistencyBaseWeight (G := G) (r := r)
            αLi αLf interWeight fiberWeight e : ℝ)) = 1 := by
    rw [leftConsistencyBaseWeight_sum_eq_inter_fiber_mix, hinter, hfiber]
    linarith
  have htot : (L.tot : ℝ) = 1 := by
    exact leftConsistencyGame_tot_eq_one (G := G) (r := r) ιA hρ
      (leftConsistencyBaseWeight (G := G) (r := r) αLi αLf interWeight fiberWeight)
      hbase
  have hsat :
      (L.satWeight ℓ : ℝ) =
        (αLi : ℝ) *
            leftInterConsistencyValueConcrete (G := G) (r := r) ιA hρ interWeight ℓ +
          (αLf : ℝ) *
            leftFiberConsistencyValueConcrete (G := G) (r := r) ιA hρ fiberWeight ℓ := by
    exact leftConsistencyGame_satWeight_eq_inter_fiber_mix_concrete
      (G := G) (r := r) ιA hρ αLi αLf interWeight fiberWeight ℓ
  have hmul := L.tot_mul_val_eq_sat ℓ
  change (L.tot : ℝ) * L.val ℓ = (L.satWeight ℓ : ℝ) at hmul
  rw [htot, one_mul, hsat] at hmul
  exact hmul

theorem rightConsistencyGame_value_eq_inter_fiber_mix_concrete
    [∀ v : G.V, Fintype (RightInterPair (G := G) (r := r) v)]
    [∀ v : G.V, Fintype (RightFiberPair (G := G) (r := r) v)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (αRi αRf : NNReal)
    (interWeight : (Σ v : G.V, RightInterPair (G := G) (r := r) v) → NNReal)
    (fiberWeight : (Σ v : G.V, RightFiberPair (G := G) (r := r) v) → NNReal)
    (hα : (αRi : ℝ) + (αRf : ℝ) = 1)
    (hinter :
      (∑ e : (Σ v : G.V, RightInterPair (G := G) (r := r) v),
        (interWeight e : ℝ)) = 1)
    (hfiber :
      (∑ e : (Σ v : G.V, RightFiberPair (G := G) (r := r) v),
        (fiberWeight e : ℝ)) = 1)
    (ℓ : NativeMixedGrassmannVertex G r → NativeMixedGrassmannLabel) :
    (rightConsistencyGame (G := G) (r := r) ιA hρ
        (rightConsistencyBaseWeight (G := G) (r := r) αRi αRf interWeight fiberWeight)
        ).val ℓ =
      (αRi : ℝ) *
          rightInterConsistencyValueConcrete (G := G) (r := r) ιA hρ interWeight ℓ +
        (αRf : ℝ) *
          rightFiberConsistencyValueConcrete (G := G) (r := r) ιA hρ fiberWeight ℓ := by
  classical
  let Rg : Games.Unique.UG
      (NativeMixedGrassmannVertex G r)
      NativeMixedGrassmannLabel
      (RightConsistencyEdge (RightConsistencySampledEdge G r)) :=
    rightConsistencyGame (G := G) (r := r) ιA hρ
      (rightConsistencyBaseWeight (G := G) (r := r) αRi αRf interWeight fiberWeight)
  have hbase :
      (∑ e : RightConsistencyBaseEdge G r,
          (rightConsistencyBaseWeight (G := G) (r := r)
            αRi αRf interWeight fiberWeight e : ℝ)) = 1 := by
    rw [rightConsistencyBaseWeight_sum_eq_inter_fiber_mix, hinter, hfiber]
    linarith
  have htot : (Rg.tot : ℝ) = 1 := by
    exact rightConsistencyGame_tot_eq_one (G := G) (r := r) ιA hρ
      (rightConsistencyBaseWeight (G := G) (r := r) αRi αRf interWeight fiberWeight)
      hbase
  have hsat :
      (Rg.satWeight ℓ : ℝ) =
        (αRi : ℝ) *
            rightInterConsistencyValueConcrete (G := G) (r := r) ιA hρ interWeight ℓ +
          (αRf : ℝ) *
            rightFiberConsistencyValueConcrete (G := G) (r := r) ιA hρ fiberWeight ℓ := by
    exact rightConsistencyGame_satWeight_eq_inter_fiber_mix_concrete
      (G := G) (r := r) ιA hρ αRi αRf interWeight fiberWeight ℓ
  have hmul := Rg.tot_mul_val_eq_sat ℓ
  change (Rg.tot : ℝ) * Rg.val ℓ = (Rg.satWeight ℓ : ℝ) at hmul
  rw [htot, one_mul, hsat] at hmul
  exact hmul

/--
Concrete consistency split for the chosen-weight native mixed value surface, once the inter/fiber
base distributions on both sides are normalized.
-/
def concreteMixedGrassmannConsistencySplit
    [∀ u : G.U, Fintype (LeftInterPair (G := G) (r := r) u)]
    [∀ u : G.U, Fintype (LeftFiberPair (G := G) (r := r) u)]
    [∀ v : G.V, Fintype (RightInterPair (G := G) (r := r) v)]
    [∀ v : G.V, Fintype (RightFiberPair (G := G) (r := r) v)]
    (K : ℝ)
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (αLi αLf αRi αRf : NNReal)
    (leftInterWeight : (Σ u : G.U, LeftInterPair (G := G) (r := r) u) → NNReal)
    (leftFiberWeight : (Σ u : G.U, LeftFiberPair (G := G) (r := r) u) → NNReal)
    (rightInterWeight : (Σ v : G.V, RightInterPair (G := G) (r := r) v) → NNReal)
    (rightFiberWeight : (Σ v : G.V, RightFiberPair (G := G) (r := r) v) → NNReal)
    (hleftα : (αLi : ℝ) + (αLf : ℝ) = 1)
    (hrightα : (αRi : ℝ) + (αRf : ℝ) = 1)
    (hleftInter :
      (∑ e : (Σ u : G.U, LeftInterPair (G := G) (r := r) u),
        (leftInterWeight e : ℝ)) = 1)
    (hleftFiber :
      (∑ e : (Σ u : G.U, LeftFiberPair (G := G) (r := r) u),
        (leftFiberWeight e : ℝ)) = 1)
    (hrightInter :
      (∑ e : (Σ v : G.V, RightInterPair (G := G) (r := r) v),
        (rightInterWeight e : ℝ)) = 1)
    (hrightFiber :
      (∑ e : (Σ v : G.V, RightFiberPair (G := G) (r := r) v),
        (rightFiberWeight e : ℝ)) = 1) :
    (mixedGrassmannUGChosenWeights K
      (leftConsistencyGame (G := G) (r := r) ιA hρ
        (leftConsistencyBaseWeight (G := G) (r := r)
          αLi αLf leftInterWeight leftFiberWeight)).val
      (rightConsistencyGame (G := G) (r := r) ιA hρ
        (rightConsistencyBaseWeight (G := G) (r := r)
          αRi αRf rightInterWeight rightFiberWeight)).val
      (projectionGame (G := G) (r := r) ιA hρ).val).ConsistencySplit where
  αLi := (αLi : ℝ)
  αLf := (αLf : ℝ)
  αRi := (αRi : ℝ)
  αRf := (αRf : ℝ)
  leftInterConsistencyValue :=
    leftInterConsistencyValueConcrete (G := G) (r := r) ιA hρ leftInterWeight
  leftFiberConsistencyValue :=
    leftFiberConsistencyValueConcrete (G := G) (r := r) ιA hρ leftFiberWeight
  rightInterConsistencyValue :=
    rightInterConsistencyValueConcrete (G := G) (r := r) ιA hρ rightInterWeight
  rightFiberConsistencyValue :=
    rightFiberConsistencyValueConcrete (G := G) (r := r) ιA hρ rightFiberWeight
  leftWeights_sum := hleftα
  rightWeights_sum := hrightα
  leftMix := by
    intro ℓ
    exact leftConsistencyGame_value_eq_inter_fiber_mix_concrete
      (G := G) (r := r) ιA hρ αLi αLf leftInterWeight leftFiberWeight
      hleftα hleftInter hleftFiber ℓ
  rightMix := by
    intro ℓ
    exact rightConsistencyGame_value_eq_inter_fiber_mix_concrete
      (G := G) (r := r) ιA hρ αRi αRf rightInterWeight rightFiberWeight
      hrightα hrightInter hrightFiber ℓ

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
