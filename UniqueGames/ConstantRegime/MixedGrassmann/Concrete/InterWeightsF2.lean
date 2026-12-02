import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.BaseWeightsF2
import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.RepresentativeMarginsF2

/-!
# Staged concrete inter weights

The concrete component surface uses `LeftInterPair` and `RightInterPair`, which remember only the
two observation patches and the spanned `(r + 1)` dual subspace.  The canonical Grassmann
off-diagonal construction is naturally staged: first sample an off-diagonal key, then forget that
key to the component-facing pair record.

This file names that staged interface and proves the finite push-forward algebra once.  After an
actual off-diagonal key construction supplies normalized endpoint marginals, these lemmas give the
component pair weights, representative-sampler coherence identities, and vertex-averaged base
normalization without reopening the large sampler files.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannConcreteInterWeights :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannConcreteInterWeights : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge
open Boolean

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

theorem coe_ite_nnreal {c : Prop} [Decidable c] (a b : NNReal) :
    ((if c then a else b : NNReal) : ℝ) =
      if c then (a : ℝ) else (b : ℝ) := by
  by_cases hc : c <;> simp [hc]

/--
A staged left inter sampler over one outer left vertex.

The key type is the still-to-be-instantiated off-diagonal Grassmann sampler.  The fields expose
the two concrete endpoint patches and their spanned `(r + 1)` dual image; the last three fields are
exactly the normalization and endpoint-marginal facts needed by the representative aggregation
route.
-/
structure LeftInterStagedSampler (u : G.U) where
  Key : Type
  fintypeKey : Fintype Key
  keyWeight : Key → NNReal
  p₁ : Key → LeftObservationPatch (G := G) (r := r) u
  p₂ : Key → LeftObservationPatch (G := G) (r := r) u
  span : Key →
    GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 G.a)) (r + 1)
  left_le_span : ∀ key,
    GrassmannAgreement.GrassmannContains F2
      (Module.Dual F2 (AffineLabelSpace 2 G.a))
      (leftObsDualImage (G := G) (r := r) u (p₁ key)) (span key)
  right_le_span : ∀ key,
    GrassmannAgreement.GrassmannContains F2
      (Module.Dual F2 (AffineLabelSpace 2 G.a))
      (leftObsDualImage (G := G) (r := r) u (p₂ key)) (span key)
  span_eq_sup : ∀ key,
    ((leftObsDualImage (G := G) (r := r) u (p₁ key) :
        Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.a))) ⊔
      (leftObsDualImage (G := G) (r := r) u (p₂ key) :
        Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.a)))) =
      (span key : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.a)))
  keyWeight_sum : (∑ key : Key, (keyWeight key : ℝ)) = 1
  leftMarginal : ∀ patch : LeftObservationPatch (G := G) (r := r) u,
    (∑ key : Key, if p₁ key = patch then (keyWeight key : ℝ) else 0) =
      (uniformObservationWeight patch : ℝ)
  rightMarginal : ∀ patch : LeftObservationPatch (G := G) (r := r) u,
    (∑ key : Key, if p₂ key = patch then (keyWeight key : ℝ) else 0) =
      (uniformObservationWeight patch : ℝ)

/-- A staged right inter sampler over one outer right vertex. -/
structure RightInterStagedSampler (v : G.V) where
  Key : Type
  fintypeKey : Fintype Key
  keyWeight : Key → NNReal
  p₁ : Key → RightObservationPatch (G := G) (r := r) v
  p₂ : Key → RightObservationPatch (G := G) (r := r) v
  span : Key →
    GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 G.b)) (r + 1)
  left_le_span : ∀ key,
    GrassmannAgreement.GrassmannContains F2
      (Module.Dual F2 (AffineLabelSpace 2 G.b))
      (rightObsDualImage (G := G) (r := r) v (p₁ key)) (span key)
  right_le_span : ∀ key,
    GrassmannAgreement.GrassmannContains F2
      (Module.Dual F2 (AffineLabelSpace 2 G.b))
      (rightObsDualImage (G := G) (r := r) v (p₂ key)) (span key)
  span_eq_sup : ∀ key,
    ((rightObsDualImage (G := G) (r := r) v (p₁ key) :
        Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.b))) ⊔
      (rightObsDualImage (G := G) (r := r) v (p₂ key) :
        Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.b)))) =
      (span key : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.b)))
  keyWeight_sum : (∑ key : Key, (keyWeight key : ℝ)) = 1
  leftMarginal : ∀ patch : RightObservationPatch (G := G) (r := r) v,
    (∑ key : Key, if p₁ key = patch then (keyWeight key : ℝ) else 0) =
      (uniformObservationWeight patch : ℝ)
  rightMarginal : ∀ patch : RightObservationPatch (G := G) (r := r) v,
    (∑ key : Key, if p₂ key = patch then (keyWeight key : ℝ) else 0) =
      (uniformObservationWeight patch : ℝ)

namespace LeftInterStagedSampler

instance instFintypeKey {u : G.U} (S : LeftInterStagedSampler (G := G) (r := r) u) :
    Fintype S.Key :=
  S.fintypeKey

/-- Forget a staged left inter key to the component-facing inter pair. -/
def toInterPair {u : G.U} (S : LeftInterStagedSampler (G := G) (r := r) u)
    (key : S.Key) : LeftInterPair (G := G) (r := r) u where
  p₁ := S.p₁ key
  p₂ := S.p₂ key
  span := S.span key
  left_le_span := S.left_le_span key
  right_le_span := S.right_le_span key
  span_eq_sup := S.span_eq_sup key

end LeftInterStagedSampler

namespace RightInterStagedSampler

instance instFintypeKey {v : G.V} (S : RightInterStagedSampler (G := G) (r := r) v) :
    Fintype S.Key :=
  S.fintypeKey

/-- Forget a staged right inter key to the component-facing inter pair. -/
def toInterPair {v : G.V} (S : RightInterStagedSampler (G := G) (r := r) v)
    (key : S.Key) : RightInterPair (G := G) (r := r) v where
  p₁ := S.p₁ key
  p₂ := S.p₂ key
  span := S.span key
  left_le_span := S.left_le_span key
  right_le_span := S.right_le_span key
  span_eq_sup := S.span_eq_sup key

end RightInterStagedSampler

/-- Push-forward of a staged left inter sampler to component-facing left inter pairs. -/
def leftInterPairWeightOfStagedSampler {u : G.U}
    (S : LeftInterStagedSampler (G := G) (r := r) u)
    (p : LeftInterPair (G := G) (r := r) u) : NNReal :=
  ∑ key : S.Key,
    if S.toInterPair key = p then
      S.keyWeight key
    else 0

/-- Push-forward of a staged right inter sampler to component-facing right inter pairs. -/
def rightInterPairWeightOfStagedSampler {v : G.V}
    (S : RightInterStagedSampler (G := G) (r := r) v)
    (p : RightInterPair (G := G) (r := r) v) : NNReal :=
  ∑ key : S.Key,
    if S.toInterPair key = p then
      S.keyWeight key
    else 0

theorem leftInterPairWeightOfStagedSampler_sum_eq_one
    {u : G.U} (S : LeftInterStagedSampler (G := G) (r := r) u) :
    (∑ p : LeftInterPair (G := G) (r := r) u,
        (leftInterPairWeightOfStagedSampler (G := G) (r := r) S p : ℝ)) = 1 := by
  classical
  unfold leftInterPairWeightOfStagedSampler
  simp_rw [NNReal.coe_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [← S.keyWeight_sum]
  apply Finset.sum_congr rfl
  intro key _hkey
  rw [Finset.sum_eq_single (S.toInterPair key)]
  · simp
  · intro p _hp hp
    have hneq : S.toInterPair key ≠ p := fun h => hp h.symm
    simp [hneq]
  · intro hmem
    simp at hmem

theorem rightInterPairWeightOfStagedSampler_sum_eq_one
    {v : G.V} (S : RightInterStagedSampler (G := G) (r := r) v) :
    (∑ p : RightInterPair (G := G) (r := r) v,
        (rightInterPairWeightOfStagedSampler (G := G) (r := r) S p : ℝ)) = 1 := by
  classical
  unfold rightInterPairWeightOfStagedSampler
  simp_rw [NNReal.coe_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [← S.keyWeight_sum]
  apply Finset.sum_congr rfl
  intro key _hkey
  rw [Finset.sum_eq_single (S.toInterPair key)]
  · simp
  · intro p _hp hp
    have hneq : S.toInterPair key ≠ p := fun h => hp h.symm
    simp [hneq]
  · intro hmem
    simp at hmem

theorem leftInterPairWeightOfStagedSampler_leftMarginal
    {u : G.U} (S : LeftInterStagedSampler (G := G) (r := r) u)
    (patch : LeftObservationPatch (G := G) (r := r) u) :
    (∑ p : LeftInterPair (G := G) (r := r) u,
        if p.p₁ = patch then
          (leftInterPairWeightOfStagedSampler (G := G) (r := r) S p : ℝ)
        else 0) =
      (uniformObservationWeight patch : ℝ) := by
  classical
  unfold leftInterPairWeightOfStagedSampler
  simp_rw [NNReal.coe_sum]
  simp_rw [coe_ite_nnreal, NNReal.coe_zero]
  calc
    (∑ p : LeftInterPair (G := G) (r := r) u,
        if p.p₁ = patch then
          ∑ key : S.Key, if S.toInterPair key = p then (S.keyWeight key : ℝ) else 0
        else 0)
        =
      ∑ p : LeftInterPair (G := G) (r := r) u,
        ∑ key : S.Key,
          if p.p₁ = patch then
            if S.toInterPair key = p then (S.keyWeight key : ℝ) else 0
          else 0 := by
        apply Finset.sum_congr rfl
        intro p _hp
        by_cases hp : p.p₁ = patch
        · simp [hp]
        · simp [hp]
    _ =
      ∑ key : S.Key,
        ∑ p : LeftInterPair (G := G) (r := r) u,
          if p.p₁ = patch then
            if S.toInterPair key = p then (S.keyWeight key : ℝ) else 0
          else 0 := by
        rw [Finset.sum_comm]
    _ =
      ∑ key : S.Key, if S.p₁ key = patch then (S.keyWeight key : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro key _hkey
        rw [Finset.sum_eq_single (S.toInterPair key)]
        · simp [LeftInterStagedSampler.toInterPair]
        · intro p _hp hp
          have hneq : S.toInterPair key ≠ p := fun h => hp h.symm
          simp [hneq]
        · intro hmem
          simp at hmem
    _ = (uniformObservationWeight patch : ℝ) := S.leftMarginal patch

theorem leftInterPairWeightOfStagedSampler_rightMarginal
    {u : G.U} (S : LeftInterStagedSampler (G := G) (r := r) u)
    (patch : LeftObservationPatch (G := G) (r := r) u) :
    (∑ p : LeftInterPair (G := G) (r := r) u,
        if p.p₂ = patch then
          (leftInterPairWeightOfStagedSampler (G := G) (r := r) S p : ℝ)
        else 0) =
      (uniformObservationWeight patch : ℝ) := by
  classical
  unfold leftInterPairWeightOfStagedSampler
  simp_rw [NNReal.coe_sum]
  simp_rw [coe_ite_nnreal, NNReal.coe_zero]
  calc
    (∑ p : LeftInterPair (G := G) (r := r) u,
        if p.p₂ = patch then
          ∑ key : S.Key, if S.toInterPair key = p then (S.keyWeight key : ℝ) else 0
        else 0)
        =
      ∑ p : LeftInterPair (G := G) (r := r) u,
        ∑ key : S.Key,
          if p.p₂ = patch then
            if S.toInterPair key = p then (S.keyWeight key : ℝ) else 0
          else 0 := by
        apply Finset.sum_congr rfl
        intro p _hp
        by_cases hp : p.p₂ = patch
        · simp [hp]
        · simp [hp]
    _ =
      ∑ key : S.Key,
        ∑ p : LeftInterPair (G := G) (r := r) u,
          if p.p₂ = patch then
            if S.toInterPair key = p then (S.keyWeight key : ℝ) else 0
          else 0 := by
        rw [Finset.sum_comm]
    _ =
      ∑ key : S.Key, if S.p₂ key = patch then (S.keyWeight key : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro key _hkey
        rw [Finset.sum_eq_single (S.toInterPair key)]
        · simp [LeftInterStagedSampler.toInterPair]
        · intro p _hp hp
          have hneq : S.toInterPair key ≠ p := fun h => hp h.symm
          simp [hneq]
        · intro hmem
          simp at hmem
    _ = (uniformObservationWeight patch : ℝ) := S.rightMarginal patch

theorem rightInterPairWeightOfStagedSampler_leftMarginal
    {v : G.V} (S : RightInterStagedSampler (G := G) (r := r) v)
    (patch : RightObservationPatch (G := G) (r := r) v) :
    (∑ p : RightInterPair (G := G) (r := r) v,
        if p.p₁ = patch then
          (rightInterPairWeightOfStagedSampler (G := G) (r := r) S p : ℝ)
        else 0) =
      (uniformObservationWeight patch : ℝ) := by
  classical
  unfold rightInterPairWeightOfStagedSampler
  simp_rw [NNReal.coe_sum]
  simp_rw [coe_ite_nnreal, NNReal.coe_zero]
  calc
    (∑ p : RightInterPair (G := G) (r := r) v,
        if p.p₁ = patch then
          ∑ key : S.Key, if S.toInterPair key = p then (S.keyWeight key : ℝ) else 0
        else 0)
        =
      ∑ p : RightInterPair (G := G) (r := r) v,
        ∑ key : S.Key,
          if p.p₁ = patch then
            if S.toInterPair key = p then (S.keyWeight key : ℝ) else 0
          else 0 := by
        apply Finset.sum_congr rfl
        intro p _hp
        by_cases hp : p.p₁ = patch
        · simp [hp]
        · simp [hp]
    _ =
      ∑ key : S.Key,
        ∑ p : RightInterPair (G := G) (r := r) v,
          if p.p₁ = patch then
            if S.toInterPair key = p then (S.keyWeight key : ℝ) else 0
          else 0 := by
        rw [Finset.sum_comm]
    _ =
      ∑ key : S.Key, if S.p₁ key = patch then (S.keyWeight key : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro key _hkey
        rw [Finset.sum_eq_single (S.toInterPair key)]
        · simp [RightInterStagedSampler.toInterPair]
        · intro p _hp hp
          have hneq : S.toInterPair key ≠ p := fun h => hp h.symm
          simp [hneq]
        · intro hmem
          simp at hmem
    _ = (uniformObservationWeight patch : ℝ) := S.leftMarginal patch

theorem rightInterPairWeightOfStagedSampler_rightMarginal
    {v : G.V} (S : RightInterStagedSampler (G := G) (r := r) v)
    (patch : RightObservationPatch (G := G) (r := r) v) :
    (∑ p : RightInterPair (G := G) (r := r) v,
        if p.p₂ = patch then
          (rightInterPairWeightOfStagedSampler (G := G) (r := r) S p : ℝ)
        else 0) =
      (uniformObservationWeight patch : ℝ) := by
  classical
  unfold rightInterPairWeightOfStagedSampler
  simp_rw [NNReal.coe_sum]
  simp_rw [coe_ite_nnreal, NNReal.coe_zero]
  calc
    (∑ p : RightInterPair (G := G) (r := r) v,
        if p.p₂ = patch then
          ∑ key : S.Key, if S.toInterPair key = p then (S.keyWeight key : ℝ) else 0
        else 0)
        =
      ∑ p : RightInterPair (G := G) (r := r) v,
        ∑ key : S.Key,
          if p.p₂ = patch then
            if S.toInterPair key = p then (S.keyWeight key : ℝ) else 0
          else 0 := by
        apply Finset.sum_congr rfl
        intro p _hp
        by_cases hp : p.p₂ = patch
        · simp [hp]
        · simp [hp]
    _ =
      ∑ key : S.Key,
        ∑ p : RightInterPair (G := G) (r := r) v,
          if p.p₂ = patch then
            if S.toInterPair key = p then (S.keyWeight key : ℝ) else 0
          else 0 := by
        rw [Finset.sum_comm]
    _ =
      ∑ key : S.Key, if S.p₂ key = patch then (S.keyWeight key : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro key _hkey
        rw [Finset.sum_eq_single (S.toInterPair key)]
        · simp [RightInterStagedSampler.toInterPair]
        · intro p _hp hp
          have hneq : S.toInterPair key ≠ p := fun h => hp h.symm
          simp [hneq]
        · intro hmem
          simp at hmem
    _ = (uniformObservationWeight patch : ℝ) := S.rightMarginal patch

theorem leftRepresentativePairSampler_pairWeight_sum_eq_one_of_stagedSampler
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (consistencyValue : ℝ)
    (rep : QuotientObservationDualRepresentative G.a r)
    (S : LeftInterStagedSampler (G := G) (r := r) u) :
    (∑ e : (leftRepresentativePairSampler u decoded consistencyValue rep
          (leftInterPairWeightOfStagedSampler (G := G) (r := r) S)).Pair,
        ((leftRepresentativePairSampler u decoded consistencyValue rep
          (leftInterPairWeightOfStagedSampler (G := G) (r := r) S)).pairWeight e : ℝ)) =
      1 := by
  rw [leftRepresentativePairSampler_pairWeight_sum]
  exact leftInterPairWeightOfStagedSampler_sum_eq_one (G := G) (r := r) S

theorem rightRepresentativePairSampler_pairWeight_sum_eq_one_of_stagedSampler
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (consistencyValue : ℝ)
    (rep : QuotientObservationDualRepresentative G.b r)
    (S : RightInterStagedSampler (G := G) (r := r) v) :
    (∑ e : (rightRepresentativePairSampler v decoded consistencyValue rep
          (rightInterPairWeightOfStagedSampler (G := G) (r := r) S)).Pair,
        ((rightRepresentativePairSampler v decoded consistencyValue rep
          (rightInterPairWeightOfStagedSampler (G := G) (r := r) S)).pairWeight e : ℝ)) =
      1 := by
  rw [rightRepresentativePairSampler_pairWeight_sum]
  exact rightInterPairWeightOfStagedSampler_sum_eq_one (G := G) (r := r) S

theorem leftRepresentativePairSampler_leftCoherenceMiss_eq_of_stagedSampler
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (consistencyValue : ℝ)
    (rep : QuotientObservationDualRepresentative G.a r)
    (S : LeftInterStagedSampler (G := G) (r := r) u) :
    (leftRepresentativePairSampler u decoded consistencyValue rep
        (leftInterPairWeightOfStagedSampler (G := G) (r := r) S)).leftCoherenceMiss =
      (leftVertexObservation (G := G) (r := r) u decoded consistencyValue
        ).representativeCoherenceMiss rep := by
  exact leftRepresentativePairSampler_leftCoherenceMiss_eq_representativeCoherenceMiss_of_marginal
    (G := G) (r := r) u decoded consistencyValue rep
    (leftInterPairWeightOfStagedSampler (G := G) (r := r) S)
    (leftInterPairWeightOfStagedSampler_leftMarginal (G := G) (r := r) S)

theorem leftRepresentativePairSampler_rightCoherenceMiss_eq_of_stagedSampler
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (consistencyValue : ℝ)
    (rep : QuotientObservationDualRepresentative G.a r)
    (S : LeftInterStagedSampler (G := G) (r := r) u) :
    (leftRepresentativePairSampler u decoded consistencyValue rep
        (leftInterPairWeightOfStagedSampler (G := G) (r := r) S)).rightCoherenceMiss =
      (leftVertexObservation (G := G) (r := r) u decoded consistencyValue
        ).representativeCoherenceMiss rep := by
  exact leftRepresentativePairSampler_rightCoherenceMiss_eq_representativeCoherenceMiss_of_marginal
    (G := G) (r := r) u decoded consistencyValue rep
    (leftInterPairWeightOfStagedSampler (G := G) (r := r) S)
    (leftInterPairWeightOfStagedSampler_rightMarginal (G := G) (r := r) S)

theorem rightRepresentativePairSampler_leftCoherenceMiss_eq_of_stagedSampler
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (consistencyValue : ℝ)
    (rep : QuotientObservationDualRepresentative G.b r)
    (S : RightInterStagedSampler (G := G) (r := r) v) :
    (rightRepresentativePairSampler v decoded consistencyValue rep
        (rightInterPairWeightOfStagedSampler (G := G) (r := r) S)).leftCoherenceMiss =
      (rightVertexObservation (G := G) (r := r) v decoded consistencyValue
        ).representativeCoherenceMiss rep := by
  exact rightRepresentativePairSampler_leftCoherenceMiss_eq_representativeCoherenceMiss_of_marginal
    (G := G) (r := r) v decoded consistencyValue rep
    (rightInterPairWeightOfStagedSampler (G := G) (r := r) S)
    (rightInterPairWeightOfStagedSampler_leftMarginal (G := G) (r := r) S)

theorem rightRepresentativePairSampler_rightCoherenceMiss_eq_of_stagedSampler
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (consistencyValue : ℝ)
    (rep : QuotientObservationDualRepresentative G.b r)
    (S : RightInterStagedSampler (G := G) (r := r) v) :
    (rightRepresentativePairSampler v decoded consistencyValue rep
        (rightInterPairWeightOfStagedSampler (G := G) (r := r) S)).rightCoherenceMiss =
      (rightVertexObservation (G := G) (r := r) v decoded consistencyValue
        ).representativeCoherenceMiss rep := by
  exact rightRepresentativePairSampler_rightCoherenceMiss_eq_representativeCoherenceMiss_of_marginal
    (G := G) (r := r) v decoded consistencyValue rep
    (rightInterPairWeightOfStagedSampler (G := G) (r := r) S)
    (rightInterPairWeightOfStagedSampler_rightMarginal (G := G) (r := r) S)

/-- Vertex-averaged left inter base weight from staged per-vertex inter samplers. -/
def leftInterBasePairWeightOfStagedSampler
    (S : ∀ u : G.U, LeftInterStagedSampler (G := G) (r := r) u)
    (e : Σ u : G.U, LeftInterPair (G := G) (r := r) u) : NNReal :=
  leftInterBasePairWeight (G := G) (r := r)
    (fun u => leftInterPairWeightOfStagedSampler (G := G) (r := r) (S u)) e

/-- Vertex-averaged right inter base weight from staged per-vertex inter samplers. -/
def rightInterBasePairWeightOfStagedSampler
    (S : ∀ v : G.V, RightInterStagedSampler (G := G) (r := r) v)
    (e : Σ v : G.V, RightInterPair (G := G) (r := r) v) : NNReal :=
  rightInterBasePairWeight (G := G) (r := r)
    (fun v => rightInterPairWeightOfStagedSampler (G := G) (r := r) (S v)) e

theorem leftInterBasePairWeightOfStagedSampler_sum_eq_one
    [Nonempty G.U]
    (S : ∀ u : G.U, LeftInterStagedSampler (G := G) (r := r) u) :
    (∑ e : (Σ u : G.U, LeftInterPair (G := G) (r := r) u),
        (leftInterBasePairWeightOfStagedSampler (G := G) (r := r) S e : ℝ)) = 1 := by
  unfold leftInterBasePairWeightOfStagedSampler
  exact leftInterBasePairWeight_sum_eq_one (G := G) (r := r)
    (fun u => leftInterPairWeightOfStagedSampler (G := G) (r := r) (S u))
    (fun u => leftInterPairWeightOfStagedSampler_sum_eq_one (G := G) (r := r) (S u))

theorem rightInterBasePairWeightOfStagedSampler_sum_eq_one
    [Nonempty G.V]
    (S : ∀ v : G.V, RightInterStagedSampler (G := G) (r := r) v) :
    (∑ e : (Σ v : G.V, RightInterPair (G := G) (r := r) v),
        (rightInterBasePairWeightOfStagedSampler (G := G) (r := r) S e : ℝ)) = 1 := by
  unfold rightInterBasePairWeightOfStagedSampler
  exact rightInterBasePairWeight_sum_eq_one (G := G) (r := r)
    (fun v => rightInterPairWeightOfStagedSampler (G := G) (r := r) (S v))
    (fun v => rightInterPairWeightOfStagedSampler_sum_eq_one (G := G) (r := r) (S v))

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
