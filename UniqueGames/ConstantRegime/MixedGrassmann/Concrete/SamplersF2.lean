import UniqueGames.ConstantRegime.CompressedQary.AffineProjection.QuotientVertexObservation
import UniqueGames.ConstantRegime.CompressedQary.Quotient.RepresentativeAggregationBaseF2
import UniqueGames.GrassmannAgreement.Concrete.F2Geometry

/-!
# Concrete binary mixed-Grassmann vertex samplers

This file starts the concrete sampler layer for the binary mixed-Grassmann route.

The canonical observation sources are the already-existing quotient-edge vertex observations
`AffineProjectionQuotientEdge.leftVertexObservation` and
`AffineProjectionQuotientEdge.rightVertexObservation`.  The definitions below expose the
dual-image key and local Grassmann functional for those observation fibers, define concrete
inter/fiber pair types, and build `RepresentativePairSampler`s from the inter-pair types.

The inter-pair weight is deliberately a parameter of the sampler constructor.  The exact staged
Grassmann/off-diagonal distribution and its endpoint marginal identities should instantiate that
parameter later, without changing these concrete pair types.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators
-- Decidability that instance resolution cannot supply (`def`-wrapped predicates, `match`
-- scrutinees, subtypes cut out by equations).  `open scoped Classical` supplies
-- `Classical.propDecidable` at *low* priority (real instances still win) and, being an `open`,
-- it does not escape this file.
open scoped Classical

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannConcreteSamplers : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannConcreteSamplers : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge
open Boolean

variable {D r : ℕ} {G : AffineProjectionOuter 2 D}

/-- The canonical left observation fiber at an outer left vertex. -/
abbrev LeftObservationPatch (u : G.U) :=
  {e : AffineProjectionQuotientEdge G r // e.u = u}

/-- The canonical right observation fiber at an outer right vertex. -/
abbrev RightObservationPatch (v : G.V) :=
  {e : AffineProjectionQuotientEdge G r // G.edgeVertex e.u e.k = v}

/-- Dual-image Grassmann key of a left observation patch. -/
def leftObsDualImage (u : G.U) (p : LeftObservationPatch (G := G) (r := r) u) :
    GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 G.a)) r :=
  (p.1.leftPatch).dualImageF2

/-- Dual-image Grassmann key of a right observation patch. -/
def rightObsDualImage (v : G.V) (p : RightObservationPatch (G := G) (r := r) v) :
    GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 G.b)) r :=
  (p.1.rightPatch).dualImageF2

/-- Local Grassmann functional represented by a decoded left observation patch. -/
def leftObsFunctional
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (p : LeftObservationPatch (G := G) (r := r) u) :
    GrassmannAgreement.GrassmannFunctional F2
      (Module.Dual F2 (AffineLabelSpace 2 G.a)) (leftObsDualImage u p) :=
  (p.1.leftPatch).observationFunctionalF2 (decoded p)

/-- Local Grassmann functional represented by a decoded right observation patch. -/
def rightObsFunctional
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (p : RightObservationPatch (G := G) (r := r) v) :
    GrassmannAgreement.GrassmannFunctional F2
      (Module.Dual F2 (AffineLabelSpace 2 G.b)) (rightObsDualImage v p) :=
  (p.1.rightPatch).observationFunctionalF2 (decoded p)

/-- Two left observation patches with the same dual-image key. -/
structure LeftFiberPair (u : G.U) where
  p₁ : LeftObservationPatch (G := G) (r := r) u
  p₂ : LeftObservationPatch (G := G) (r := r) u
  sameDual : leftObsDualImage u p₁ = leftObsDualImage u p₂

/-- Two right observation patches with the same dual-image key. -/
structure RightFiberPair (v : G.V) where
  p₁ : RightObservationPatch (G := G) (r := r) v
  p₂ : RightObservationPatch (G := G) (r := r) v
  sameDual : rightObsDualImage v p₁ = rightObsDualImage v p₂

/-- A left dual image that is actually observed at vertex `u`. -/
structure LeftDualFiber (u : G.U) where
  W :
    GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 G.a)) r
  nonemptyFiber :
    Nonempty {p : LeftObservationPatch (G := G) (r := r) u // leftObsDualImage u p = W}

/-- A right dual image that is actually observed at vertex `v`. -/
structure RightDualFiber (v : G.V) where
  W :
    GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 G.b)) r
  nonemptyFiber :
    Nonempty {p : RightObservationPatch (G := G) (r := r) v // rightObsDualImage v p = W}

/--
Dual-first left fiber pair.  This is the staged-sampling shape intended for the canonical
same-dual fiber distribution: choose an observed dual image, then choose two concrete patches in
that fiber.
-/
structure LeftFiberPairByDual (u : G.U) where
  W : LeftDualFiber (G := G) (r := r) u
  p₁ : {p : LeftObservationPatch (G := G) (r := r) u // leftObsDualImage u p = W.W}
  p₂ : {p : LeftObservationPatch (G := G) (r := r) u // leftObsDualImage u p = W.W}

/--
Dual-first right fiber pair.  This is the staged-sampling shape intended for the canonical
same-dual fiber distribution: choose an observed dual image, then choose two concrete patches in
that fiber.
-/
structure RightFiberPairByDual (v : G.V) where
  W : RightDualFiber (G := G) (r := r) v
  p₁ : {p : RightObservationPatch (G := G) (r := r) v // rightObsDualImage v p = W.W}
  p₂ : {p : RightObservationPatch (G := G) (r := r) v // rightObsDualImage v p = W.W}

/-- Forget the explicit sampled dual image from a left dual-first fiber pair. -/
def LeftFiberPairByDual.toFiberPair {u : G.U}
    (p : LeftFiberPairByDual (G := G) (r := r) u) :
    LeftFiberPair (G := G) (r := r) u where
  p₁ := p.p₁.1
  p₂ := p.p₂.1
  sameDual := p.p₁.2.trans p.p₂.2.symm

/-- Forget the explicit sampled dual image from a right dual-first fiber pair. -/
def RightFiberPairByDual.toFiberPair {v : G.V}
    (p : RightFiberPairByDual (G := G) (r := r) v) :
    RightFiberPair (G := G) (r := r) v where
  p₁ := p.p₁.1
  p₂ := p.p₂.1
  sameDual := p.p₁.2.trans p.p₂.2.symm

/-- Agreement of decoded left functionals in a same-dual-image fiber. -/
def leftFiberPairAgree
    {u : G.U}
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (p : LeftFiberPair (G := G) (r := r) u) : Prop :=
  GrassmannAgreement.GrassmannFunctional.AgreeOnInf
    (leftObsFunctional u decoded p.p₁)
    (leftObsFunctional u decoded p.p₂)

/-- Agreement of decoded right functionals in a same-dual-image fiber. -/
def rightFiberPairAgree
    {v : G.V}
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (p : RightFiberPair (G := G) (r := r) v) : Prop :=
  GrassmannAgreement.GrassmannFunctional.AgreeOnInf
    (rightObsFunctional v decoded p.p₁)
    (rightObsFunctional v decoded p.p₂)

/-- Agreement mass of a concrete left same-dual fiber sampler. -/
def leftFiberPairAgreement
    {u : G.U}
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (pairWeight : LeftFiberPair (G := G) (r := r) u → NNReal)
    [Fintype (LeftFiberPair (G := G) (r := r) u)] : ℝ := by
  classical
  exact CompatibleEdgeMass.weightedMass pairWeight (leftFiberPairAgree decoded)

/-- Agreement mass of a concrete right same-dual fiber sampler. -/
def rightFiberPairAgreement
    {v : G.V}
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (pairWeight : RightFiberPair (G := G) (r := r) v → NNReal)
    [Fintype (RightFiberPair (G := G) (r := r) v)] : ℝ := by
  classical
  exact CompatibleEdgeMass.weightedMass pairWeight (rightFiberPairAgree decoded)

/-- Agreement mass of a concrete left dual-first same-dual fiber sampler. -/
def leftFiberPairByDualAgreement
    {u : G.U}
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (pairWeight : LeftFiberPairByDual (G := G) (r := r) u → NNReal)
    [Fintype (LeftFiberPairByDual (G := G) (r := r) u)] : ℝ := by
  classical
  exact CompatibleEdgeMass.weightedMass pairWeight
    (fun p => leftFiberPairAgree decoded p.toFiberPair)

/-- Agreement mass of a concrete right dual-first same-dual fiber sampler. -/
def rightFiberPairByDualAgreement
    {v : G.V}
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (pairWeight : RightFiberPairByDual (G := G) (r := r) v → NNReal)
    [Fintype (RightFiberPairByDual (G := G) (r := r) v)] : ℝ := by
  classical
  exact CompatibleEdgeMass.weightedMass pairWeight
    (fun p => rightFiberPairAgree decoded p.toFiberPair)

/--
Concrete left inter pair: two left observation patches whose dual images span an
`(r + 1)`-dimensional Grassmann subspace.
-/
structure LeftInterPair (u : G.U) where
  p₁ : LeftObservationPatch (G := G) (r := r) u
  p₂ : LeftObservationPatch (G := G) (r := r) u
  span :
    GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 G.a)) (r + 1)
  left_le_span :
    GrassmannAgreement.GrassmannContains F2
      (Module.Dual F2 (AffineLabelSpace 2 G.a)) (leftObsDualImage u p₁) span
  right_le_span :
    GrassmannAgreement.GrassmannContains F2
      (Module.Dual F2 (AffineLabelSpace 2 G.a)) (leftObsDualImage u p₂) span
  span_eq_sup :
    ((leftObsDualImage u p₁ :
        Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.a))) ⊔
      (leftObsDualImage u p₂ :
        Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.a)))) =
      (span : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.a)))

/--
Concrete right inter pair: two right observation patches whose dual images span an
`(r + 1)`-dimensional Grassmann subspace.
-/
structure RightInterPair (v : G.V) where
  p₁ : RightObservationPatch (G := G) (r := r) v
  p₂ : RightObservationPatch (G := G) (r := r) v
  span :
    GrassmannAgreement.GrassmannSubspace F2
      (Module.Dual F2 (AffineLabelSpace 2 G.b)) (r + 1)
  left_le_span :
    GrassmannAgreement.GrassmannContains F2
      (Module.Dual F2 (AffineLabelSpace 2 G.b)) (rightObsDualImage v p₁) span
  right_le_span :
    GrassmannAgreement.GrassmannContains F2
      (Module.Dual F2 (AffineLabelSpace 2 G.b)) (rightObsDualImage v p₂) span
  span_eq_sup :
    ((rightObsDualImage v p₁ :
        Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.b))) ⊔
      (rightObsDualImage v p₂ :
        Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.b)))) =
      (span : Submodule F2 (Module.Dual F2 (AffineLabelSpace 2 G.b)))

/-- Concrete inter agreement of the decoded left endpoint functionals. -/
def leftInterPairAgree
    {u : G.U}
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (p : LeftInterPair (G := G) (r := r) u) : Prop :=
  GrassmannAgreement.GrassmannFunctional.AgreeOnInf
    (leftObsFunctional u decoded p.p₁)
    (leftObsFunctional u decoded p.p₂)

/-- Concrete inter agreement of the decoded right endpoint functionals. -/
def rightInterPairAgree
    {v : G.V}
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (p : RightInterPair (G := G) (r := r) v) : Prop :=
  GrassmannAgreement.GrassmannFunctional.AgreeOnInf
    (rightObsFunctional v decoded p.p₁)
    (rightObsFunctional v decoded p.p₂)

/-- Agreement mass of a concrete left inter-dual-image sampler. -/
def leftInterPairAgreement
    {u : G.U}
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (pairWeight : LeftInterPair (G := G) (r := r) u → NNReal)
    [Fintype (LeftInterPair (G := G) (r := r) u)] : ℝ := by
  classical
  exact CompatibleEdgeMass.weightedMass pairWeight (leftInterPairAgree decoded)

/-- Agreement mass of a concrete right inter-dual-image sampler. -/
def rightInterPairAgreement
    {v : G.V}
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (pairWeight : RightInterPair (G := G) (r := r) v → NNReal)
    [Fintype (RightInterPair (G := G) (r := r) v)] : ℝ := by
  classical
  exact CompatibleEdgeMass.weightedMass pairWeight (rightInterPairAgree decoded)

/-- Representative inter agreement on a left inter pair. -/
def leftInterPairRepresentativeAgree
    {u : G.U}
    (rep : QuotientObservationDualRepresentative G.a r)
    (p : LeftInterPair (G := G) (r := r) u) : Prop :=
  GrassmannAgreement.GrassmannFunctional.AgreeOnInf
    (rep (leftObsDualImage u p.p₁))
    (rep (leftObsDualImage u p.p₂))

/-- Representative inter agreement on a right inter pair. -/
def rightInterPairRepresentativeAgree
    {v : G.V}
    (rep : QuotientObservationDualRepresentative G.b r)
    (p : RightInterPair (G := G) (r := r) v) : Prop :=
  GrassmannAgreement.GrassmannFunctional.AgreeOnInf
    (rep (rightObsDualImage v p.p₁))
    (rep (rightObsDualImage v p.p₂))

theorem leftInterPair_coherent_endpoints_and_agree_imply_repAgree
    {u : G.U}
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative G.a r)
    (p : LeftInterPair (G := G) (r := r) u)
    (h₁ : leftObsFunctional u decoded p.p₁ = rep (leftObsDualImage u p.p₁))
    (h₂ : leftObsFunctional u decoded p.p₂ = rep (leftObsDualImage u p.p₂))
    (hagree : leftInterPairAgree decoded p) :
    leftInterPairRepresentativeAgree rep p := by
  unfold leftInterPairRepresentativeAgree leftInterPairAgree at *
  rw [← h₁, ← h₂]
  exact hagree

theorem rightInterPair_coherent_endpoints_and_agree_imply_repAgree
    {v : G.V}
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (rep : QuotientObservationDualRepresentative G.b r)
    (p : RightInterPair (G := G) (r := r) v)
    (h₁ : rightObsFunctional v decoded p.p₁ = rep (rightObsDualImage v p.p₁))
    (h₂ : rightObsFunctional v decoded p.p₂ = rep (rightObsDualImage v p.p₂))
    (hagree : rightInterPairAgree decoded p) :
    rightInterPairRepresentativeAgree rep p := by
  unfold rightInterPairRepresentativeAgree rightInterPairAgree at *
  rw [← h₁, ← h₂]
  exact hagree

/--
Representative sampler attached to a concrete left inter-pair type.

The pair weight is supplied by the caller; later files should instantiate it with the staged
Grassmann/off-diagonal distribution and prove the endpoint marginal identities.
-/
def leftRepresentativePairSampler
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (consistencyValue : ℝ)
    (rep : QuotientObservationDualRepresentative G.a r)
    (pairWeight : LeftInterPair (G := G) (r := r) u → NNReal)
    [Fintype (LeftInterPair (G := G) (r := r) u)] :
    RepresentativePairSampler
      (leftVertexObservation (G := G) (r := r) u decoded consistencyValue) rep where
  Pair := LeftInterPair (G := G) (r := r) u
  fintypePair := by infer_instance
  pairWeight := pairWeight
  leftPatch := fun p => p.p₁
  rightPatch := fun p => p.p₂
  interAgree := leftInterPairAgree decoded
  representativeAgree := leftInterPairRepresentativeAgree rep
  point := by
    intro p h₁ h₂ hagree
    exact leftInterPair_coherent_endpoints_and_agree_imply_repAgree decoded rep p h₁ h₂ hagree

/--
Representative sampler attached to a concrete right inter-pair type.

The pair weight is supplied by the caller; later files should instantiate it with the staged
Grassmann/off-diagonal distribution and prove the endpoint marginal identities.
-/
def rightRepresentativePairSampler
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (consistencyValue : ℝ)
    (rep : QuotientObservationDualRepresentative G.b r)
    (pairWeight : RightInterPair (G := G) (r := r) v → NNReal)
    [Fintype (RightInterPair (G := G) (r := r) v)] :
    RepresentativePairSampler
      (rightVertexObservation (G := G) (r := r) v decoded consistencyValue) rep where
  Pair := RightInterPair (G := G) (r := r) v
  fintypePair := by infer_instance
  pairWeight := pairWeight
  leftPatch := fun p => p.p₁
  rightPatch := fun p => p.p₂
  interAgree := rightInterPairAgree decoded
  representativeAgree := rightInterPairRepresentativeAgree rep
  point := by
    intro p h₁ h₂ hagree
    exact rightInterPair_coherent_endpoints_and_agree_imply_repAgree decoded rep p h₁ h₂ hagree

@[simp]
theorem leftRepresentativePairSampler_pairWeight_sum
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (consistencyValue : ℝ)
    (rep : QuotientObservationDualRepresentative G.a r)
    (pairWeight : LeftInterPair (G := G) (r := r) u → NNReal)
    [Fintype (LeftInterPair (G := G) (r := r) u)] :
    (∑ e : (leftRepresentativePairSampler u decoded consistencyValue rep pairWeight).Pair,
        (((leftRepresentativePairSampler u decoded consistencyValue rep pairWeight).pairWeight e) :
          ℝ)) =
      ∑ e : LeftInterPair (G := G) (r := r) u, (pairWeight e : ℝ) := by
  rfl

@[simp]
theorem rightRepresentativePairSampler_pairWeight_sum
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (consistencyValue : ℝ)
    (rep : QuotientObservationDualRepresentative G.b r)
    (pairWeight : RightInterPair (G := G) (r := r) v → NNReal)
    [Fintype (RightInterPair (G := G) (r := r) v)] :
    (∑ e : (rightRepresentativePairSampler v decoded consistencyValue rep pairWeight).Pair,
        (((rightRepresentativePairSampler v decoded consistencyValue rep pairWeight).pairWeight e) :
          ℝ)) =
      ∑ e : RightInterPair (G := G) (r := r) v, (pairWeight e : ℝ) := by
  rfl

@[simp]
theorem leftRepresentativePairSampler_leftCoherenceMiss_eq
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (consistencyValue : ℝ)
    (rep : QuotientObservationDualRepresentative G.a r)
    (pairWeight : LeftInterPair (G := G) (r := r) u → NNReal)
    [Fintype (LeftInterPair (G := G) (r := r) u)] :
    (leftRepresentativePairSampler u decoded consistencyValue rep pairWeight).leftCoherenceMiss =
      CompatibleEdgeMass.weightedMass pairWeight
        (fun e =>
          ¬ (leftVertexObservation (G := G) (r := r) u decoded consistencyValue).RepresentativeCoherent
              rep e.p₁) := by
  rfl

@[simp]
theorem leftRepresentativePairSampler_rightCoherenceMiss_eq
    (u : G.U)
    (decoded : LeftObservationPatch (G := G) (r := r) u → SmallLabelSpace 2 r)
    (consistencyValue : ℝ)
    (rep : QuotientObservationDualRepresentative G.a r)
    (pairWeight : LeftInterPair (G := G) (r := r) u → NNReal)
    [Fintype (LeftInterPair (G := G) (r := r) u)] :
    (leftRepresentativePairSampler u decoded consistencyValue rep pairWeight).rightCoherenceMiss =
      CompatibleEdgeMass.weightedMass pairWeight
        (fun e =>
          ¬ (leftVertexObservation (G := G) (r := r) u decoded consistencyValue).RepresentativeCoherent
              rep e.p₂) := by
  rfl

@[simp]
theorem rightRepresentativePairSampler_leftCoherenceMiss_eq
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (consistencyValue : ℝ)
    (rep : QuotientObservationDualRepresentative G.b r)
    (pairWeight : RightInterPair (G := G) (r := r) v → NNReal)
    [Fintype (RightInterPair (G := G) (r := r) v)] :
    (rightRepresentativePairSampler v decoded consistencyValue rep pairWeight).leftCoherenceMiss =
      CompatibleEdgeMass.weightedMass pairWeight
        (fun e =>
          ¬ (rightVertexObservation (G := G) (r := r) v decoded consistencyValue).RepresentativeCoherent
              rep e.p₁) := by
  rfl

@[simp]
theorem rightRepresentativePairSampler_rightCoherenceMiss_eq
    (v : G.V)
    (decoded : RightObservationPatch (G := G) (r := r) v → SmallLabelSpace 2 r)
    (consistencyValue : ℝ)
    (rep : QuotientObservationDualRepresentative G.b r)
    (pairWeight : RightInterPair (G := G) (r := r) v → NNReal)
    [Fintype (RightInterPair (G := G) (r := r) v)] :
    (rightRepresentativePairSampler v decoded consistencyValue rep pairWeight).rightCoherenceMiss =
      CompatibleEdgeMass.weightedMass pairWeight
        (fun e =>
          ¬ (rightVertexObservation (G := G) (r := r) v decoded consistencyValue).RepresentativeCoherent
              rep e.p₂) := by
  rfl

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
