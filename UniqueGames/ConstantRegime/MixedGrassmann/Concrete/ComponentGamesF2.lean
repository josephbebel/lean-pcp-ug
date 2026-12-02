import UniqueGames.ConstantRegime.MixedGrassmann.Concrete.SamplersF2
import UniqueGames.ConstantRegime.MixedGrassmann.NativeUG
import UniqueGames.ConstantRegime.MixedGrassmann.SubsampledEdgeF2
import UniqueGames.ConstantRegime.CompressedQary.Canonical.Query
import UniqueGames.ConstantRegime.CompressedQary.Core.SmallQueryNoise

/-!
# Concrete binary mixed-Grassmann component edge surfaces

This file defines the concrete native vertex and sampled consistency-edge
surfaces.  The base inter/fiber edge families are the actual observation
fibers from `AffineProjectionQuotientEdge.leftVertexObservation` and
`AffineProjectionQuotientEdge.rightVertexObservation`; the final staged Grassmann weights remain
parameters, so later files can instantiate the exact off-diagonal/fiber distributions and prove
their marginals without changing the native edge types.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

local instance instFactNatPrimeTwo_mixedGrassmannConcreteComponentGames :
    Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

local instance instNeZeroTwo_mixedGrassmannConcreteComponentGames : NeZero 2 :=
  ⟨by decide⟩

namespace AffineProjectionQuotientEdge

variable {D r R : ℕ} {G : AffineProjectionOuter 2 D}

/-- Native mixed-Grassmann patch vertices before adding a canonical local query. -/
inductive NativeMixedGrassmannPatchVertex (G : AffineProjectionOuter 2 D) (r : ℕ) where
  | left : (Σ u : G.U, LeftObservationPatch (G := G) (r := r) u) →
      NativeMixedGrassmannPatchVertex G r
  | right : (Σ v : G.V, RightObservationPatch (G := G) (r := r) v) →
      NativeMixedGrassmannPatchVertex G r

namespace NativeMixedGrassmannPatchVertex

/-- Product/sum representation of native patch vertices. -/
def equivSum :
    NativeMixedGrassmannPatchVertex G r ≃
      Sum
        (Σ u : G.U, LeftObservationPatch (G := G) (r := r) u)
        (Σ v : G.V, RightObservationPatch (G := G) (r := r) v) where
  toFun
    | left p => Sum.inl p
    | right p => Sum.inr p
  invFun
    | Sum.inl p => left p
    | Sum.inr p => right p
  left_inv x := by
    cases x <;> rfl
  right_inv x := by
    cases x <;> rfl

instance instFintype : Fintype (NativeMixedGrassmannPatchVertex G r) := by
  classical
  exact Fintype.ofEquiv _ (equivSum (G := G) (r := r)).symm

end NativeMixedGrassmannPatchVertex

/-- Native mixed-Grassmann vertices: a concrete patch vertex plus a canonical local query. -/
abbrev NativeMixedGrassmannVertex (G : AffineProjectionOuter 2 D) (r : ℕ) :=
  NativeMixedGrassmannPatchVertex G r × SmallQuery.CanonQuery 2 r

/-- Binary native mixed-Grassmann labels. -/
abbrev NativeMixedGrassmannLabel :=
  LongCodeValue 2

/-- Left patch vertex constructor. -/
def nativeLeftPatchVertex {u : G.U}
    (p : LeftObservationPatch (G := G) (r := r) u) :
    NativeMixedGrassmannPatchVertex G r :=
  NativeMixedGrassmannPatchVertex.left ⟨u, p⟩

/-- Right patch vertex constructor. -/
def nativeRightPatchVertex {v : G.V}
    (p : RightObservationPatch (G := G) (r := r) v) :
    NativeMixedGrassmannPatchVertex G r :=
  NativeMixedGrassmannPatchVertex.right ⟨v, p⟩

/-- Concrete left consistency base edge, split into inter and same-fiber cases. -/
inductive LeftConsistencyBaseEdge (G : AffineProjectionOuter 2 D) (r : ℕ) where
  | inter : (Σ u : G.U, LeftInterPair (G := G) (r := r) u) →
      LeftConsistencyBaseEdge G r
  | fiber : (Σ u : G.U, LeftFiberPair (G := G) (r := r) u) →
      LeftConsistencyBaseEdge G r

/-- Concrete right consistency base edge, split into inter and same-fiber cases. -/
inductive RightConsistencyBaseEdge (G : AffineProjectionOuter 2 D) (r : ℕ) where
  | inter : (Σ v : G.V, RightInterPair (G := G) (r := r) v) →
      RightConsistencyBaseEdge G r
  | fiber : (Σ v : G.V, RightFiberPair (G := G) (r := r) v) →
      RightConsistencyBaseEdge G r

namespace LeftConsistencyBaseEdge

/-- Product/sum representation of left base consistency edges. -/
def equivSum :
    LeftConsistencyBaseEdge G r ≃
      Sum
        (Σ u : G.U, LeftInterPair (G := G) (r := r) u)
        (Σ u : G.U, LeftFiberPair (G := G) (r := r) u) where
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
    [∀ u : G.U, Fintype (LeftInterPair (G := G) (r := r) u)]
    [∀ u : G.U, Fintype (LeftFiberPair (G := G) (r := r) u)] :
    Fintype (LeftConsistencyBaseEdge G r) := by
  classical
  exact Fintype.ofEquiv _ (equivSum (G := G) (r := r)).symm

/-- Source patch of a left inter/fiber base edge. -/
def srcPatch (e : LeftConsistencyBaseEdge G r) :
    Σ u : G.U, LeftObservationPatch (G := G) (r := r) u :=
  match e with
  | inter e => ⟨e.1, e.2.p₁⟩
  | fiber e => ⟨e.1, e.2.p₁⟩

/-- Target patch of a left inter/fiber base edge. -/
def tgtPatch (e : LeftConsistencyBaseEdge G r) :
    Σ u : G.U, LeftObservationPatch (G := G) (r := r) u :=
  match e with
  | inter e => ⟨e.1, e.2.p₂⟩
  | fiber e => ⟨e.1, e.2.p₂⟩

end LeftConsistencyBaseEdge

namespace RightConsistencyBaseEdge

/-- Product/sum representation of right base consistency edges. -/
def equivSum :
    RightConsistencyBaseEdge G r ≃
      Sum
        (Σ v : G.V, RightInterPair (G := G) (r := r) v)
        (Σ v : G.V, RightFiberPair (G := G) (r := r) v) where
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
    [∀ v : G.V, Fintype (RightInterPair (G := G) (r := r) v)]
    [∀ v : G.V, Fintype (RightFiberPair (G := G) (r := r) v)] :
    Fintype (RightConsistencyBaseEdge G r) := by
  classical
  exact Fintype.ofEquiv _ (equivSum (G := G) (r := r)).symm

/-- Source patch of a right inter/fiber base edge. -/
def srcPatch (e : RightConsistencyBaseEdge G r) :
    Σ v : G.V, RightObservationPatch (G := G) (r := r) v :=
  match e with
  | inter e => ⟨e.1, e.2.p₁⟩
  | fiber e => ⟨e.1, e.2.p₁⟩

/-- Target patch of a right inter/fiber base edge. -/
def tgtPatch (e : RightConsistencyBaseEdge G r) :
    Σ v : G.V, RightObservationPatch (G := G) (r := r) v :=
  match e with
  | inter e => ⟨e.1, e.2.p₂⟩
  | fiber e => ⟨e.1, e.2.p₂⟩

end RightConsistencyBaseEdge

/-- Left base distribution obtained by mixing concrete inter and fiber base distributions. -/
def leftConsistencyBaseWeight
    (αLi αLf : NNReal)
    (interWeight : (Σ u : G.U, LeftInterPair (G := G) (r := r) u) → NNReal)
    (fiberWeight : (Σ u : G.U, LeftFiberPair (G := G) (r := r) u) → NNReal) :
    LeftConsistencyBaseEdge G r → NNReal
  | LeftConsistencyBaseEdge.inter e => αLi * interWeight e
  | LeftConsistencyBaseEdge.fiber e => αLf * fiberWeight e

/-- Right base distribution obtained by mixing concrete inter and fiber base distributions. -/
def rightConsistencyBaseWeight
    (αRi αRf : NNReal)
    (interWeight : (Σ v : G.V, RightInterPair (G := G) (r := r) v) → NNReal)
    (fiberWeight : (Σ v : G.V, RightFiberPair (G := G) (r := r) v) → NNReal) :
    RightConsistencyBaseEdge G r → NNReal
  | RightConsistencyBaseEdge.inter e => αRi * interWeight e
  | RightConsistencyBaseEdge.fiber e => αRf * fiberWeight e

theorem leftConsistencyBaseWeight_sum_eq_inter_fiber_mix
    [∀ u : G.U, Fintype (LeftInterPair (G := G) (r := r) u)]
    [∀ u : G.U, Fintype (LeftFiberPair (G := G) (r := r) u)]
    (αLi αLf : NNReal)
    (interWeight : (Σ u : G.U, LeftInterPair (G := G) (r := r) u) → NNReal)
    (fiberWeight : (Σ u : G.U, LeftFiberPair (G := G) (r := r) u) → NNReal) :
    (∑ e : LeftConsistencyBaseEdge G r,
        (leftConsistencyBaseWeight (G := G) (r := r) αLi αLf interWeight fiberWeight e :
          ℝ)) =
      (αLi : ℝ) * ∑ e : (Σ u : G.U, LeftInterPair (G := G) (r := r) u),
          (interWeight e : ℝ) +
        (αLf : ℝ) * ∑ e : (Σ u : G.U, LeftFiberPair (G := G) (r := r) u),
          (fiberWeight e : ℝ) := by
  classical
  have hsum_equiv :
      (∑ e : LeftConsistencyBaseEdge G r,
          (leftConsistencyBaseWeight (G := G) (r := r) αLi αLf interWeight fiberWeight e :
            ℝ)) =
        ∑ e :
            Sum
              (Σ u : G.U, LeftInterPair (G := G) (r := r) u)
              (Σ u : G.U, LeftFiberPair (G := G) (r := r) u),
          match e with
          | Sum.inl e => (αLi : ℝ) * (interWeight e : ℝ)
          | Sum.inr e => (αLf : ℝ) * (fiberWeight e : ℝ) := by
    exact Fintype.sum_equiv
      (LeftConsistencyBaseEdge.equivSum (G := G) (r := r))
      (fun e : LeftConsistencyBaseEdge G r =>
        (leftConsistencyBaseWeight (G := G) (r := r) αLi αLf interWeight fiberWeight e :
          ℝ))
      (fun e :
          Sum
            (Σ u : G.U, LeftInterPair (G := G) (r := r) u)
            (Σ u : G.U, LeftFiberPair (G := G) (r := r) u) =>
        match e with
        | Sum.inl e => (αLi : ℝ) * (interWeight e : ℝ)
        | Sum.inr e => (αLf : ℝ) * (fiberWeight e : ℝ))
      (by intro e; cases e <;> rfl)
  rw [hsum_equiv]
  simp [Finset.mul_sum]

theorem rightConsistencyBaseWeight_sum_eq_inter_fiber_mix
    [∀ v : G.V, Fintype (RightInterPair (G := G) (r := r) v)]
    [∀ v : G.V, Fintype (RightFiberPair (G := G) (r := r) v)]
    (αRi αRf : NNReal)
    (interWeight : (Σ v : G.V, RightInterPair (G := G) (r := r) v) → NNReal)
    (fiberWeight : (Σ v : G.V, RightFiberPair (G := G) (r := r) v) → NNReal) :
    (∑ e : RightConsistencyBaseEdge G r,
        (rightConsistencyBaseWeight (G := G) (r := r) αRi αRf interWeight fiberWeight e :
          ℝ)) =
      (αRi : ℝ) * ∑ e : (Σ v : G.V, RightInterPair (G := G) (r := r) v),
          (interWeight e : ℝ) +
        (αRf : ℝ) * ∑ e : (Σ v : G.V, RightFiberPair (G := G) (r := r) v),
          (fiberWeight e : ℝ) := by
  classical
  have hsum_equiv :
      (∑ e : RightConsistencyBaseEdge G r,
          (rightConsistencyBaseWeight (G := G) (r := r) αRi αRf interWeight fiberWeight e :
            ℝ)) =
        ∑ e :
            Sum
              (Σ v : G.V, RightInterPair (G := G) (r := r) v)
              (Σ v : G.V, RightFiberPair (G := G) (r := r) v),
          match e with
          | Sum.inl e => (αRi : ℝ) * (interWeight e : ℝ)
          | Sum.inr e => (αRf : ℝ) * (fiberWeight e : ℝ) := by
    exact Fintype.sum_equiv
      (RightConsistencyBaseEdge.equivSum (G := G) (r := r))
      (fun e : RightConsistencyBaseEdge G r =>
        (rightConsistencyBaseWeight (G := G) (r := r) αRi αRf interWeight fiberWeight e :
          ℝ))
      (fun e :
          Sum
            (Σ v : G.V, RightInterPair (G := G) (r := r) v)
            (Σ v : G.V, RightFiberPair (G := G) (r := r) v) =>
        match e with
        | Sum.inl e => (αRi : ℝ) * (interWeight e : ℝ)
        | Sum.inr e => (αRf : ℝ) * (fiberWeight e : ℝ))
      (by intro e; cases e <;> rfl)
  rw [hsum_equiv]
  simp [Finset.mul_sum]

/--
Sampled left consistency edge: choose an inter/fiber base edge, a raw source query, and local
noise.  The target canonical query and output shift are derived from `srcRaw + noise`.
-/
abbrev LeftConsistencySampledEdge (G : AffineProjectionOuter 2 D) (r : ℕ) :=
  ConsistencySubsampledEdge (LeftConsistencyBaseEdge G r) r

/--
Sampled right consistency edge: choose an inter/fiber base edge, a raw source query, and local
noise.  The target canonical query and output shift are derived from `srcRaw + noise`.
-/
abbrev RightConsistencySampledEdge (G : AffineProjectionOuter 2 D) (r : ℕ) :=
  ConsistencySubsampledEdge (RightConsistencyBaseEdge G r) r

/--
Sampled projection edge: choose an actual quotient projection edge, a raw source query, and local
noise.  The endpoints are the left and right observation patches of that same quotient edge.
-/
abbrev ProjectionSampledEdge (G : AffineProjectionOuter 2 D) (r : ℕ) :=
  ConsistencySubsampledEdge (AffineProjectionQuotientEdge G r) r

namespace LeftConsistencySampledEdge

/-- Product representation of a sampled left consistency edge. -/
abbrev equivProd :
    LeftConsistencySampledEdge G r ≃
      (LeftConsistencyBaseEdge G r × SmallQuery 2 r) × SmallQuery 2 r :=
  ConsistencySubsampledEdge.equivProd (Base := LeftConsistencyBaseEdge G r) (r := r)

/-- Target raw query after local noise. -/
abbrev tgtRaw (e : LeftConsistencySampledEdge G r) : SmallQuery 2 r :=
  ConsistencySubsampledEdge.tgtRaw e

/-- Source canonical query. -/
abbrev srcQuery (e : LeftConsistencySampledEdge G r) : SmallQuery.CanonQuery 2 r :=
  ConsistencySubsampledEdge.srcQuery e

/-- Target canonical query. -/
abbrev tgtQuery (e : LeftConsistencySampledEdge G r) : SmallQuery.CanonQuery 2 r :=
  ConsistencySubsampledEdge.tgtQuery e

/-- Output shift converting folded raw-query equality into a constraint on canonical labels. -/
abbrev outputShift (e : LeftConsistencySampledEdge G r) : NativeMixedGrassmannLabel :=
  ConsistencySubsampledEdge.outputShift e

end LeftConsistencySampledEdge

namespace RightConsistencySampledEdge

/-- Product representation of a sampled right consistency edge. -/
abbrev equivProd :
    RightConsistencySampledEdge G r ≃
      (RightConsistencyBaseEdge G r × SmallQuery 2 r) × SmallQuery 2 r :=
  ConsistencySubsampledEdge.equivProd (Base := RightConsistencyBaseEdge G r) (r := r)

/-- Target raw query after local noise. -/
abbrev tgtRaw (e : RightConsistencySampledEdge G r) : SmallQuery 2 r :=
  ConsistencySubsampledEdge.tgtRaw e

/-- Source canonical query. -/
abbrev srcQuery (e : RightConsistencySampledEdge G r) : SmallQuery.CanonQuery 2 r :=
  ConsistencySubsampledEdge.srcQuery e

/-- Target canonical query. -/
abbrev tgtQuery (e : RightConsistencySampledEdge G r) : SmallQuery.CanonQuery 2 r :=
  ConsistencySubsampledEdge.tgtQuery e

/-- Output shift converting folded raw-query equality into a constraint on canonical labels. -/
abbrev outputShift (e : RightConsistencySampledEdge G r) : NativeMixedGrassmannLabel :=
  ConsistencySubsampledEdge.outputShift e

end RightConsistencySampledEdge

namespace ProjectionSampledEdge

/-- Product representation of a sampled projection edge. -/
abbrev equivProd :
    ProjectionSampledEdge G r ≃
      (AffineProjectionQuotientEdge G r × SmallQuery 2 r) × SmallQuery 2 r :=
  ConsistencySubsampledEdge.equivProd (Base := AffineProjectionQuotientEdge G r) (r := r)

/-- Target raw query after local noise. -/
abbrev tgtRaw (e : ProjectionSampledEdge G r) : SmallQuery 2 r :=
  ConsistencySubsampledEdge.tgtRaw e

/-- Source canonical query. -/
abbrev srcQuery (e : ProjectionSampledEdge G r) : SmallQuery.CanonQuery 2 r :=
  ConsistencySubsampledEdge.srcQuery e

/-- Target canonical query. -/
abbrev tgtQuery (e : ProjectionSampledEdge G r) : SmallQuery.CanonQuery 2 r :=
  ConsistencySubsampledEdge.tgtQuery e

/-- Output shift converting folded raw-query equality into a constraint on canonical labels. -/
abbrev outputShift (e : ProjectionSampledEdge G r) : NativeMixedGrassmannLabel :=
  ConsistencySubsampledEdge.outputShift e

end ProjectionSampledEdge

/-- Additive permutation on the binary label alphabet. -/
def nativeAddValueEquiv (c : NativeMixedGrassmannLabel) :
    Equiv.Perm NativeMixedGrassmannLabel where
  toFun z := z + c
  invFun z := z - c
  left_inv z := by
    simp
  right_inv z := by
    simp

/-- Source vertex of a sampled left consistency edge. -/
def leftConsistencySrc (e : LeftConsistencySampledEdge G r) :
    NativeMixedGrassmannVertex G r :=
  (nativeLeftPatchVertex (G := G) (r := r) (LeftConsistencyBaseEdge.srcPatch e.base).2,
    e.srcQuery)

/-- Target vertex of a sampled left consistency edge. -/
def leftConsistencyTgt (e : LeftConsistencySampledEdge G r) :
    NativeMixedGrassmannVertex G r :=
  (nativeLeftPatchVertex (G := G) (r := r) (LeftConsistencyBaseEdge.tgtPatch e.base).2,
    e.tgtQuery)

/-- Source vertex of a sampled right consistency edge. -/
def rightConsistencySrc (e : RightConsistencySampledEdge G r) :
    NativeMixedGrassmannVertex G r :=
  (nativeRightPatchVertex (G := G) (r := r) (RightConsistencyBaseEdge.srcPatch e.base).2,
    e.srcQuery)

/-- Target vertex of a sampled right consistency edge. -/
def rightConsistencyTgt (e : RightConsistencySampledEdge G r) :
    NativeMixedGrassmannVertex G r :=
  (nativeRightPatchVertex (G := G) (r := r) (RightConsistencyBaseEdge.tgtPatch e.base).2,
    e.tgtQuery)

/-- Left observation patch of a projection base edge. -/
def projectionLeftObservationPatch (e : AffineProjectionQuotientEdge G r) :
    LeftObservationPatch (G := G) (r := r) e.u :=
  ⟨e, rfl⟩

/-- Right observation patch of a projection base edge. -/
def projectionRightObservationPatch (e : AffineProjectionQuotientEdge G r) :
    RightObservationPatch (G := G) (r := r) (G.edgeVertex e.u e.k) :=
  ⟨e, rfl⟩

/-- Source vertex of a sampled projection edge. -/
def projectionSrc (e : ProjectionSampledEdge G r) :
    NativeMixedGrassmannVertex G r :=
  (nativeLeftPatchVertex (G := G) (r := r) (projectionLeftObservationPatch e.base),
    e.srcQuery)

/-- Target vertex of a sampled projection edge. -/
def projectionTgt (e : ProjectionSampledEdge G r) :
    NativeMixedGrassmannVertex G r :=
  (nativeRightPatchVertex (G := G) (r := r) (projectionRightObservationPatch e.base),
    e.tgtQuery)

/-- Sampled left consistency weight from a normalized concrete base distribution. -/
def leftConsistencySampledWeight
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : LeftConsistencyBaseEdge G r → NNReal)
    (e : LeftConsistencySampledEdge G r) : NNReal :=
  consistencySubsampledWeight (r := r) ιA hρ baseWeight e

/-- Sampled right consistency weight from a normalized concrete base distribution. -/
def rightConsistencySampledWeight
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : RightConsistencyBaseEdge G r → NNReal)
    (e : RightConsistencySampledEdge G r) : NNReal :=
  consistencySubsampledWeight (r := r) ιA hρ baseWeight e

/-- Sampled projection weight from uniform quotient projection edges and local query/noise. -/
def projectionSampledWeight
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (e : ProjectionSampledEdge G r) : NNReal :=
  consistencySubsampledWeight (r := r) ιA hρ
    (fun e : AffineProjectionQuotientEdge G r => uniformEdgeWeight e) e

@[simp]
theorem leftConsistencySampledWeight_coe
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : LeftConsistencyBaseEdge G r → NNReal)
    (e : LeftConsistencySampledEdge G r) :
    (leftConsistencySampledWeight (G := G) (r := r) ιA hρ baseWeight e : ℝ) =
      (baseWeight e.base : ℝ) * (uniformObservationWeight e.srcRaw : ℝ) *
        (SmallQuery.noiseWeight ιA hρ e.noise : ℝ) := by
  simp [leftConsistencySampledWeight]

@[simp]
theorem rightConsistencySampledWeight_coe
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : RightConsistencyBaseEdge G r → NNReal)
    (e : RightConsistencySampledEdge G r) :
    (rightConsistencySampledWeight (G := G) (r := r) ιA hρ baseWeight e : ℝ) =
      (baseWeight e.base : ℝ) * (uniformObservationWeight e.srcRaw : ℝ) *
        (SmallQuery.noiseWeight ιA hρ e.noise : ℝ) := by
  simp [rightConsistencySampledWeight]

@[simp]
theorem projectionSampledWeight_coe
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (e : ProjectionSampledEdge G r) :
    (projectionSampledWeight (G := G) (r := r) ιA hρ e : ℝ) =
      (uniformEdgeWeight e.base : ℝ) * (uniformObservationWeight e.srcRaw : ℝ) *
        (SmallQuery.noiseWeight ιA hρ e.noise : ℝ) := by
  simp [projectionSampledWeight]

theorem leftConsistencySampledWeight_sum_eq_baseWeight_sum
    [Fintype (LeftConsistencyBaseEdge G r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : LeftConsistencyBaseEdge G r → NNReal) :
    (∑ e : LeftConsistencySampledEdge G r,
        (leftConsistencySampledWeight (G := G) (r := r) ιA hρ baseWeight e : ℝ)) =
      ∑ e : LeftConsistencyBaseEdge G r, (baseWeight e : ℝ) := by
  change (∑ e : LeftConsistencySampledEdge G r,
      (consistencySubsampledWeight (r := r) ιA hρ baseWeight e : ℝ)) =
    ∑ e : LeftConsistencyBaseEdge G r, (baseWeight e : ℝ)
  exact
    consistencySubsampledWeight_sum_eq_baseWeight_sum
      (Base := LeftConsistencyBaseEdge G r) (r := r) (R := R) ιA hρ baseWeight

theorem rightConsistencySampledWeight_sum_eq_baseWeight_sum
    [Fintype (RightConsistencyBaseEdge G r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : RightConsistencyBaseEdge G r → NNReal) :
    (∑ e : RightConsistencySampledEdge G r,
        (rightConsistencySampledWeight (G := G) (r := r) ιA hρ baseWeight e : ℝ)) =
      ∑ e : RightConsistencyBaseEdge G r, (baseWeight e : ℝ) := by
  change (∑ e : RightConsistencySampledEdge G r,
      (consistencySubsampledWeight (r := r) ιA hρ baseWeight e : ℝ)) =
    ∑ e : RightConsistencyBaseEdge G r, (baseWeight e : ℝ)
  exact
    consistencySubsampledWeight_sum_eq_baseWeight_sum
      (Base := RightConsistencyBaseEdge G r) (r := r) (R := R) ιA hρ baseWeight

theorem projectionSampledWeight_sum_eq_one
    [Nonempty (AffineProjectionQuotientEdge G r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    (∑ e : ProjectionSampledEdge G r,
        (projectionSampledWeight (G := G) (r := r) ιA hρ e : ℝ)) = 1 := by
  classical
  have hedge :
      (∑ e : AffineProjectionQuotientEdge G r, (uniformEdgeWeight e : ℝ)) = 1 := by
    have hcard : (Fintype.card (AffineProjectionQuotientEdge G r) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero :
        Fintype.card (AffineProjectionQuotientEdge G r) ≠ 0)
    unfold uniformEdgeWeight
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard
  calc
    (∑ e : ProjectionSampledEdge G r,
        (projectionSampledWeight (G := G) (r := r) ιA hρ e : ℝ))
      = ∑ e : AffineProjectionQuotientEdge G r, (uniformEdgeWeight e : ℝ) := by
          change (∑ e : ProjectionSampledEdge G r,
              (consistencySubsampledWeight (r := r) ιA hρ
                (fun e : AffineProjectionQuotientEdge G r => uniformEdgeWeight e) e : ℝ)) =
            ∑ e : AffineProjectionQuotientEdge G r, (uniformEdgeWeight e : ℝ)
          exact
            consistencySubsampledWeight_sum_eq_baseWeight_sum
              (Base := AffineProjectionQuotientEdge G r) (r := r) (R := R) ιA hρ
              (fun e : AffineProjectionQuotientEdge G r => uniformEdgeWeight e)
    _ = 1 := hedge

/-- Concrete left consistency component game from a normalized concrete base distribution. -/
def leftConsistencyGame
    [Fintype (LeftConsistencyBaseEdge G r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : LeftConsistencyBaseEdge G r → NNReal) :
    Games.Unique.UG
      (NativeMixedGrassmannVertex G r)
      NativeMixedGrassmannLabel
      (LeftConsistencyEdge (LeftConsistencySampledEdge G r)) where
  src e := leftConsistencySrc (G := G) (r := r) e.edge
  tgt e := leftConsistencyTgt (G := G) (r := r) e.edge
  π e := nativeAddValueEquiv e.edge.outputShift
  w e := leftConsistencySampledWeight (G := G) (r := r) ιA hρ baseWeight e.edge

/-- Concrete right consistency component game from a normalized concrete base distribution. -/
def rightConsistencyGame
    [Fintype (RightConsistencyBaseEdge G r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : RightConsistencyBaseEdge G r → NNReal) :
    Games.Unique.UG
      (NativeMixedGrassmannVertex G r)
      NativeMixedGrassmannLabel
      (RightConsistencyEdge (RightConsistencySampledEdge G r)) where
  src e := rightConsistencySrc (G := G) (r := r) e.edge
  tgt e := rightConsistencyTgt (G := G) (r := r) e.edge
  π e := nativeAddValueEquiv e.edge.outputShift
  w e := rightConsistencySampledWeight (G := G) (r := r) ιA hρ baseWeight e.edge

/-- Concrete projection component game over actual quotient projection edges. -/
def projectionGame
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    Games.Unique.UG
      (NativeMixedGrassmannVertex G r)
      NativeMixedGrassmannLabel
      (ProjectionEdge (ProjectionSampledEdge G r)) where
  src e := projectionSrc (G := G) (r := r) e.edge
  tgt e := projectionTgt (G := G) (r := r) e.edge
  π e := nativeAddValueEquiv e.edge.outputShift
  w e := projectionSampledWeight (G := G) (r := r) ιA hρ e.edge

theorem leftConsistencyGame_tot_eq_one
    [Fintype (LeftConsistencyBaseEdge G r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : LeftConsistencyBaseEdge G r → NNReal)
    (hbase : (∑ e : LeftConsistencyBaseEdge G r, (baseWeight e : ℝ)) = 1) :
    ((leftConsistencyGame (G := G) (r := r) ιA hρ baseWeight).tot : ℝ) = 1 := by
  classical
  dsimp [leftConsistencyGame, Games.Unique.UG.tot]
  rw [NNReal.coe_sum]
  have hwrap :
      (∑ e : LeftConsistencyEdge (LeftConsistencySampledEdge G r),
          (leftConsistencySampledWeight (G := G) (r := r) ιA hρ baseWeight e.edge : ℝ)) =
        ∑ e : LeftConsistencySampledEdge G r,
          (leftConsistencySampledWeight (G := G) (r := r) ιA hρ baseWeight e : ℝ) := by
    exact Fintype.sum_equiv
      (LeftConsistencyEdge.equiv (LeftConsistencySampledEdge G r))
      (fun e : LeftConsistencyEdge (LeftConsistencySampledEdge G r) =>
        (leftConsistencySampledWeight (G := G) (r := r) ιA hρ baseWeight e.edge : ℝ))
      (fun e : LeftConsistencySampledEdge G r =>
        (leftConsistencySampledWeight (G := G) (r := r) ιA hρ baseWeight e : ℝ))
      (by intro e; rfl)
  rw [hwrap, leftConsistencySampledWeight_sum_eq_baseWeight_sum, hbase]

theorem rightConsistencyGame_tot_eq_one
    [Fintype (RightConsistencyBaseEdge G r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (baseWeight : RightConsistencyBaseEdge G r → NNReal)
    (hbase : (∑ e : RightConsistencyBaseEdge G r, (baseWeight e : ℝ)) = 1) :
    ((rightConsistencyGame (G := G) (r := r) ιA hρ baseWeight).tot : ℝ) = 1 := by
  classical
  dsimp [rightConsistencyGame, Games.Unique.UG.tot]
  rw [NNReal.coe_sum]
  have hwrap :
      (∑ e : RightConsistencyEdge (RightConsistencySampledEdge G r),
          (rightConsistencySampledWeight (G := G) (r := r) ιA hρ baseWeight e.edge : ℝ)) =
        ∑ e : RightConsistencySampledEdge G r,
          (rightConsistencySampledWeight (G := G) (r := r) ιA hρ baseWeight e : ℝ) := by
    exact Fintype.sum_equiv
      (RightConsistencyEdge.equiv (RightConsistencySampledEdge G r))
      (fun e : RightConsistencyEdge (RightConsistencySampledEdge G r) =>
        (rightConsistencySampledWeight (G := G) (r := r) ιA hρ baseWeight e.edge : ℝ))
      (fun e : RightConsistencySampledEdge G r =>
        (rightConsistencySampledWeight (G := G) (r := r) ιA hρ baseWeight e : ℝ))
      (by intro e; rfl)
  rw [hwrap, rightConsistencySampledWeight_sum_eq_baseWeight_sum, hbase]

theorem projectionGame_tot_eq_one
    [Nonempty (AffineProjectionQuotientEdge G r)]
    (ιA : SmallLabelSpace 2 r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    ((projectionGame (G := G) (r := r) ιA hρ).tot : ℝ) = 1 := by
  classical
  dsimp [projectionGame, Games.Unique.UG.tot]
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

end AffineProjectionQuotientEdge

end

end UniqueGames.ConstantRegime
