import PCP.MRLowDegree.DimensionInduction.BaseClaimFlatIndexed

/-!
# Two-flat stability for flat-indexed recursive geometry

This module defines the stability predicate used by the flat-indexed recursive geometry of the
Lemma 9.1 dimension induction of Moshkovitz--Raz (MR), "Sub-Constant Error Low Degree Test of
Almost Linear Size": a flat is stable when every represented two-flat below it has a
dimension-two flat-indexed base witness.  This predicate is closed under represented-hyperplane
restriction by associativity of `SubfieldAffineFlat.relative`.

For the fixed-core patched SpacePoint oracle, what has to be shown is therefore the
construction of those dimension-two base witnesses for every represented two-flat under
each fixed-core represented hyperplane.  The definitions below state this as a compact
predicate and record the pullback identities used in its proof.
-/

namespace PCP.MRLowDegree
section
open DHK PCP.MRLowDegree.Section9

open PCP.Graph PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {n k k' m d0 : ℕ}

namespace SubfieldAffineFlat

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- The identity represented subfield flat in its own coordinate space. -/
def coordIdentity : SubfieldAffineFlat K F k k where
  base := 0
  direction := fun i : Fin k => Pi.single i (1 : K)
  independent := by
    simpa using linearIndependent_embeddedSubfieldVector_single_one (K := K) (F := F) k

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Restricting a represented flat by the identity coordinate flat gives the original flat. -/
theorem relative_coordIdentity (s : SubfieldAffineFlat K F k m) :
    s.relative (coordIdentity (K := K) (F := F) (k := k)) = s := by
  cases s with
  | mk base direction independent =>
      have hdir :
          relativeDirection
              ({ base := base, direction := direction, independent := independent } :
                SubfieldAffineFlat K F k m)
              (coordIdentity (K := K) (F := F) (k := k)) = direction := by
        funext i j
        change
          ∑ x : Fin k, ((Pi.single i (1 : K) : Fin k → K) x) * direction x j =
            direction i j
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
        · simp
        · intro b _ hb
          simp [Pi.single_eq_of_ne hb]
      have hbase :
          ({ base := base, direction := direction, independent := independent } :
                SubfieldAffineFlat K F k m).point
              (coordIdentity (K := K) (F := F) (k := k)).base = base := by
        simp [point, coordIdentity, directionVector]
      unfold relative
      rw [SubfieldAffineFlat.mk.injEq]
      exact ⟨hbase, hdir⟩

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Associativity for represented relative flats.

This is the geometric fact that makes two-flat stability closed under the
recursive represented-hyperplane restriction of the flat-indexed induction.
-/
theorem relative_assoc
    (s : SubfieldAffineFlat K F n m)
    (r : SubfieldAffineFlat K F k n)
    (t : SubfieldAffineFlat K F k' k) :
    (s.relative r).relative t = s.relative (r.relative t) := by
  rw [SubfieldAffineFlat.mk.injEq]
  constructor
  · change (s.relative r).point t.base = s.point (r.point t.base)
    rw [relative_point]
  · funext i j
    change
      (∑ a : Fin k, t.direction i a *
          (∑ b : Fin n, r.direction a b * s.direction b j)) =
        ∑ b : Fin n, (∑ a : Fin k, t.direction i a * r.direction a b) *
          s.direction b j
    calc
      (∑ a : Fin k, t.direction i a *
          (∑ b : Fin n, r.direction a b * s.direction b j))
          = ∑ a : Fin k, ∑ b : Fin n,
              t.direction i a * (r.direction a b * s.direction b j) := by
            apply Finset.sum_congr rfl
            intro a _ha
            rw [Finset.mul_sum]
      _ = ∑ b : Fin n, ∑ a : Fin k,
              t.direction i a * (r.direction a b * s.direction b j) := by
            rw [Finset.sum_comm]
      _ = ∑ b : Fin n, (∑ a : Fin k, t.direction i a * r.direction a b) *
              s.direction b j := by
            apply Finset.sum_congr rfl
            intro b _hb
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro a _ha
            rw [mul_assoc]

end SubfieldAffineFlat

namespace PlowDimPlaneOracleFlatIndexedBaseWitness

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/-- Transport a dimension-two flat-indexed base witness across equality of represented flats. -/
def transport
    {s s' : SubfieldAffineFlat K F 2 m}
    {B : ManifoldAmbient F m → F}
    {A : PlowDimPlanePointOracle K F m d0}
    (h : s = s')
    (data : PlowDimPlaneOracleFlatIndexedBaseWitness (K := K) (F := F) s B A) :
    PlowDimPlaneOracleFlatIndexedBaseWitness (K := K) (F := F) s' B A := by
  cases h
  exact data

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Transfer a dimension-two flat-indexed base witness across a change of the point
oracle `B`.

`B` does not occur in the fields of `PlowDimPlaneOracleFlatIndexedBaseWitness`
(`witness`, `degree_le`, `local_eq`); the `local_eq` field constrains only `(s, A)`.  Hence a
base witness for `(s, B, A)` yields one for `(s, B', A)` by copying the fields.
-/
def reword
    {s : SubfieldAffineFlat K F 2 m}
    {B B' : ManifoldAmbient F m → F}
    {A : PlowDimPlanePointOracle K F m d0}
    (data : PlowDimPlaneOracleFlatIndexedBaseWitness (K := K) (F := F) s B A) :
    PlowDimPlaneOracleFlatIndexedBaseWitness (K := K) (F := F) s B' A :=
  { witness := data.witness
    degree_le := data.degree_le
    local_eq := data.local_eq }

end PlowDimPlaneOracleFlatIndexedBaseWitness

/--
Concrete flat-indexed stability predicate generated by dimension-two base witnesses.

`s` is stable when every represented two-flat below `s` has a
base witness: a single degree-`≤ d0` bivariate polynomial equal to the pulled-back plane
oracle on every nondegenerate plane sample of that two-flat.  The
predicate is a `Prop` so it can be used as the `Stable` field of
`PlowDimPlaneOracleFlatIndexedGeometryData`; the witness data is
recovered noncomputably by `Classical.choice`.
-/
def PlowDimPlaneOracleStableOnTwoFlatRestrictions
    (s : SubfieldAffineFlat K F n m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0) : Prop :=
  ∀ t : SubfieldAffineFlat K F 2 n,
    Nonempty (PlowDimPlaneOracleFlatIndexedBaseWitness (K := K) (F := F)
      (s.relative t) B A)

namespace PlowDimPlaneOracleStableOnTwoFlatRestrictions

omit [Fintype Fˣ] in
/--
Recover the base witness for a stable dimension-two flat by restricting along
the identity coordinate flat.
-/
def baseWitness
    {s : SubfieldAffineFlat K F 2 m}
    {B : ManifoldAmbient F m → F}
    {A : PlowDimPlanePointOracle K F m d0}
    (hstable : PlowDimPlaneOracleStableOnTwoFlatRestrictions
      (K := K) (F := F) (d0 := d0) s B A) :
    PlowDimPlaneOracleFlatIndexedBaseWitness (K := K) (F := F) s B A :=
  PlowDimPlaneOracleFlatIndexedBaseWitness.transport
    (K := K) (F := F) (d0 := d0)
    (SubfieldAffineFlat.relative_coordIdentity (K := K) (F := F) s)
    (Classical.choice
      (hstable (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := 2))))

omit [DecidableEq F] [Fintype Fˣ] in
/--
Two-flat stability is closed under represented-hyperplane restriction.

This is the `restrictStable` proof for the concrete stability predicate
above.
-/
theorem restrict
    {s : SubfieldAffineFlat K F (k + 1) m}
    {B : ManifoldAmbient F m → F}
    {A : PlowDimPlanePointOracle K F m d0}
    (hstable : PlowDimPlaneOracleStableOnTwoFlatRestrictions
      (K := K) (F := F) (d0 := d0) s B A)
    (i : PlowDimRepresentedHyperplaneIndex K F k) :
    PlowDimPlaneOracleStableOnTwoFlatRestrictions
      (K := K) (F := F) (d0 := d0)
      (s.relative
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i))
      B A := by
  intro t
  let h := plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i
  refine ⟨?data⟩
  exact
    PlowDimPlaneOracleFlatIndexedBaseWitness.transport
      (K := K) (F := F) (d0 := d0)
      (SubfieldAffineFlat.relative_assoc s h t).symm
      (Classical.choice (hstable (h.relative t)))

end PlowDimPlaneOracleStableOnTwoFlatRestrictions

namespace PlowDimPlaneOracleFlatIndexedGeometryData

omit [Fintype Fˣ] in
/--
Build the stable flat-indexed recursive geometry data from the concrete
two-flat stability predicate.

This is the data constructor for the MR Lemma 9.1
recursive induction in which stability means exactly that every represented two-flat below
the current flat has the dimension-two base witness.  The remaining arguments
are the paper ingredients for Claim 1 `→` Claim 2 and the Section 8
going-up step, stated only on stable flat-indexed surfaces.
-/
def ofStableOnTwoFlatRestrictions
    (baseList :
      ∀ {m : ℕ}
        (s : SubfieldAffineFlat K F 2 m)
        (B : ManifoldAmbient F m → F)
        (A : PlowDimPlanePointOracle K F m d0),
        PlowDimPlaneOracleStableOnTwoFlatRestrictions
            (K := K) (F := F) (d0 := d0) s B A →
          Claim1 K F
              (plowDimPlaneOracleFlatSurface
                (K := K) (F := F) (d0 := d0) s B A) d0 →
            CandidateList K F
              (plowDimPlaneOracleFlatSurface
                (K := K) (F := F) (d0 := d0) s B A) d0)
    (baseCollapse :
      ∀ {m : ℕ}
        (s : SubfieldAffineFlat K F 2 m)
        (B : ManifoldAmbient F m → F)
        (A : PlowDimPlanePointOracle K F m d0),
        PlowDimPlaneOracleStableOnTwoFlatRestrictions
            (K := K) (F := F) (d0 := d0) s B A →
          DegreeCollapse K F
            (plowDimPlaneOracleFlatSurface
              (K := K) (F := F) (d0 := d0) s B A) d0)
    (baseSelection :
      ∀ {m : ℕ}
        (s : SubfieldAffineFlat K F 2 m)
        (B : ManifoldAmbient F m → F)
        (A : PlowDimPlanePointOracle K F m d0),
        PlowDimPlaneOracleStableOnTwoFlatRestrictions
            (K := K) (F := F) (d0 := d0) s B A →
          Selection K F
            (plowDimPlaneOracleFlatSurface
              (K := K) (F := F) (d0 := d0) s B A) d0)
    (stepGoingUp :
      ∀ {k m : ℕ} (hk : 2 ≤ k)
        (s : SubfieldAffineFlat K F (k + 1) m)
        (B : ManifoldAmbient F m → F)
        (A : PlowDimPlanePointOracle K F m d0),
        PlowDimPlaneOracleStableOnTwoFlatRestrictions
            (K := K) (F := F) (d0 := d0) s B A →
          GoingUpFor K F
            (plowDimPlaneOracleFlatSurface
              (K := K) (F := F) (d0 := d0) s B A) d0
            (plowDimPlaneOracleFlatSurfaceHyperplaneRestrictionData
              (K := K) (F := F) (d0 := d0) hk s B A))
    (stepList :
      ∀ {k m : ℕ} (_ : 2 ≤ k)
        (s : SubfieldAffineFlat K F (k + 1) m)
        (B : ManifoldAmbient F m → F)
        (A : PlowDimPlanePointOracle K F m d0),
        PlowDimPlaneOracleStableOnTwoFlatRestrictions
            (K := K) (F := F) (d0 := d0) s B A →
          Claim1 K F
              (plowDimPlaneOracleFlatSurface
                (K := K) (F := F) (d0 := d0) s B A) d0 →
            CandidateList K F
              (plowDimPlaneOracleFlatSurface
                (K := K) (F := F) (d0 := d0) s B A) d0)
    (stepCollapse :
      ∀ {k m : ℕ} (_ : 2 ≤ k)
        (s : SubfieldAffineFlat K F (k + 1) m)
        (B : ManifoldAmbient F m → F)
        (A : PlowDimPlanePointOracle K F m d0),
        PlowDimPlaneOracleStableOnTwoFlatRestrictions
            (K := K) (F := F) (d0 := d0) s B A →
          DegreeCollapse K F
            (plowDimPlaneOracleFlatSurface
              (K := K) (F := F) (d0 := d0) s B A) d0)
    (stepSelection :
      ∀ {k m : ℕ} (_ : 2 ≤ k)
        (s : SubfieldAffineFlat K F (k + 1) m)
        (B : ManifoldAmbient F m → F)
        (A : PlowDimPlanePointOracle K F m d0),
        PlowDimPlaneOracleStableOnTwoFlatRestrictions
            (K := K) (F := F) (d0 := d0) s B A →
          Selection K F
            (plowDimPlaneOracleFlatSurface
              (K := K) (F := F) (d0 := d0) s B A) d0) :
    PlowDimPlaneOracleFlatIndexedGeometryData K F d0 where
  Stable := fun s B A =>
    PlowDimPlaneOracleStableOnTwoFlatRestrictions
      (K := K) (F := F) (d0 := d0) s B A
  restrictStable := by
    intro k m hk s B A hstable i
    exact
      PlowDimPlaneOracleStableOnTwoFlatRestrictions.restrict
        (K := K) (F := F) (d0 := d0) hstable i
  baseClaim2 := by
    intro m s B A hstable
    exact
      ((PlowDimPlaneOracleStableOnTwoFlatRestrictions.baseWitness
        (K := K) (F := F) (d0 := d0) hstable).toBaseClaim1Data).toClaim2
        (K := K)
  baseList := by
    intro m s B A hstable hClaim1
    exact baseList s B A hstable hClaim1
  baseCollapse := by
    intro m s B A hstable
    exact baseCollapse s B A hstable
  baseSelection := by
    intro m s B A hstable
    exact baseSelection s B A hstable
  stepGoingUp := by
    intro k m hk s B A hstable
    exact stepGoingUp hk s B A hstable
  stepList := by
    intro k m hk s B A hstable hClaim1
    exact stepList hk s B A hstable hClaim1
  stepCollapse := by
    intro k m hk s B A hstable
    exact stepCollapse hk s B A hstable
  stepSelection := by
    intro k m hk s B A hstable
    exact stepSelection hk s B A hstable

omit [Fintype Fˣ] in
/--
Specialize a flat-indexed recursive geometry theorem to the fixed-core
represented hyperplane restriction.  This is the concrete geometry fact used
in the formal proof of MR Theorem 21 for the SpacePoint test.
-/
theorem fixedCoreHyperplaneRestrictedPlaneOracleFlatGeometry
    (data : PlowDimPlaneOracleFlatIndexedGeometryData K F d0)
    (hk : 2 ≤ k)
    (h : PlowDimRepresentedHyperplane K F k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F)
    (hstable :
      data.Stable h B
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := k + 1) (d0 := d0) B A c)) :
    FlatGeometry K F d0 k
      (plowDimFixedCoreHyperplaneRestrictedPlaneOracleSurface
        (K := K) (F := F) (d0 := d0) h B A c) := by
  change
    FlatGeometry K F d0 k
      (plowDimPlaneOracleFlatSurface
        (K := K) (F := F) (d0 := d0) h B
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := k + 1) (d0 := d0) B A c))
  exact
    data.flatGeometry hk h B
      (deterministicPlanePointOracleOfSpacePointAtCorePatched
        (K := K) (F := F) (m := k + 1) (d0 := d0) B A c)
      hstable

end PlowDimPlaneOracleFlatIndexedGeometryData

/--
The fixed-core patched SpacePoint oracle is stable on a flat when all
represented two-flats below it have the flat-indexed dimension-two witness.
-/
def PlowDimFixedCorePatchedFlatIndexedStable
    (s : SubfieldAffineFlat K F n m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F) : Prop :=
  PlowDimPlaneOracleStableOnTwoFlatRestrictions (K := K) (F := F) (d0 := d0)
    s B
    (deterministicPlanePointOracleOfSpacePointAtCorePatched
      (K := K) (F := F) (m := m) (d0 := d0) B A c)

namespace PlowDimFixedCorePatchedFlatIndexedStable

omit [DecidableEq F] [Fintype Fˣ] in
/--
Fixed-core patched stability is closed under represented-hyperplane restriction.
-/
theorem restrict
    {s : SubfieldAffineFlat K F (k + 1) m}
    {B : ManifoldAmbient F m → F}
    {A : DeterministicSpacePointOracle K F m d0}
    {c : PlanePointFixedCore F}
    (hstable : PlowDimFixedCorePatchedFlatIndexedStable
      (K := K) (F := F) (d0 := d0) s B A c)
    (i : PlowDimRepresentedHyperplaneIndex K F k) :
    PlowDimFixedCorePatchedFlatIndexedStable
      (K := K) (F := F) (d0 := d0)
      (s.relative
        (plowDimRepresentedHyperplaneOfIndex (K := K) (F := F) (k := k) i))
      B A c := by
  exact
    PlowDimPlaneOracleStableOnTwoFlatRestrictions.restrict
      (K := K) (F := F) (d0 := d0) hstable i

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
The fixed-core represented-hyperplane `Stable` witness, reduced to the dimension-two
statement `hbase`: every represented two-flat inside the fixed-core hyperplane has the
paper base witness for the patched plane oracle.
-/
theorem representedHyperplane
    (h : PlowDimRepresentedHyperplane K F k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F)
    (hbase :
      ∀ t : SubfieldAffineFlat K F 2 k,
        Nonempty (PlowDimPlaneOracleFlatIndexedBaseWitness (K := K) (F := F)
          (h.relative t) B
          (deterministicPlanePointOracleOfSpacePointAtCorePatched
            (K := K) (F := F) (m := k + 1) (d0 := d0) B A c))) :
    PlowDimFixedCorePatchedFlatIndexedStable
      (K := K) (F := F) (d0 := d0) h B A c := by
  exact hbase

end PlowDimFixedCorePatchedFlatIndexedStable

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Nested pullback of the fixed-core patched plane oracle composes
through relative represented flats.
-/
theorem deterministicPlanePointOracleOfSpacePointAtCorePatched_pullback_relative
    (s : SubfieldAffineFlat K F k m)
    (r : SubfieldAffineFlat K F k' k)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F) :
    PlowDimPlanePointOracle.pullbackSubfieldAffineFlat
        (K := K) (F := F) (d0 := d0) (s.relative r)
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := m) (d0 := d0) B A c) =
      PlowDimPlanePointOracle.pullbackSubfieldAffineFlat
        (K := K) (F := F) (d0 := d0) r
        (PlowDimPlanePointOracle.pullbackSubfieldAffineFlat
          (K := K) (F := F) (d0 := d0) s
          (deterministicPlanePointOracleOfSpacePointAtCorePatched
            (K := K) (F := F) (m := m) (d0 := d0) B A c)) := by
  exact
    PlowDimPlanePointOracle.pullbackSubfieldAffineFlat_relative
      (K := K) (F := F) (d0 := d0) s r
      (deterministicPlanePointOracleOfSpacePointAtCorePatched
        (K := K) (F := F) (m := m) (d0 := d0) B A c)

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Pulling the fixed-core hyperplane-restricted plane oracle back to a subflat
is the same oracle as pulling the original ambient patched oracle back to the
relative composed flat.
-/
theorem plowDimFixedCoreHyperplaneRestrictedPlaneOracle_pullback_relative
    (h : PlowDimRepresentedHyperplane K F k)
    (r : SubfieldAffineFlat K F k' k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F) :
    PlowDimPlanePointOracle.pullbackSubfieldAffineFlat
        (K := K) (F := F) (d0 := d0) r
        (plowDimFixedCoreHyperplaneRestrictedPlaneOracle
          (K := K) (F := F) (d0 := d0) h B A c) =
      PlowDimPlanePointOracle.pullbackSubfieldAffineFlat
        (K := K) (F := F) (d0 := d0) (h.relative r)
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := k + 1) (d0 := d0) B A c) := by
  rw [plowDimFixedCoreHyperplaneRestrictedPlaneOracle]
  exact
    (deterministicPlanePointOracleOfSpacePointAtCorePatched_pullback_relative
      (K := K) (F := F) (d0 := d0) h r B A c).symm

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Pointwise form of the nested fixed-core restriction identity.
-/
theorem plowDimFixedCoreHyperplaneRestrictedPlaneOracle_pullback_relative_apply
    (h : PlowDimRepresentedHyperplane K F k)
    (r : SubfieldAffineFlat K F k' k)
    (B : ManifoldAmbient F (k + 1) → F)
    (A : DeterministicSpacePointOracle K F (k + 1) d0)
    (c : PlanePointFixedCore F)
    (sample : PlowDimPlanePointSample K F k') :
    PlowDimPlanePointOracle.pullbackSubfieldAffineFlat
        (K := K) (F := F) (d0 := d0) r
        (plowDimFixedCoreHyperplaneRestrictedPlaneOracle
          (K := K) (F := F) (d0 := d0) h B A c) sample =
      deterministicPlanePointOracleOfSpacePointAtCorePatched
        (K := K) (F := F) (m := k + 1) (d0 := d0) B A c
        ((h.relative r).liftPlanePointSample sample) := by
  rw [plowDimFixedCoreHyperplaneRestrictedPlaneOracle_pullback_relative
    (K := K) (F := F) (d0 := d0) h r B A c]
  rfl

end

end
end PCP.MRLowDegree
