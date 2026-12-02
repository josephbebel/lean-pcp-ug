import PCP.MRLowDegree.SpacePoint.FlatIndexed.Stability
import PCP.MRLowDegree.Section6.FlatGeometry

/-!
# The fixed-core surface as the identity-flat instance of the flat-indexed surface

This file identifies the fixed-core plane-point surface of the space-point decoding argument
with an instance of the flat-indexed surface of the dimension induction behind Lemma 9.1 of
Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*.

The paper's induction is over flat-indexed plane oracles.  The represented fixed-core sampler
is the instance of that flat-indexed surface at the identity flat
`SubfieldAffineFlat.coordIdentity`
(`plowDimLemma9FixedCorePatchedSurface_eq_coordIdentityFlatSurface`), and
`fixedCorePatchedFlatGeometry_of_flatIndexedGeometryData` transfers the flat-indexed geometry
theorem along this identification.
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.Section9 PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]
variable {m d0 : ℕ}

namespace SubfieldAffineFlat

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem coordIdentity_point (x : ManifoldAmbient F m) :
    (coordIdentity (K := K) (F := F) (k := m)).point x = x := by
  ext j
  simp [coordIdentity, point, directionVector]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem coordIdentity_liftDirection (u : ManifoldDirection K m) :
    (coordIdentity (K := K) (F := F) (k := m)).liftDirection u = u := by
  ext j
  change ∑ x : Fin m, u x * (Pi.single x (1 : K) : Fin m → K) j = u j
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · simp
  · intro b _ hb
    have hsingle : (Pi.single b (1 : K) : Fin m → K) j = 0 :=
      Pi.single_eq_of_ne (M := fun _ : Fin m => K) hb.symm (1 : K)
    rw [hsingle, mul_zero]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
@[simp]
theorem coordIdentity_liftPlanePointSample
    (sample : PlowDimPlanePointSample K F m) :
    (coordIdentity (K := K) (F := F) (k := m)).liftPlanePointSample sample =
      sample := by
  cases sample with
  | mk x dirs =>
      cases dirs with
      | mk y₁ y₂ =>
          simp [liftPlanePointSample]

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Restricting the coordinate identity flat by a represented subflat returns that
subflat.  This is the converse identity to `relative_coordIdentity`.
-/
@[simp]
theorem coordIdentity_relative {q : ℕ}
    (t : SubfieldAffineFlat K F q m) :
    (coordIdentity (K := K) (F := F) (k := m)).relative t = t := by
  cases t with
  | mk base direction independent =>
      have hbase :
          (coordIdentity (K := K) (F := F) (k := m)).point base = base := by
        ext j
        simp [coordIdentity, point, directionVector]
      have hdir :
          relativeDirection
              (coordIdentity (K := K) (F := F) (k := m))
              ({ base := base, direction := direction, independent := independent } :
                SubfieldAffineFlat K F q m) = direction := by
        funext i j
        change ∑ x : Fin m, direction i x *
            (Pi.single x (1 : K) : Fin m → K) j = direction i j
        rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
        · simp
        · intro b _ hb
          have hsingle : (Pi.single b (1 : K) : Fin m → K) j = 0 :=
            Pi.single_eq_of_ne (M := fun _ : Fin m => K) hb.symm (1 : K)
          rw [hsingle, mul_zero]
      unfold relative
      rw [SubfieldAffineFlat.mk.injEq]
      exact ⟨hbase, hdir⟩

end SubfieldAffineFlat

namespace PlowDimPlaneOracleStableOnTwoFlatRestrictions

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
For the identity represented flat, the two-flat stability predicate is
equivalent to having the base witness on every represented two-flat of the
ambient coordinate space.

So identity-flat stability can be proved by constructing these base witnesses, and the
recursive stability invariant is recovered by transporting along
`SubfieldAffineFlat.coordIdentity_relative`.
-/
theorem coordIdentity_iff
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0) :
    PlowDimPlaneOracleStableOnTwoFlatRestrictions
        (K := K) (F := F) (d0 := d0)
        (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := m)) B A ↔
      ∀ t : SubfieldAffineFlat K F 2 m,
        Nonempty
          (PlowDimPlaneOracleFlatIndexedBaseWitness (K := K) (F := F) t B A) := by
  constructor
  · intro hstable t
    exact
      ⟨PlowDimPlaneOracleFlatIndexedBaseWitness.transport
        (K := K) (F := F) (d0 := d0)
        (SubfieldAffineFlat.coordIdentity_relative (K := K) (F := F) t)
        (Classical.choice (hstable t))⟩
  · intro hbase t
    exact
      ⟨PlowDimPlaneOracleFlatIndexedBaseWitness.transport
        (K := K) (F := F) (d0 := d0)
        (SubfieldAffineFlat.coordIdentity_relative (K := K) (F := F) t).symm
        (Classical.choice (hbase t))⟩

end PlowDimPlaneOracleStableOnTwoFlatRestrictions

namespace PlowDimPlanePointOracle

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Pulling a represented plane oracle back along the identity represented flat
does not change the oracle.
-/
theorem pullbackSubfieldAffineFlat_coordIdentity
    (A : PlowDimPlanePointOracle K F m d0) :
    pullbackSubfieldAffineFlat (K := K) (F := F) (d0 := d0)
        (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := m)) A =
      A := by
  cases A
  simp [pullbackSubfieldAffineFlat]

end PlowDimPlanePointOracle

open PCP.MRLowDegree.ReedMuller
open PCP.MRLowDegree in
omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
Pulling back a flat-indexed plane oracle `planeOracleFlatOracle s A'` along the
identity-restricted relative flat `coordIdentity.relative t` agrees with pulling
`A'` back along the composed relative flat `s.relative t`.

The identity restriction is trivial (`coordIdentity_relative`), `planeOracleFlatOracle` unfolds
to the `s` pullback, and `pullbackSubfieldAffineFlat_relative` composes the two pullbacks.
-/
theorem planeOracleFlatOracle_pullback_coordIdentity_relative {q : ℕ}
    (t : SubfieldAffineFlat K F 2 q)
    (s : SubfieldAffineFlat K F q m)
    (A' : PlowDimPlanePointOracle K F m d0) :
    PlowDimPlanePointOracle.pullbackSubfieldAffineFlat
        (K := K) (F := F) (d0 := d0)
        ((SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q)).relative t)
        (Section6.planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A') =
      PlowDimPlanePointOracle.pullbackSubfieldAffineFlat
        (K := K) (F := F) (d0 := d0) (s.relative t) A' := by
  rw [SubfieldAffineFlat.coordIdentity_relative, Section6.planeOracleFlatOracle,
    ← PlowDimPlanePointOracle.pullbackSubfieldAffineFlat_relative]

omit [DecidableEq F] [Fintype Fˣ] in
/--
The flat-indexed surface on the identity represented flat is the original
represented plane-oracle surface.
-/
theorem plowDimPlaneOracleFlatSurface_coordIdentity
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0) :
    plowDimPlaneOracleFlatSurface
        (K := K) (F := F) (d0 := d0)
        (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := m)) B A =
      plowDimPlanePointOracleSurface
        (K := K) (F := F) (m := m) (d0 := d0) B A := by
  simp [plowDimPlaneOracleFlatSurface,
    PlowDimPlanePointOracle.pullbackSubfieldAffineFlat_coordIdentity]

omit [DecidableEq F] [Fintype Fˣ] in
/--
The fixed-core patched surface is the identity-flat instance of the
flat-indexed plane-oracle surface.
-/
theorem plowDimLemma9FixedCorePatchedSurface_eq_coordIdentityFlatSurface
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F) :
    plowDimLemma9FixedCorePatchedSurface
        (K := K) (F := F) (m := m) (d0 := d0) B A c =
      plowDimPlaneOracleFlatSurface
        (K := K) (F := F) (d0 := d0)
        (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := m)) B
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := m) (d0 := d0) B A c) := by
  rw [plowDimLemma9FixedCorePatchedSurface_eq_planePointOracleSurface]
  rw [plowDimPlaneOracleFlatSurface_coordIdentity]

omit [Fintype Fˣ] in
/--
The fixed-core patched surface satisfies `FlatGeometry`, given flat-indexed geometry `data`
and stability of the patched oracle on the identity flat: apply the flat-indexed geometry
theorem and transport across the identity-flat identification.
-/
theorem fixedCorePatchedFlatGeometry_of_flatIndexedGeometryData
    (data : PlowDimPlaneOracleFlatIndexedGeometryData K F d0)
    (hm2 : 2 ≤ m)
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d0)
    (c : PlanePointFixedCore F)
    (hstable :
      data.Stable
        (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := m)) B
        (deterministicPlanePointOracleOfSpacePointAtCorePatched
          (K := K) (F := F) (m := m) (d0 := d0) B A c)) :
    FlatGeometry K F d0 m
      (plowDimLemma9FixedCorePatchedSurface
        (K := K) (F := F) (m := m) (d0 := d0) B A c) := by
  have hflat :
      FlatGeometry K F d0 m
        (plowDimPlaneOracleFlatSurface
          (K := K) (F := F) (d0 := d0)
          (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := m)) B
          (deterministicPlanePointOracleOfSpacePointAtCorePatched
            (K := K) (F := F) (m := m) (d0 := d0) B A c)) :=
    data.flatGeometry hm2
      (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := m)) B
      (deterministicPlanePointOracleOfSpacePointAtCorePatched
        (K := K) (F := F) (m := m) (d0 := d0) B A c)
      hstable
  rw [plowDimLemma9FixedCorePatchedSurface_eq_coordIdentityFlatSurface]
  exact hflat

end

end
end PCP.MRLowDegree
