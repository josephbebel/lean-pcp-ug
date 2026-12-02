import PCP.MRLowDegree.Section9.Claim91.Statements
import PCP.MRLowDegree.Section9.FlatIndexedTransport
import PCP.MRLowDegree.Section6.FlatListProduction

/-!
# Claim 9.1.1 applied to the Section 6 patched point word

The proof of Lemma 6.1 in Moshkovitz–Raz, *Sub-constant error low degree test of
almost-linear size*, applies `Claim1[k]` to a modified (patched) point word.  This file
connects the universal `Claim1[k]` statement of Section 9 to that word: formally, the modified
chart surface is the identity-flat instance of the flat-indexed plane-oracle surface
(`claim1At_planeOracleFlatCanonicalPatchedSurface`).  It also proves that two-flat stability
passes to the patched word (`planeOracleFlatCanonicalPatchedWord_coordIdentity_stable`).
-/

namespace PCP.MRLowDegree
section
open PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.ReedMuller PCP.MRLowDegree.Section9 PCP.MRLowDegree.ReedMuller

noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ]

namespace Section9

omit [Fintype Fˣ] in
/--
Universal Claim1 gives Claim1 for the Section 6 patched point word.

In the paper, Lemma 6.1 patches the point oracle and then applies the decoding claim to that
modified oracle.  This theorem is the flat-indexed formal version of that application.
-/
theorem claim1At_planeOracleFlatCanonicalPatchedSurface
    {q m d0 : ℕ}
    (hClaim1 : PlaneOracleClaim1At (K := K) (F := F) q d0)
    (s : SubfieldAffineFlat K F q m)
    (B : ManifoldAmbient F m → F)
    (A : PlowDimPlanePointOracle K F m d0)
    (hdegree_lt_one :
      ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (hPatchedStable :
      PlowDimPlaneOracleStableOnTwoFlatRestrictions
        (K := K) (F := F) (d0 := d0)
        (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q))
        (PCP.MRLowDegree.Section6.planeOracleFlatCanonicalPatchedWord
          (K := K) (F := F) (d0 := d0) s B hdegree_lt_one)
        (PCP.MRLowDegree.Section6.planeOracleFlatOracle
          (K := K) (F := F) (d0 := d0) s A)) :
    Claim1 K F
      (PCP.MRLowDegree.Section6.planeOracleFlatCanonicalPatchedSurface
        (K := K) (F := F) (d0 := d0) s B A hdegree_lt_one) d0 := by
  classical
  let B' : ManifoldAmbient F q → F :=
    PCP.MRLowDegree.Section6.planeOracleFlatCanonicalPatchedWord
      (K := K) (F := F) (d0 := d0) s B hdegree_lt_one
  let A' : PlowDimPlanePointOracle K F q d0 :=
    PCP.MRLowDegree.Section6.planeOracleFlatOracle (K := K) (F := F) (d0 := d0) s A
  have hClaim1Identity :
      Claim1 K F
        (plowDimPlaneOracleFlatSurface
          (K := K) (F := F) (d0 := d0)
          (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q))
          B' A') d0 := by
    exact
      hClaim1
        (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q))
        B' A' hPatchedStable
  rw [plowDimPlaneOracleFlatSurface_coordIdentity] at hClaim1Identity
  change Claim1 K F
    (PCP.MRLowDegree.Section6.planeOracleFlatCanonicalPatchedSurface
      (K := K) (F := F) (d0 := d0) s B A hdegree_lt_one) d0
  exact hClaim1Identity

omit [Fintype K] [Fintype F] [DecidableEq F] [Fintype Fˣ] in
/--
The flat-indexed plane oracle pulled back to the coordinate identity flat and
then to a represented two-flat `t` agrees with the original oracle pulled back
to the composed relative flat `s.relative t`.

This is the oracle-identity ingredient for
`planeOracleFlatCanonicalPatchedWord_coordIdentity_stable`: it lets a base
witness for `s.relative t` be reused verbatim as a base witness for the
identity-flat instance of `planeOracleFlatOracle s A'` restricted to `t`.
-/
theorem planeOracleFlatOracle_pullback_coordIdentity_relative
    {q m d0 : ℕ}
    (s : SubfieldAffineFlat K F q m)
    (A : PlowDimPlanePointOracle K F m d0)
    (t : SubfieldAffineFlat K F 2 q) :
    PlowDimPlanePointOracle.pullbackSubfieldAffineFlat
        (K := K) (F := F) (d0 := d0)
        ((SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q)).relative t)
        (PCP.MRLowDegree.Section6.planeOracleFlatOracle
          (K := K) (F := F) (d0 := d0) s A) =
      PlowDimPlanePointOracle.pullbackSubfieldAffineFlat
        (K := K) (F := F) (d0 := d0) (s.relative t) A := by
  rw [SubfieldAffineFlat.coordIdentity_relative]
  rw [PCP.MRLowDegree.Section6.planeOracleFlatOracle]
  rw [← PlowDimPlanePointOracle.pullbackSubfieldAffineFlat_relative]

omit [Fintype Fˣ] in
/--
**Stability of the patched word.**

For every represented flat `s`, point word `B'`, plane oracle `A'`, and degree
hypothesis, two-flat stability of `(s, B', A')` implies two-flat stability
of the identity-flat instance of the Section 6 patched word and pulled-back
plane oracle.  The point word does not occur in the base witness (only the
pulled-back oracle constrains the local polynomial,
`PlowDimPlaneOracleFlatIndexedBaseWitness`), so the patched word is
irrelevant; and the identity-flat pullback reduces to the
`s.relative t` pullback by
`planeOracleFlatOracle_pullback_coordIdentity_relative`, so the given base
witness for `s.relative t` is reused field by field.

This is the `hPatchedStable` hypothesis of `lemma9_1_planePoint_highDegree_decoding`, so
`planeVsPoint_soundness_decoding` and `subspaceVsPoint_soundness_decoding` do not assume it.
-/
theorem planeOracleFlatCanonicalPatchedWord_coordIdentity_stable
    {q m d0 : ℕ}
    (s : SubfieldAffineFlat K F q m)
    (B' : ManifoldAmbient F m → F)
    (A' : PlowDimPlanePointOracle K F m d0)
    (hdeg : ((2 * (q - 1) * d0 : ℕ) : ℝ) / (Fintype.card F : ℝ) < 1)
    (hstable :
      PlowDimPlaneOracleStableOnTwoFlatRestrictions
        (K := K) (F := F) (d0 := d0) s B' A') :
    PlowDimPlaneOracleStableOnTwoFlatRestrictions
      (K := K) (F := F) (d0 := d0)
      (SubfieldAffineFlat.coordIdentity (K := K) (F := F) (k := q))
      (PCP.MRLowDegree.Section6.planeOracleFlatCanonicalPatchedWord
        (K := K) (F := F) (d0 := d0) s B' hdeg)
      (PCP.MRLowDegree.Section6.planeOracleFlatOracle
        (K := K) (F := F) (d0 := d0) s A') := by
  intro t
  obtain ⟨data⟩ := hstable t
  refine ⟨{ witness := data.witness, degree_le := data.degree_le, local_eq := ?_ }⟩
  intro sample hbad
  rw [planeOracleFlatOracle_pullback_coordIdentity_relative]
  exact data.local_eq sample hbad

end Section9

end

end
end PCP.MRLowDegree
