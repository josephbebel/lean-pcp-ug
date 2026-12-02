import UniqueGames.KMS.ExplicitGame.CatalogueData
import UniqueGames.KMS.ExplicitGame.Data
import UniqueGames.KMS.Raw.Conflict

/-!
# Edge table of the explicit game on the normalized catalogue

In the Khot–Minzer–Safra (KMS) reduction, the explicit target game has the normalized candidate
catalogue `rawCandidateCanonicalCodeDataCatalogue` of a source table as vertex list. This file
applies the Boolean constraint-map scan `rawCandidateConstraintMapsFromDirectScan?` to every
ordered pair of catalogue entries and emits the same edge-table blobs as the direct serializer
`canonicalCatalogueDirectDataEdgeTableBits`. The definitions take no proofs about the source and
choose no vertex type, finite equivalence or quotient numbering. On a source satisfying the
regularity conditions the resulting encoding equals `canonicalCatalogueDirectEncoding`
(`rawCanonicalDataEncoding_eq_directEncoding`).
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open DKKMS
open ExecutableCandidateEnumeration
open ExecutableExplicitGame
open ExecutableSourceEncoding
open ExecutableSourceEncoding.Raw
open ExecutableRowReduction
open SourceEncoding
open TransitiveGame

/-! ## Pairwise constraint blobs -/

/-- The constraint blob of the ordered pair `(u, v)` of entries of a catalogue list: empty for no
edge, tag `[true]` and the map for a 1-to-1 constraint, tag `[true, true]` and the two maps for a
2-to-2 constraint. -/
def rawCanonicalDataConstraintBitsOf
    {n m ell k : ℕ} (T : SourceTable n m)
    (catalogue : List (RawCanonicalCode m k))
    (u v : Fin catalogue.length) :
    List Bool :=
  match rawCandidateConstraintMapsFromDirectScan? (ell := ell) (k := k) T
      (catalogue.get u) (catalogue.get v) with
  | none => wirePair [] []
  | some (.inl σ) => wirePair [true] (encodeFinFun σ)
  | some (.inr (π₁, π₂)) =>
      wirePair [true, true] (wirePair (encodeFinFun π₁) (encodeFinFun π₂))

/-- `rawCanonicalDataConstraintBitsOf` on the normalized catalogue of `T`. -/
def rawCanonicalDataConstraintBits
    {n m ell k : ℕ} (T : SourceTable n m)
    (u v : Fin (rawCandidateCanonicalCodeDataCatalogue (ell := ell) (k := k) T).length) :
    List Bool :=
  rawCanonicalDataConstraintBitsOf (ell := ell) (k := k) T
    (rawCandidateCanonicalCodeDataCatalogue (ell := ell) (k := k) T) u v

/-- The complete edge table over a catalogue list: the blobs of all ordered pairs, laid out along
`finProdFinEquiv`. -/
def rawCanonicalDataEdgeTableBitsOf
    {n m ell k : ℕ} (T : SourceTable n m)
    (catalogue : List (RawCanonicalCode m k)) : List Bool :=
  let L := catalogue.length
  encodeBlobs
    (List.ofFn fun i : Fin (L * L) =>
      rawCanonicalDataConstraintBitsOf (ell := ell) (k := k) T catalogue
        (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

/-- The complete edge table over the normalized catalogue of `T`. -/
def rawCanonicalDataEdgeTableBits
    {n m ell k : ℕ} (T : SourceTable n m) : List Bool :=
  rawCanonicalDataEdgeTableBitsOf (ell := ell) (k := k) T
    (rawCandidateCanonicalCodeDataCatalogue (ell := ell) (k := k) T)

/-- The target bit string: the catalogue length, `2 ^ ell` and `2 ^ (ell - 1)` in unary, then the
edge table. -/
def rawCanonicalDataEncoding
    {n m ell k : ℕ} (T : SourceTable n m) : List Bool :=
  let L := (rawCandidateCanonicalCodeDataCatalogue (ell := ell) (k := k) T).length
  wirePair (DKKMS.unary L)
    (wirePair (DKKMS.unary (2 ^ ell))
      (wirePair (DKKMS.unary (2 ^ (ell - 1)))
        (rawCanonicalDataEdgeTableBits (ell := ell) (k := k) T)))

/-! ## Agreement with the direct serializer -/

theorem rawCanonicalDataEdgeTableBits_eq
    {n m ell k : ℕ} (T : SourceTable n m)
    (hcard : ∀ e : Fin m, (sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (sourceTableVarsFinset T e ∩ sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈ sourceTableVarsFinset T e)).card = 5)
    (hcat : rawCandidateCanonicalCodeDataCatalogue (ell := ell) (k := k) T =
      rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T hcard hthin hdegree) :
    rawCanonicalDataEdgeTableBits (ell := ell) (k := k) T =
      canonicalCatalogueDirectDataEdgeTableBits (ell := ell) (k := k) T
        hcard hthin hdegree := by
  unfold rawCanonicalDataEdgeTableBits
  rw [hcat]
  unfold rawCanonicalDataEdgeTableBitsOf canonicalCatalogueDirectDataEdgeTableBits
  apply congrArg encodeBlobs
  apply congrArg List.ofFn
  funext i
  rfl

theorem rawCanonicalDataEncoding_eq_dataEncoding
    {n m ell k : ℕ} (T : SourceTable n m)
    (hcard : ∀ e : Fin m, (sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (sourceTableVarsFinset T e ∩ sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈ sourceTableVarsFinset T e)).card = 5)
    :
    rawCanonicalDataEncoding (ell := ell) (k := k) T =
      canonicalCatalogueDirectDataEncoding (ell := ell) (k := k) T hcard hthin hdegree := by
  have hcat := rawCandidateCanonicalCodeDataCatalogue_eq
    (ell := ell) (k := k) T hcard hthin hdegree
  have hlen := congrArg List.length hcat
  have hedge := rawCanonicalDataEdgeTableBits_eq
    T hcard hthin hdegree hcat
  simp only [rawCanonicalDataEncoding, canonicalCatalogueDirectDataEncoding]
  rw [hlen, hedge]
  rfl

/-- On a source table satisfying the regularity conditions, and for `1 ≤ ell`, the target bit
string on the normalized catalogue equals `canonicalCatalogueDirectEncoding`. -/
theorem rawCanonicalDataEncoding_eq_directEncoding
    {n m ell k : ℕ} (T : SourceTable n m)
    (hcard : ∀ e : Fin m, (sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (sourceTableVarsFinset T e ∩ sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈ sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) :
    rawCanonicalDataEncoding (ell := ell) (k := k) T =
      canonicalCatalogueDirectEncoding (ell := ell) (k := k) T
        hcard hthin hdegree := by
  calc
    rawCanonicalDataEncoding (ell := ell) (k := k) T =
        canonicalCatalogueDirectDataEncoding (ell := ell) (k := k) T
          hcard hthin hdegree :=
      rawCanonicalDataEncoding_eq_dataEncoding T hcard hthin hdegree
    _ = canonicalCatalogueDirectEncoding (ell := ell) (k := k) T
          hcard hthin hdegree :=
      canonicalCatalogueDirectDataEncoding_eq_directEncoding
        T hcard hthin hdegree hell

end ComputationalEncoding
end UniqueGames.KMS
