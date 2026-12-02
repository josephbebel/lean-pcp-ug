import UniqueGames.KMS.Candidate.Enumeration
import UniqueGames.KMS.Raw.Conflict
import UniqueGames.KMS.Block.GameRealization
import UniqueGames.KMS.Transitive.Bundled
import UniqueGames.KMS.Transitive.Encoding

/-!
# KMS: the explicitly indexed game

The raw candidate scan is a presentation of a vertex, rather than a vertex catalogue: different
generating tables can span the same local subspace.  `UniqueGames.KMS.Candidate.Enumeration`
closes those tables and removes duplicate codes.  This file turns the resulting ordered catalogue
into a literal finite vertex index `Fin L`, defines two games on it, and relates them to the
global-block game of the KMS reduction:

* `canonicalCatalogueGame`: the global-block game transported along the catalogue equivalence
  `canonicalCatalogueVertexEquiv`;
* `canonicalCatalogueDirectGame`: the game whose edges are computed by the Boolean direct scan
  `rawCandidateConstraintMapsFromDirectScan?` on catalogue codes.

The two games agree up to vertex-dependent color relabelings, and so have the same `JDelta`
colorings (`canonicalCatalogueDirectBundledHasJDeltaColoring_iff`).  The finite equivalence is
used only in the correctness proof; the index itself is the catalogue order.  The bit encodings
`canonicalCatalogueEncoding` and `canonicalCatalogueDirectEncoding` of the two games are defined at
the end.
-/

namespace UniqueGames.KMS
namespace ExecutableExplicitGame

open ComputationalEncoding
open ConstantRegime
open DKKMS
open DKKMS.ThreeLin
open ExecutableCandidateEnumeration
open ExecutableColorEncoding
open ExecutableRowReduction
open ExecutableSourceEncoding
open GlobalColoring
open OuterPoints
open SourceEncoding
open TransitiveGame

noncomputable section
open Classical

/-! ## The catalogue as a finite index -/

/-- The `i`-th code of the vertex catalogue `rawCandidateCanonicalCodeCatalogue`. -/
def canonicalCatalogueCodeAt
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (i : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length) :
    LocalCharacteristicGlobalBlockVertexCode
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) k :=
  (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T hcard hthin hdegree).get i

theorem canonicalCatalogueCodeAt_mem
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (i : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length) :
    canonicalCatalogueCodeAt T hcard hthin hdegree i ∈
      (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
        hcard hthin hdegree).toFinset := by
  exact List.mem_toFinset.mpr (List.get_mem _ i)

theorem canonicalCatalogueCodeAt_decode_exists
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (i : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length) :
    ∃ x : GlobalBlockVertex
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k,
      localCharacteristicGlobalBlockVertexDecode?
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k
          (canonicalCatalogueCodeAt T hcard hthin hdegree i) = some x := by
  have hmem := canonicalCatalogueCodeAt_mem T hcard hthin hdegree i
  rw [rawCandidateCanonicalCodeCatalogue_toFinset T hcard hthin hdegree] at hmem
  rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
  refine ⟨x, ?_⟩
  rw [← hx]
  simp

/-- The global-block vertex decoded from the `i`-th catalogue code (every catalogue code decodes,
by `canonicalCatalogueCodeAt_decode_exists`). -/
noncomputable def canonicalCatalogueVertexAt
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (i : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length) :
    GlobalBlockVertex
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k :=
  Classical.choose (canonicalCatalogueCodeAt_decode_exists T hcard hthin hdegree i)

theorem canonicalCatalogueVertexAt_spec
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (i : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length) :
    localCharacteristicGlobalBlockVertexDecode?
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k
          (canonicalCatalogueCodeAt T hcard hthin hdegree i) =
      some (canonicalCatalogueVertexAt T hcard hthin hdegree i) := by
  exact Classical.choose_spec (canonicalCatalogueCodeAt_decode_exists T hcard hthin hdegree i)

/-- The catalogue position of the code of a global-block vertex `x`. -/
def canonicalCatalogueIndexOf
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (x : GlobalBlockVertex
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k) :
    Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length :=
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  let code := localCharacteristicGlobalBlockVertexEncode I x
  ⟨(rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).idxOf code, by
    have hmem : code ∈
        (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
          hcard hthin hdegree).toFinset := by
      rw [rawCandidateCanonicalCodeCatalogue_toFinset T hcard hthin hdegree]
      exact localCharacteristicGlobalBlockVertexEncode_mem_codeImage I x
    exact List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hmem)⟩

theorem canonicalCatalogueIndexOf_get
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (x : GlobalBlockVertex
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k) :
    canonicalCatalogueCodeAt T hcard hthin hdegree
        (canonicalCatalogueIndexOf T hcard hthin hdegree x) =
      localCharacteristicGlobalBlockVertexEncode
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) x := by
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  let code := localCharacteristicGlobalBlockVertexEncode I x
  have hmem : code ∈
      (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
        hcard hthin hdegree).toFinset := by
    rw [rawCandidateCanonicalCodeCatalogue_toFinset T hcard hthin hdegree]
    exact localCharacteristicGlobalBlockVertexEncode_mem_codeImage I x
  have hidx : List.idxOf code
      (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
        hcard hthin hdegree) <
      (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
        hcard hthin hdegree).length :=
    List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hmem)
  exact List.getElem_idxOf hidx

theorem canonicalCatalogueVertexAt_indexOf
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (x : GlobalBlockVertex
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k) :
    canonicalCatalogueVertexAt T hcard hthin hdegree
        (canonicalCatalogueIndexOf T hcard hthin hdegree x) = x := by
  have hspec := canonicalCatalogueVertexAt_spec T hcard hthin hdegree
    (canonicalCatalogueIndexOf T hcard hthin hdegree x)
  rw [canonicalCatalogueIndexOf_get T hcard hthin hdegree x] at hspec
  simpa using hspec.symm

theorem canonicalCatalogueCode_eq_encode_vertex
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (i : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length) :
    localCharacteristicGlobalBlockVertexEncode
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
        (canonicalCatalogueVertexAt T hcard hthin hdegree i) =
      canonicalCatalogueCodeAt T hcard hthin hdegree i := by
  have hmem := canonicalCatalogueCodeAt_mem T hcard hthin hdegree i
  rw [rawCandidateCanonicalCodeCatalogue_toFinset T hcard hthin hdegree] at hmem
  rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
  have hxdecode :
      localCharacteristicGlobalBlockVertexDecode?
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k
          (canonicalCatalogueCodeAt T hcard hthin hdegree i) = some x := by
    rw [← hx]
    simp
  have hdecode := canonicalCatalogueVertexAt_spec T hcard hthin hdegree i
  have heq : x = canonicalCatalogueVertexAt T hcard hthin hdegree i :=
    Option.some.inj (hxdecode.symm.trans hdecode)
  subst x
  exact hx

theorem canonicalCatalogueIndexOf_index
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (i : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length) :
    canonicalCatalogueIndexOf T hcard hthin hdegree
        (canonicalCatalogueVertexAt T hcard hthin hdegree i) = i := by
  have hcode := canonicalCatalogueCode_eq_encode_vertex T hcard hthin hdegree i
  let l := rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
    hcard hthin hdegree
  have hnodup : l.Nodup := List.nodup_dedup _
  have hidx := List.get_idxOf hnodup i
  apply Fin.ext
  simpa [canonicalCatalogueIndexOf, canonicalCatalogueCodeAt, l, hcode] using hidx

/-- The catalogue order as a bijection between `Fin L` (`L` the catalogue length) and the
global-block vertices. -/
def canonicalCatalogueVertexEquiv
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5) :
    Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length ≃
      GlobalBlockVertex
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k where
  toFun := canonicalCatalogueVertexAt T hcard hthin hdegree
  invFun := canonicalCatalogueIndexOf T hcard hthin hdegree
  left_inv := canonicalCatalogueIndexOf_index T hcard hthin hdegree
  right_inv := canonicalCatalogueVertexAt_indexOf T hcard hthin hdegree

/-! ## The indexed game and its complete output table -/

/-- The constraint between catalogue vertices `u` and `v`, evaluated by the local-characteristic
edge evaluator `localCharacteristicGlobalBlockGameConstraintCode?` on their codes. -/

def canonicalCatalogueConstraint?
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (u v : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length) :
    Option (Constraint (2 ^ ell) (2 ^ (ell - 1))) :=
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  constraintDecodeOption?
    (localCharacteristicGlobalBlockGameConstraintCode?
      (I := I) I.regular.thin hell
      (canonicalCatalogueCodeAt T hcard hthin hdegree u)
      (canonicalCatalogueCodeAt T hcard hthin hdegree v))

/-! ## The direct edge scan on the normalized catalogue

The catalogue code is itself a valid raw presentation: its local component is already the row
span characteristic table.  The Boolean direct scan can therefore be applied to catalogue entries
without choosing a representative presentation.  The theorems below relate the direct scan to the
global-block game on validated source tables.
-/

/-- The constraint code between catalogue vertices `u` and `v` computed by the Boolean direct scan
`rawCandidateConstraintMapsFromDirectScan?`, with each map written as a finite-function code. -/

def canonicalCatalogueConstraintCodeDirect?
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (u v : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length) :
    Option (ConstraintCode (2 ^ ell) (2 ^ (ell - 1))) := by
  let left : RawCandidateCode m k := canonicalCatalogueCodeAt T hcard hthin hdegree u
  let right : RawCandidateCode m k := canonicalCatalogueCodeAt T hcard hthin hdegree v
  exact match rawCandidateConstraintMapsFromDirectScan? T left right with
  | none => none
  | some (.inl σ) => some (.inl (finFunctionEncode (2 ^ ell) (2 ^ ell) σ))
  | some (.inr (π₁, π₂)) =>
      some (.inr (finFunctionEncode (2 ^ ell) (2 ^ (ell - 1)) π₁,
        finFunctionEncode (2 ^ ell) (2 ^ (ell - 1)) π₂))

/-- The constraint between catalogue vertices `u` and `v` decoded from the direct scan. -/
def canonicalCatalogueDirectConstraint?
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (u v : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length) :
    Option (Constraint (2 ^ ell) (2 ^ (ell - 1))) :=
  constraintDecodeOption?
    (canonicalCatalogueConstraintCodeDirect? T hcard hthin hdegree u v)

theorem canonicalCatalogueCodeAt_raw_valid
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (i : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length) :
    rawLegitimateHeader? T k
        (canonicalCatalogueCodeAt T hcard hthin hdegree i).1 = true ∧
      rawLocalBlockSpanValidDirect? (ell := ell) T
        (canonicalCatalogueCodeAt T hcard hthin hdegree i).1
        (canonicalCatalogueCodeAt T hcard hthin hdegree i).2 = true := by
  let l := rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
    hcard hthin hdegree
  have hmem : canonicalCatalogueCodeAt T hcard hthin hdegree i ∈ l := by
    exact List.get_mem _ i
  have hmem' : canonicalCatalogueCodeAt T hcard hthin hdegree i ∈
      rawCandidateCanonicalCodeList (ell := ell) (k := k) T hcard hthin hdegree := by
    exact (List.mem_dedup.mp hmem)
  rcases List.mem_map.mp hmem' with ⟨candidate, hcand, hcanon⟩
  have hraw := (mem_rawCandidateCodes_iff T hcard candidate).mp hcand
  have hfirst :
      (rawCandidateCanonicalCode T hcard hthin hdegree candidate.1 candidate.2).1 =
        candidate.1 := by
    dsimp [rawCandidateCanonicalCode]
    funext e
    simp [finsetBits, bitsFinset]
  have hsecond :
      (rawCandidateCanonicalCode T hcard hthin hdegree candidate.1 candidate.2).2 =
        rowSpanCharacteristicBits (rawLocalSubspaceGeneratorRowsDirect k candidate.2) := by
    rfl
  have hheader : rawLegitimateHeader? T k
      (canonicalCatalogueCodeAt T hcard hthin hdegree i).1 = true := by
    rw [← hcanon]
    rw [hfirst]
    exact hraw.1
  have hvalid : rawLocalBlockSpanValid? (ell := ell) T candidate.1
      (rowSpanCharacteristicBits (rawLocalSubspaceGeneratorRowsDirect k candidate.2)) = true := by
    apply (rawLocalBlockSpanValid?_iff_localCharacteristicDecode_ne_none
      T hcard hthin hdegree candidate.1 hraw.1 _).2
    have hx := rawCandidateVertexOfValid T hcard hthin hdegree
      candidate.1 candidate.2 hraw.1 hraw.2
    have hencode := rawCandidateCanonicalCode_eq_localCharacteristicGlobalBlockVertexEncode
      T hcard hthin hdegree candidate.1 candidate.2 hraw.1 hraw.2
    have hcanonical :
        rawCandidateCanonicalCode T hcard hthin hdegree candidate.1 candidate.2 =
          (candidate.1, rowSpanCharacteristicBits
            (rawLocalSubspaceGeneratorRowsDirect k candidate.2)) := by
      apply Prod.ext
      · funext e
        simp [rawCandidateCanonicalCode, finsetBits, bitsFinset]
      · rfl
    have hcode :
        (candidate.1, rowSpanCharacteristicBits
            (rawLocalSubspaceGeneratorRowsDirect k candidate.2)) =
          localCharacteristicGlobalBlockVertexEncode
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
            (rawCandidateVertexOfValid T hcard hthin hdegree candidate.1 candidate.2
              hraw.1 hraw.2) :=
      hcanonical.symm.trans hencode
    have hdecodeEq := congrArg
      (fun z => localCharacteristicGlobalBlockVertexDecode?
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree) ell k z)
      hcode
    intro hnone
    have hdecode := localCharacteristicGlobalBlockVertexDecode?_encode
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree)
      (rawCandidateVertexOfValid T hcard hthin hdegree candidate.1 candidate.2
        hraw.1 hraw.2)
    have hbad :
        (some (rawCandidateVertexOfValid T hcard hthin hdegree candidate.1 candidate.2
          hraw.1 hraw.2) : Option (GlobalBlockVertex
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k)) =
          none :=
      (hdecodeEq.trans hdecode).symm.trans hnone
    cases hbad
  have hdirect : rawLocalBlockSpanValidDirect? (ell := ell) T candidate.1
      (rowSpanCharacteristicBits (rawLocalSubspaceGeneratorRowsDirect k candidate.2)) = true := by
    rw [rawLocalBlockSpanValidDirect?_eq_raw T candidate.1
      (rawLocalSupport_card_of_rawLegitimateHeader T hcard candidate.1 hraw.1)]
    exact hvalid
  constructor
  · rw [← hcanon]
    rw [hfirst]
    exact hraw.1
  · rw [← hcanon]
    rw [hfirst, hsecond]
    exact hdirect

/-- The color equivalence `rawCandidateColorEquivOfValid` of the `i`-th catalogue code, which
relates the raw color coordinates of the code to those of the global-block vertex it decodes to. -/
noncomputable def canonicalCatalogueRawColorEquiv
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (i : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length) :
    Fin (2 ^ ell) ≃ Fin (2 ^ ell) := by
  let code : RawCandidateCode m k := canonicalCatalogueCodeAt T hcard hthin hdegree i
  have hvalid := canonicalCatalogueCodeAt_raw_valid T hcard hthin hdegree i
  have hsupport : (rawLocalSupport T code.1).card = 3 * k :=
    rawLocalSupport_card_of_rawLegitimateHeader T hcard code.1 hvalid.1
  have hspan : rawLocalBlockSpanValid? (ell := ell) T code.1 code.2 = true := by
    rw [← rawLocalBlockSpanValidDirect?_eq_raw T code.1 hsupport]
    exact hvalid.2
  exact rawCandidateColorEquivOfValid T hcard hthin hdegree
    code.1 code.2 hvalid.1 hspan

/-- The maps computed by the direct scan are those of the global-block constraint between the
decoded vertices, relabeled by the candidate-dependent color equivalences and a permutation of the
quotient alphabet.  The color numbering of the global-block game is not identified with the
catalogue numbering. -/

theorem canonicalCatalogueConstraintMapsDirect?_semanticTransport
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (u v : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length)
    (raw : RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1)))
    (hdirect : rawCandidateConstraintMapsFromDirectScan? T
      (canonicalCatalogueCodeAt T hcard hthin hdegree u)
      (canonicalCatalogueCodeAt T hcard hthin hdegree v) = some raw) :
    ∃ (c : Constraint (2 ^ ell) (2 ^ (ell - 1)))
      (quotient : Equiv.Perm (Fin (2 ^ (ell - 1)))),
      globalBlockGameConstraint
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
          hell
          (canonicalCatalogueVertexAt T hcard hthin hdegree u)
          (canonicalCatalogueVertexAt T hcard hthin hdegree v) = some c ∧
        (∀ a b,
          rawConstraintMapsAccepts? raw a b = true ↔
            accepts
              (relabelConstraint
                (rawCandidateColorEquivOfValid T hcard hthin hdegree
                  (canonicalCatalogueCodeAt T hcard hthin hdegree u).1
                  (canonicalCatalogueCodeAt T hcard hthin hdegree u).2
                  (canonicalCatalogueCodeAt_raw_valid T hcard hthin hdegree u).1
                  (by
                    rw [← rawLocalBlockSpanValidDirect?_eq_raw T
                      (canonicalCatalogueCodeAt T hcard hthin hdegree u).1
                      (rawLocalSupport_card_of_rawLegitimateHeader T hcard
                        (canonicalCatalogueCodeAt T hcard hthin hdegree u).1
                        (canonicalCatalogueCodeAt_raw_valid T hcard hthin hdegree u).1)]
                    exact (canonicalCatalogueCodeAt_raw_valid T hcard hthin hdegree u).2)).symm
                (rawCandidateColorEquivOfValid T hcard hthin hdegree
                  (canonicalCatalogueCodeAt T hcard hthin hdegree v).1
                  (canonicalCatalogueCodeAt T hcard hthin hdegree v).2
                  (canonicalCatalogueCodeAt_raw_valid T hcard hthin hdegree v).1
                  (by
                    rw [← rawLocalBlockSpanValidDirect?_eq_raw T
                      (canonicalCatalogueCodeAt T hcard hthin hdegree v).1
                      (rawLocalSupport_card_of_rawLegitimateHeader T hcard
                        (canonicalCatalogueCodeAt T hcard hthin hdegree v).1
                        (canonicalCatalogueCodeAt_raw_valid T hcard hthin hdegree v).1)]
                    exact (canonicalCatalogueCodeAt_raw_valid T hcard hthin hdegree v).2)).symm
                quotient c) a b) := by
  let left : RawCandidateCode m k := canonicalCatalogueCodeAt T hcard hthin hdegree u
  let right : RawCandidateCode m k := canonicalCatalogueCodeAt T hcard hthin hdegree v
  have hleftAll := canonicalCatalogueCodeAt_raw_valid T hcard hthin hdegree u
  have hrightAll := canonicalCatalogueCodeAt_raw_valid T hcard hthin hdegree v
  have hleftHeader : rawLegitimateHeader? T k left.1 = true := by
    simpa [left] using hleftAll.1
  have hrightHeader : rawLegitimateHeader? T k right.1 = true := by
    simpa [right] using hrightAll.1
  have hleftSupport : (rawLocalSupport T left.1).card = 3 * k :=
    rawLocalSupport_card_of_rawLegitimateHeader T hcard left.1 hleftHeader
  have hrightSupport : (rawLocalSupport T right.1).card = 3 * k :=
    rawLocalSupport_card_of_rawLegitimateHeader T hcard right.1 hrightHeader
  have hleftValid : rawLocalBlockSpanValid? (ell := ell) T left.1 left.2 = true := by
    rw [← rawLocalBlockSpanValidDirect?_eq_raw T left.1 hleftSupport]
    simpa [left] using hleftAll.2
  have hrightValid : rawLocalBlockSpanValid? (ell := ell) T right.1 right.2 = true := by
    rw [← rawLocalBlockSpanValidDirect?_eq_raw T right.1 hrightSupport]
    simpa [right] using hrightAll.2
  have hrawCode :
      rawCandidateConstraintMapsFromDirectScan? T left right = some raw := by
    simpa [left, right] using hdirect
  have hscanEq := rawCandidateConstraintMapsFromDirectScan?_eq_of_card (ell := ell) T left right
  have heval : rawCandidateConstraintMapsFromScan? (ell := ell) T left right =
      some raw := by
    rw [← hscanEq]
    exact hrawCode
  have htransport := rawCandidateConstraintMapsFromScan?_semanticTransport_of_valid
    T hcard hthin hdegree hell left right hleftHeader hleftValid
      hrightHeader hrightValid raw heval
  dsimp at htransport
  rcases htransport with ⟨c, quotient, hgame, haccept⟩
  have hleftVertex :
      rawCandidateVertexOfValid T hcard hthin hdegree left.1 left.2
          hleftHeader hleftValid = canonicalCatalogueVertexAt T hcard hthin hdegree u := by
    apply Option.some.inj
    exact (rawCandidateVertexOfValid_decode T hcard hthin hdegree left.1 left.2
      hleftHeader hleftValid).symm.trans
      (canonicalCatalogueVertexAt_spec T hcard hthin hdegree u)
  have hrightVertex :
      rawCandidateVertexOfValid T hcard hthin hdegree right.1 right.2
          hrightHeader hrightValid = canonicalCatalogueVertexAt T hcard hthin hdegree v := by
    apply Option.some.inj
    exact (rawCandidateVertexOfValid_decode T hcard hthin hdegree right.1 right.2
      hrightHeader hrightValid).symm.trans
      (canonicalCatalogueVertexAt_spec T hcard hthin hdegree v)
  refine ⟨c, quotient, ?_, ?_⟩
  · simpa [left, right, hleftVertex, hrightVertex] using hgame
  · simpa [left, right] using haccept

/-- A one-to-one map from the direct scan becomes a permutation after relabeling its source and
target colors. -/

theorem canonicalCatalogueDirectOneToOneMap_relabel
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (u v : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length)
    (σ : Fin (2 ^ ell) → Fin (2 ^ ell))
    (hdirect : rawCandidateConstraintMapsFromDirectScan? T
      (canonicalCatalogueCodeAt T hcard hthin hdegree u)
      (canonicalCatalogueCodeAt T hcard hthin hdegree v) = some (.inl σ)) :
    ∃ (source target : Fin (2 ^ ell) ≃ Fin (2 ^ ell))
      (semantic : Equiv.Perm (Fin (2 ^ ell))),
      ∀ a, target (σ a) = semantic (source a) := by
  let left : RawCandidateCode m k := canonicalCatalogueCodeAt T hcard hthin hdegree u
  let right : RawCandidateCode m k := canonicalCatalogueCodeAt T hcard hthin hdegree v
  have hleftAll := canonicalCatalogueCodeAt_raw_valid T hcard hthin hdegree u
  have hrightAll := canonicalCatalogueCodeAt_raw_valid T hcard hthin hdegree v
  have hleftHeader : rawLegitimateHeader? T k left.1 = true := by
    simpa [left] using hleftAll.1
  have hrightHeader : rawLegitimateHeader? T k right.1 = true := by
    simpa [right] using hrightAll.1
  have hleftSupport : (rawLocalSupport T left.1).card = 3 * k :=
    rawLocalSupport_card_of_rawLegitimateHeader T hcard left.1 hleftHeader
  have hrightSupport : (rawLocalSupport T right.1).card = 3 * k :=
    rawLocalSupport_card_of_rawLegitimateHeader T hcard right.1 hrightHeader
  have hleftValid : rawLocalBlockSpanValid? (ell := ell) T left.1 left.2 = true := by
    rw [← rawLocalBlockSpanValidDirect?_eq_raw T left.1 hleftSupport]
    simpa [left] using hleftAll.2
  have hrightValid : rawLocalBlockSpanValid? (ell := ell) T right.1 right.2 = true := by
    rw [← rawLocalBlockSpanValidDirect?_eq_raw T right.1 hrightSupport]
    simpa [right] using hrightAll.2
  have hscan : rawCandidateConstraintMapsFromScan? (ell := ell) T left right =
      some (.inl σ) := by
    rw [← rawCandidateConstraintMapsFromDirectScan?_eq_of_card (ell := ell) T left right]
    simpa [left, right] using hdirect
  by_cases hdiagonal : rawCandidatePairCodeEq? left right = true
  · have hσ : (fun a : Fin (2 ^ ell) => a) = σ := by
      have hscanDiag :
          (some (.inl (fun a : Fin (2 ^ ell) => a)) :
            Option (RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1)))) =
            some (.inl σ) := by
        have hscan' := hscan
        simp only [rawCandidateConstraintMapsFromScan?, dite_eq_left hleftHeader,
          dite_eq_left hleftValid, dite_eq_left hrightHeader, dite_eq_left hrightValid] at hscan'
        rw [dite_eq_left hdiagonal] at hscan'
        exact hscan'
      exact Sum.inl.inj (Option.some.inj hscanDiag)
    refine ⟨1, 1, 1, ?_⟩
    intro a
    rw [← hσ]
    rfl
  · by_cases hOneRaw :
      rawOneToOneRankTestOfCard T left.1 left.2 right.1 right.2 = true
    · have hbranch := rawCandidateConstraintMapsFromScan?_oneToOne_relabel_of_valid
        T hcard hthin hdegree ell left right
        hleftHeader hleftValid hrightHeader hrightValid hdiagonal hOneRaw
      dsimp at hbranch
      rcases hbranch with ⟨rawMap, htable, hpoint⟩
      have hrawEq : rawMap = σ := by
        apply Sum.inl.inj
        apply Option.some.inj
        exact htable.symm.trans hscan
      have hleftU : bitsFinset left.1 ∈
          legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
        (rawLegitimateHeader?_iff T hcard left.1).1 hleftHeader
      have hrightU : bitsFinset right.1 ∈
          legitTuples (ExecutableSourceEncoding.Raw.sourceTableToThreeLin T hcard) k :=
        (rawLegitimateHeader?_iff T hcard right.1).1 hrightHeader
      have hleftCount :
          (rawBlockSpanSideColorCodes T left.1 hleftSupport left.2).length = 2 ^ ell :=
        rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
          left.1 hleftU hleftSupport left.2 hleftValid
      have hrightCount :
          (rawBlockSpanSideColorCodes T right.1 hrightSupport right.2).length = 2 ^ ell :=
        rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
          right.1 hrightU hrightSupport right.2 hrightValid
      let source : Fin (2 ^ ell) ≃ Fin (2 ^ ell) :=
        (rawBlockSpanSideColorGlobalEquivOfValid T hcard hthin hdegree
          left.1 left.2 hleftHeader hleftValid hleftSupport hleftCount).trans
          (globalBlockColorEquivFin
            (rawCandidateVertexOfValid T hcard hthin hdegree left.1 left.2
              hleftHeader hleftValid))
      let target : Fin (2 ^ ell) ≃ Fin (2 ^ ell) :=
        (rawBlockSpanSideColorGlobalEquivOfValid T hcard hthin hdegree
          right.1 right.2 hrightHeader hrightValid hrightSupport hrightCount).trans
          (globalBlockColorEquivFin
            (rawCandidateVertexOfValid T hcard hthin hdegree right.1 right.2
              hrightHeader hrightValid))
      let x := rawCandidateVertexOfValid T hcard hthin hdegree
        left.1 left.2 hleftHeader hleftValid
      let y := rawCandidateVertexOfValid T hcard hthin hdegree
        right.1 right.2 hrightHeader hrightValid
      have hOne : blockOneToOne x.2 y.2 := by
        have hleftDecode := rawCandidateVertexOfValid_decode T hcard hthin hdegree
          left.1 left.2 hleftHeader hleftValid
        have hrightDecode := rawCandidateVertexOfValid_decode T hcard hthin hdegree
          right.1 right.2 hrightHeader hrightValid
        have hiff := rawOneToOneRankTestOfCard_iff_blockOneToOne T hcard hthin hdegree
          left.1 hleftHeader left.2 right.1 hrightHeader right.2
          (by simpa [x] using hleftDecode)
          (by simpa [y] using hrightDecode)
        exact hiff.1 hOneRaw
      let semantic : Equiv.Perm (Fin (2 ^ ell)) :=
        globalBlockOneToOnePermCanonical
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
          hOne
      refine ⟨source, target, semantic, ?_⟩
      intro a
      have hpoint' : ∀ a b,
          rawConstraintMapsAccepts? (n := 2 ^ ell) (t := 2 ^ (ell - 1))
            (.inl rawMap) a b = true ↔
          accepts (relabelConstraint source.symm target.symm
            (1 : Equiv.Perm (Fin (2 ^ (ell - 1)))) (.oneToOne semantic)) a b := by
        simpa [source, target, semantic, x, y] using hpoint
      have hacc := (hpoint' a
        (target.symm (semantic (source a)))).2
        ((accepts_relabelConstraint_iff source.symm target.symm
          (1 : Equiv.Perm (Fin (2 ^ (ell - 1)))) (.oneToOne semantic)
          a (target.symm (semantic (source a)))).2 (by simp [accepts]))
      have hmap : rawMap a = target.symm (semantic (source a)) := by
        simpa [rawConstraintMapsAccepts?] using hacc
      have hmap' : target (rawMap a) = semantic (source a) := by
        rw [hmap]
        simp
      rw [hrawEq] at hmap'
      exact hmap'
    · by_cases hTwoRaw :
          rawTwoToTwoRankTestOfCard T left.1 left.2 right.1 right.2 = true
      · have hnone : rawCandidateConstraintMapsFromScan? (ell := ell) T left right =
            none := by
          have hbranch := rawCandidateConstraintMapsFromScan?_twoToTwo_relabel_of_valid
            T hcard hthin hdegree ell hell left right
            hleftHeader hleftValid hrightHeader hrightValid hdiagonal hOneRaw hTwoRaw
          dsimp at hbranch
          rcases hbranch with ⟨leftMap, rightMap, htable, _⟩
          have hbad :
              some (.inr (leftMap, rightMap) :
                RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1))) = some (.inl σ) :=
            htable.symm.trans hscan
          cases hbad
        cases hnone.symm.trans hscan
      · have hnone : rawCandidateConstraintMapsFromScan? (ell := ell) T left right =
            none := by
          have hscan' := hscan
          simp only [rawCandidateConstraintMapsFromScan?, dite_eq_left hleftHeader,
            dite_eq_left hleftValid, dite_eq_left hrightHeader, dite_eq_left hrightValid,
            dite_eq_right hdiagonal, dite_eq_right hOneRaw, dite_eq_right hTwoRaw] at hscan'
          cases hscan'
        cases hnone.symm.trans hscan

/-- The one-to-one code from the direct scan decodes to a permutation (the transported semantic
map); this is the validity fact used by the explicit edge decoder. -/

theorem canonicalCatalogueDirectOneToOneCode_decode
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (u v : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length)
    (σ : Fin (2 ^ ell) → Fin (2 ^ ell))
    (hdirect : rawCandidateConstraintMapsFromDirectScan? T
      (canonicalCatalogueCodeAt T hcard hthin hdegree u)
      (canonicalCatalogueCodeAt T hcard hthin hdegree v) = some (.inl σ)) :
    ∃ (rawPerm : Equiv.Perm (Fin (2 ^ ell))),
      constraintDecode? (n := 2 ^ ell) (t := 2 ^ (ell - 1))
          (.inl (finFunctionEncode (2 ^ ell) (2 ^ ell) σ) :
            ConstraintCode (2 ^ ell) (2 ^ (ell - 1))) =
        some (.oneToOne rawPerm) := by
  obtain ⟨source, target, semantic, hrel⟩ :=
    canonicalCatalogueDirectOneToOneMap_relabel T hcard hthin hdegree hell u v σ hdirect
  let rawPerm : Equiv.Perm (Fin (2 ^ ell)) :=
    (source.trans semantic).trans target.symm
  have hσ : σ = rawPerm := by
    funext a
    apply target.injective
    rw [hrel a]
    simp [rawPerm]
  refine ⟨rawPerm, ?_⟩
  have hcode : finFunctionEncode (2 ^ ell) (2 ^ ell) σ =
      permutationEncode (2 ^ ell) rawPerm := by
    rw [hσ]
    rfl
  rw [hcode]
  change (permutationDecode? (2 ^ ell) (permutationEncode (2 ^ ell) rawPerm)).map
      Constraint.oneToOne = some (.oneToOne rawPerm)
  rw [permutationDecode?_encode]
  rfl

/-- Post-composition by a finite permutation preserves two-to-one fibers. -/

theorem isTwoToOne_comp_perm_post
    {n t : ℕ} (q : Equiv.Perm (Fin t))
    (π : Fin n → Fin t) (hπ : isTwoToOne π) :
    isTwoToOne (q ∘ π) := by
  intro g
  calc
    (Finset.univ.filter (fun s => (q ∘ π) s = g)).card =
        (Finset.univ.filter (fun s => π s = q.symm g)).card := by
      apply Finset.card_bij'
        (fun s _ => s) (fun s _ => s)
      · intro s hs
        have hs' := (Finset.mem_filter.mp hs).2
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        apply q.injective
        simpa [Function.comp_def] using hs'
      · intro s hs
        have hs' := (Finset.mem_filter.mp hs).2
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa [Function.comp_def] using congrArg q hs'
      · intro s hs
        rfl
      · intro s hs
        rfl
    _ = 2 := hπ (q.symm g)

theorem isTwoToOne_of_relabel
    {n t : ℕ} (source : Equiv.Perm (Fin n))
    (quotient : Equiv.Perm (Fin t))
    (raw semantic : Fin n → Fin t)
    (hrel : ∀ i, quotient (raw (source.symm i)) = semantic i)
    (hsemantic : isTwoToOne semantic) :
    isTwoToOne raw := by
  have hraw : raw = quotient.symm ∘ semantic ∘ source := by
    funext a
    apply quotient.injective
    have h := hrel (source a)
    simpa [Function.comp_def] using h
  rw [hraw]
  exact isTwoToOne_comp_perm_post quotient.symm
    (semantic ∘ source) (isTwoToOne_comp_perm source semantic hsemantic)

theorem constraintDecode_inl_accepts_iff
    {n t : ℕ} (σ : Fin n → Fin n) (d : Constraint n t)
    (h : constraintDecode? (n := n) (t := t)
      (.inl (finFunctionEncode n n σ) : ConstraintCode n t) = some d) :
    ∀ a b, accepts d a b ↔ σ a = b := by
  simp only [constraintDecode?] at h
  cases hd : permutationDecode? n (finFunctionEncode n n σ) with
  | none =>
      rw [hd] at h
      simp at h
  | some p =>
      rw [hd] at h
      have hpd : Constraint.oneToOne p = d := Option.some.inj h
      have hfun : finFunctionDecode? n n (finFunctionEncode n n σ) = some σ :=
        finFunctionDecode?_encode n n σ
      have hperm := hd
      rw [permutationDecode?, hfun] at hperm
      change (if hbij : Function.Bijective σ then
        some (Equiv.ofBijective σ hbij) else none) = some p at hperm
      by_cases hbij : Function.Bijective σ
      · rw [dite_eq_left hbij] at hperm
        have hEq := Option.some.inj hperm
        have hpa : ∀ a, p a = σ a := by
          intro a
          have ha := congrArg (fun e : Equiv.Perm (Fin n) => e a) hEq
          simpa using ha.symm
        intro a b
        rw [← hpd]
        simp [accepts, hpa]
      · rw [dite_eq_right hbij] at hperm
        simp at hperm

theorem constraintDecode_inr_accepts_iff
    {n t : ℕ} (π₁ π₂ : Fin n → Fin t) (d : Constraint n t)
    (h : constraintDecode? (n := n) (t := t)
      (.inr (finFunctionEncode n t π₁, finFunctionEncode n t π₂) :
        ConstraintCode n t) = some d) :
    ∀ a b, accepts d a b ↔ π₁ a = π₂ b := by
  have hcanonical : constraintDecode? (n := n) (t := t)
      (.inr (finFunctionEncode n t π₁, finFunctionEncode n t π₂) :
        ConstraintCode n t) = some (.twoToTwo π₁ π₂) := by
    simpa [constraintEncode] using
      (constraintDecode?_encode
        (.twoToTwo (n := n) (t := t) π₁ π₂))
  have hd : d = .twoToTwo π₁ π₂ := Option.some.inj (h.symm.trans hcanonical)
  intro a b
  rw [hd]
  rfl

theorem canonicalCatalogueDirectConstraint_accepts_raw
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (u v : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length)
    (raw : RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1)))
    (d : Constraint (2 ^ ell) (2 ^ (ell - 1)))
    (hdirect : rawCandidateConstraintMapsFromDirectScan? T
      (canonicalCatalogueCodeAt T hcard hthin hdegree u)
      (canonicalCatalogueCodeAt T hcard hthin hdegree v) = some raw)
    (hconstraint : canonicalCatalogueDirectConstraint? T hcard hthin hdegree u v = some d) :
    ∀ a b, accepts d a b ↔ rawConstraintMapsAccepts? raw a b = true := by
  cases hraw : raw with
  | inl σ =>
      rw [hraw] at hdirect
      simp only [canonicalCatalogueDirectConstraint?,
        canonicalCatalogueConstraintCodeDirect?] at hconstraint
      rw [hdirect] at hconstraint
      have hdecode :
          constraintDecode? (n := 2 ^ ell) (t := 2 ^ (ell - 1))
              (.inl (finFunctionEncode (2 ^ ell) (2 ^ ell) σ) :
                ConstraintCode (2 ^ ell) (2 ^ (ell - 1))) = some d := by
        simpa [constraintDecodeOption?] using hconstraint
      intro a b
      rw [rawConstraintMapsAccepts?_eq_true_iff]
      exact constraintDecode_inl_accepts_iff σ d hdecode a b
  | inr maps =>
      rcases maps with ⟨π₁, π₂⟩
      rw [hraw] at hdirect
      simp only [canonicalCatalogueDirectConstraint?,
        canonicalCatalogueConstraintCodeDirect?] at hconstraint
      rw [hdirect] at hconstraint
      have hdecode :
          constraintDecode? (n := 2 ^ ell) (t := 2 ^ (ell - 1))
              (.inr (finFunctionEncode (2 ^ ell) (2 ^ (ell - 1)) π₁,
                finFunctionEncode (2 ^ ell) (2 ^ (ell - 1)) π₂) :
                ConstraintCode (2 ^ ell) (2 ^ (ell - 1))) = some d := by
        simpa [constraintDecodeOption?] using hconstraint
      intro a b
      rw [rawConstraintMapsAccepts?_eq_true_iff]
      exact constraintDecode_inr_accepts_iff π₁ π₂ d hdecode a b

theorem canonicalCatalogueDirectConstraint_transport
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (u v : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length)
    (raw : RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1)))
    (d : Constraint (2 ^ ell) (2 ^ (ell - 1)))
    (hdirect : rawCandidateConstraintMapsFromDirectScan? T
      (canonicalCatalogueCodeAt T hcard hthin hdegree u)
      (canonicalCatalogueCodeAt T hcard hthin hdegree v) = some raw)
    (hconstraint : canonicalCatalogueDirectConstraint? T hcard hthin hdegree u v = some d) :
    ∃ (c : Constraint (2 ^ ell) (2 ^ (ell - 1)))
      (quotient : Equiv.Perm (Fin (2 ^ (ell - 1)))),
      globalBlockGameConstraint
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
          hell
          (canonicalCatalogueVertexAt T hcard hthin hdegree u)
          (canonicalCatalogueVertexAt T hcard hthin hdegree v) = some c ∧
        (∀ a b,
          accepts d a b ↔
            accepts
              (relabelConstraint
                (canonicalCatalogueRawColorEquiv T hcard hthin hdegree u).symm
                (canonicalCatalogueRawColorEquiv T hcard hthin hdegree v).symm
                quotient c) a b) := by
  obtain ⟨c, quotient, hgame, haccept⟩ :=
    canonicalCatalogueConstraintMapsDirect?_semanticTransport
      T hcard hthin hdegree hell u v raw hdirect
  refine ⟨c, quotient, hgame, ?_⟩
  intro a b
  have hraw := haccept a b
  have hdecode := canonicalCatalogueDirectConstraint_accepts_raw
    T hcard hthin hdegree u v raw d hdirect hconstraint a b
  simpa [canonicalCatalogueRawColorEquiv] using hdecode.trans hraw

/-- The kind (one-to-one or two-to-two) of a valid constraint is determined by the cardinality of
its accepted fibres; so two valid constraints related by endpoint and quotient permutations have
the same kind. -/

theorem sameKind_of_valid_accepts_relabel
    {n t : ℕ} (hn : 0 < n)
    {d c : Constraint n t}
    (hd : validConstraint d) (hc : validConstraint c)
    (source target : Equiv.Perm (Fin n)) (quotient : Equiv.Perm (Fin t))
    (h : ∀ a b, accepts d a b ↔
      accepts (relabelConstraint source target quotient c) a b) :
    sameKind d c := by
  cases d with
  | oneToOne σ =>
      cases c with
      | oneToOne τ => simp [sameKind]
      | twoToTwo π₁ π₂ =>
          have hright : isTwoToOne (quotient ∘ π₂ ∘ target.symm) := by
            exact isTwoToOne_comp_perm target.symm (quotient ∘ π₂)
              (isTwoToOne_comp_perm_post quotient π₂ hc.2)
          let a : Fin n := ⟨0, hn⟩
          have hleftCard :
              (Finset.univ.filter
                (fun b => accepts (.oneToOne (t := t) σ) a b)).card = 1 := by
            have hset :
                Finset.univ.filter
                  (fun b => accepts (.oneToOne (t := t) σ) a b) =
                  ({σ a} : Finset (Fin n)) := by
              apply Finset.ext
              intro b
              rw [Finset.mem_filter]
              simp only [Finset.mem_univ, true_and, Finset.mem_singleton,
                accepts]
              exact eq_comm
            rw [hset, Finset.card_singleton]
          have hrightCard :
              (Finset.univ.filter
                (fun b => accepts
                  (relabelConstraint source target quotient
                    (.twoToTwo π₁ π₂)) a b)).card = 2 := by
            have hset :
                Finset.univ.filter
                    (fun b => accepts
                      (relabelConstraint source target quotient
                        (.twoToTwo π₁ π₂)) a b) =
                  Finset.univ.filter
                    (fun b => (quotient ∘ π₂ ∘ target.symm) b =
                      quotient (π₁ (source.symm a))) := by
              apply Finset.ext
              intro b
              rw [Finset.mem_filter, Finset.mem_filter]
              simp only [Finset.mem_univ, true_and]
              change
                quotient (π₁ (source.symm a)) =
                    quotient (π₂ (target.symm b)) ↔
                  (quotient ∘ π₂ ∘ target.symm) b =
                    quotient (π₁ (source.symm a))
              simp [Function.comp_def]
              exact eq_comm
            rw [hset]
            simpa [Function.comp_def] using
              hright (quotient (π₁ (source.symm a)))
          have hEq :
              (Finset.univ.filter
                (fun b => accepts (.oneToOne (t := t) σ) a b)).card =
                (Finset.univ.filter
                  (fun b => accepts
                    (relabelConstraint source target quotient
                      (.twoToTwo π₁ π₂)) a b)).card := by
            congr 1
            apply Finset.ext
            intro b
            rw [Finset.mem_filter, Finset.mem_filter]
            simp only [Finset.mem_univ, true_and]
            exact h a b
          rw [hleftCard, hrightCard] at hEq
          omega
  | twoToTwo π₁ π₂ =>
      cases c with
      | oneToOne σ =>
          have hleft : isTwoToOne π₂ := hd.2
          let a : Fin n := ⟨0, hn⟩
          have hleftCard :
              (Finset.univ.filter
                (fun b => accepts (.twoToTwo π₁ π₂) a b)).card = 2 := by
            have hEq :
                (Finset.univ.filter
                    (fun b => accepts (.twoToTwo π₁ π₂) a b)) =
                  (Finset.univ.filter (fun b => π₂ b = π₁ a)) := by
              apply Finset.ext
              intro b
              rw [Finset.mem_filter, Finset.mem_filter]
              simp only [Finset.mem_univ, true_and, accepts]
              exact eq_comm
            rw [hEq]
            simpa using hleft (π₁ a)
          have hrightCard :
              (Finset.univ.filter
                (fun b => accepts
                  (relabelConstraint source target quotient
                    (.oneToOne (t := t) σ)) a b)).card = 1 := by
            have hset :
                Finset.univ.filter
                    (fun b => accepts
                      (relabelConstraint source target quotient
                        (.oneToOne (t := t) σ)) a b) =
                  {target (σ (source.symm a))} := by
              apply Finset.ext
              intro b
              rw [Finset.mem_filter]
              simp only [Finset.mem_univ, true_and, Finset.mem_singleton]
              change target (σ (source.symm a)) = b ↔
                b = target (σ (source.symm a))
              exact eq_comm
            rw [hset, Finset.card_singleton]
          have hEq :
              (Finset.univ.filter
                (fun b => accepts (.twoToTwo π₁ π₂) a b)).card =
                (Finset.univ.filter
                  (fun b => accepts
                    (relabelConstraint source target quotient
                      (.oneToOne (t := t) σ)) a b)).card := by
            congr 1
            apply Finset.ext
            intro b
            rw [Finset.mem_filter, Finset.mem_filter]
            simp only [Finset.mem_univ, true_and]
            exact h a b
          rw [hleftCard, hrightCard] at hEq
          omega
      | twoToTwo τ₁ τ₂ => simp [sameKind]

theorem sameKind_symm {n t : ℕ} {c d : Constraint n t}
    (h : sameKind c d) : sameKind d c := by
  cases c <;> cases d <;> simp [sameKind] at h ⊢

theorem sameKind_trans {n t : ℕ} {c d e : Constraint n t}
    (hcd : sameKind c d) (hde : sameKind d e) : sameKind c e := by
  cases c <;> cases d <;> cases e <;> simp [sameKind] at hcd hde ⊢

theorem canonicalCatalogueDirectConstraint_accepts_semantic
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (u v : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length)
    {d c : Constraint (2 ^ ell) (2 ^ (ell - 1))}
    (quotient : Equiv.Perm (Fin (2 ^ (ell - 1))))
    (hiff : ∀ a b, accepts d a b ↔
      accepts
        (relabelConstraint
          (canonicalCatalogueRawColorEquiv T hcard hthin hdegree u).symm
          (canonicalCatalogueRawColorEquiv T hcard hthin hdegree v).symm
          quotient c) a b) :
    ∀ a b, accepts d a b ↔
      accepts c
        (canonicalCatalogueRawColorEquiv T hcard hthin hdegree u a)
        (canonicalCatalogueRawColorEquiv T hcard hthin hdegree v b) := by
  intro a b
  exact (hiff a b).trans (by
    simpa using
      (accepts_relabelConstraint_iff
        (canonicalCatalogueRawColorEquiv T hcard hthin hdegree u).symm
        (canonicalCatalogueRawColorEquiv T hcard hthin hdegree v).symm
        quotient c a b))

/-- The two-to-two code from the direct scan decodes to a valid pair of two-to-one maps. -/

theorem canonicalCatalogueDirectTwoToTwoCode_valid
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (u v : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length)
    (π₁ π₂ : Fin (2 ^ ell) → Fin (2 ^ (ell - 1)))
    (hdirect : rawCandidateConstraintMapsFromDirectScan? T
      (canonicalCatalogueCodeAt T hcard hthin hdegree u)
      (canonicalCatalogueCodeAt T hcard hthin hdegree v) =
        some (.inr (π₁, π₂))) :
    ∃ (c : Constraint (2 ^ ell) (2 ^ (ell - 1))),
      constraintDecode? (n := 2 ^ ell) (t := 2 ^ (ell - 1))
          (.inr (finFunctionEncode (2 ^ ell) (2 ^ (ell - 1)) π₁,
            finFunctionEncode (2 ^ ell) (2 ^ (ell - 1)) π₂) :
            ConstraintCode (2 ^ ell) (2 ^ (ell - 1))) = some c ∧
        validConstraint c := by
  let left : RawCandidateCode m k := canonicalCatalogueCodeAt T hcard hthin hdegree u
  let right : RawCandidateCode m k := canonicalCatalogueCodeAt T hcard hthin hdegree v
  have hleftAll := canonicalCatalogueCodeAt_raw_valid T hcard hthin hdegree u
  have hrightAll := canonicalCatalogueCodeAt_raw_valid T hcard hthin hdegree v
  have hleftHeader : rawLegitimateHeader? T k left.1 = true := by
    simpa [left] using hleftAll.1
  have hrightHeader : rawLegitimateHeader? T k right.1 = true := by
    simpa [right] using hrightAll.1
  have hleftSupport : (rawLocalSupport T left.1).card = 3 * k :=
    rawLocalSupport_card_of_rawLegitimateHeader T hcard left.1 hleftHeader
  have hrightSupport : (rawLocalSupport T right.1).card = 3 * k :=
    rawLocalSupport_card_of_rawLegitimateHeader T hcard right.1 hrightHeader
  have hleftValid : rawLocalBlockSpanValid? (ell := ell) T left.1 left.2 = true := by
    rw [← rawLocalBlockSpanValidDirect?_eq_raw T left.1 hleftSupport]
    simpa [left] using hleftAll.2
  have hrightValid : rawLocalBlockSpanValid? (ell := ell) T right.1 right.2 = true := by
    rw [← rawLocalBlockSpanValidDirect?_eq_raw T right.1 hrightSupport]
    simpa [right] using hrightAll.2
  have hscan : rawCandidateConstraintMapsFromScan? (ell := ell) T left right =
      some (.inr (π₁, π₂)) := by
    rw [← rawCandidateConstraintMapsFromDirectScan?_eq_of_card (ell := ell) T left right]
    simpa [left, right] using hdirect
  have hdiagonal : rawCandidatePairCodeEq? left right ≠ true := by
    intro hdiag
    have hscan' := hscan
    simp only [rawCandidateConstraintMapsFromScan?, dite_eq_left hleftHeader,
      dite_eq_left hleftValid, dite_eq_left hrightHeader, dite_eq_left hrightValid] at hscan'
    rw [dite_eq_left hdiag] at hscan'
    cases hscan'
  have hOneRaw : ¬ rawOneToOneRankTestOfCard T left.1 left.2 right.1 right.2 = true := by
    intro hOne
    have hbranch := rawCandidateConstraintMapsFromScan?_oneToOne_relabel_of_valid
      T hcard hthin hdegree ell left right
      hleftHeader hleftValid hrightHeader hrightValid hdiagonal hOne
    dsimp at hbranch
    rcases hbranch with ⟨rawMap, htable, _⟩
    have hbad :
        some (.inl rawMap : RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1))) =
          some (.inr (π₁, π₂)) := htable.symm.trans hscan
    cases hbad
  have hTwoRaw : rawTwoToTwoRankTestOfCard T left.1 left.2 right.1 right.2 = true := by
    by_contra hTwo
    have hscan' := hscan
    simp only [rawCandidateConstraintMapsFromScan?, dite_eq_left hleftHeader,
      dite_eq_left hleftValid, dite_eq_left hrightHeader, dite_eq_left hrightValid,
      dite_eq_right hdiagonal, dite_eq_right hOneRaw,
      dite_eq_right hTwo] at hscan'
    cases hscan'
  let hcommonCount :
      (rawTwoToTwoCommonSideColorCodes T left.1 right.1
        hleftSupport hrightSupport left.2 right.2).length = 2 ^ (ell - 1) :=
    rawTwoToTwoCommonSideColorCodes_length_eq_of_valid T hcard hthin hdegree hell
      left.1 left.2 right.1 right.2 hleftHeader hleftValid hrightHeader hrightValid
      hleftSupport hrightSupport hTwoRaw
  have htables := rawTwoToTwoColorIndexTables_relabel_of_valid
    T hcard hthin hdegree ell hell left.1 left.2 right.1 right.2
      hleftHeader hleftValid hrightHeader hrightValid hleftSupport hrightSupport
      (rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
        left.1 ((rawLegitimateHeader?_iff T hcard left.1).1 hleftHeader)
        hleftSupport left.2 hleftValid)
      (rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
        right.1 ((rawLegitimateHeader?_iff T hcard right.1).1 hrightHeader)
        hrightSupport right.2 hrightValid)
      hcommonCount hTwoRaw
  rcases htables with ⟨leftMap, rightMap, hleftTable, hrightTable, hleftRel, hrightRel⟩
  have hscanTables : rawCandidateConstraintMapsFromScan? (ell := ell) T left right =
      some (.inr (leftMap, rightMap)) := by
    simp [rawCandidateConstraintMapsFromScan?, hleftHeader, hleftValid,
      hrightHeader, hrightValid, hdiagonal, hOneRaw, hTwoRaw,
      hleftSupport, hrightSupport, hleftTable, hrightTable,
      (show (rawBlockSpanSideColorCodes T left.1 hleftSupport left.2).length =
        2 ^ ell from rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
          left.1 ((rawLegitimateHeader?_iff T hcard left.1).1 hleftHeader)
          hleftSupport left.2 hleftValid),
      (show (rawBlockSpanSideColorCodes T right.1 hrightSupport right.2).length =
        2 ^ ell from rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
          right.1 ((rawLegitimateHeader?_iff T hcard right.1).1 hrightHeader)
          hrightSupport right.2 hrightValid),
      hcommonCount]
  have hpair : (leftMap, rightMap) = (π₁, π₂) := by
    apply Sum.inr.inj
    apply Option.some.inj
    exact hscanTables.symm.trans hscan
  have hleftCount :
      (rawBlockSpanSideColorCodes T left.1 hleftSupport left.2).length = 2 ^ ell := by
    exact rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
      left.1 ((rawLegitimateHeader?_iff T hcard left.1).1 hleftHeader)
      hleftSupport left.2 hleftValid
  have hrightCount :
      (rawBlockSpanSideColorCodes T right.1 hrightSupport right.2).length = 2 ^ ell := by
    exact rawBlockSpanSideColorCodes_length_eq_of_valid T hcard hthin hdegree
      right.1 ((rawLegitimateHeader?_iff T hcard right.1).1 hrightHeader)
      hrightSupport right.2 hrightValid
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  let x := rawCandidateVertexOfValid T hcard hthin hdegree
    left.1 left.2 hleftHeader hleftValid
  let y := rawCandidateVertexOfValid T hcard hthin hdegree
    right.1 right.2 hrightHeader hrightValid
  let hTwo : blockTwoToTwo x.2 y.2 := by
    apply (rawTwoToTwoRankTestOfCard_iff_blockTwoToTwo T hcard hthin hdegree
      left.1 hleftHeader left.2 right.1 hrightHeader right.2
      (by
        simpa [x] using
          (rawCandidateVertexOfValid_decode T hcard hthin hdegree
            left.1 left.2 hleftHeader hleftValid))
      (by
        simpa [y] using
          (rawCandidateVertexOfValid_decode T hcard hthin hdegree
            right.1 right.2 hrightHeader hrightValid))).1
    exact hTwoRaw
  have hleftSemantic :
      isTwoToOne (globalBlockTwoToTwoScanFunctionLeft I I.regular.thin hell hTwo) := by
    rw [globalBlockTwoToTwoScanFunctionLeft_eq_canonical I I.regular.thin hell hTwo]
    exact (globalBlockTwoToTwoConstraint_valid I.regular.thin hell hTwo).1
  have hrightSemantic :
      isTwoToOne (globalBlockTwoToTwoScanFunctionRight I I.regular.thin hell hTwo) := by
    rw [globalBlockTwoToTwoScanFunctionRight_eq_canonical I I.regular.thin hell hTwo]
    exact (globalBlockTwoToTwoConstraint_valid I.regular.thin hell hTwo).2
  let sourceEquiv : Fin (2 ^ ell) ≃ Fin (2 ^ ell) :=
    (rawBlockSpanSideColorGlobalEquivOfValid T hcard hthin hdegree
      left.1 left.2 hleftHeader hleftValid hleftSupport hleftCount).trans
      (globalBlockColorEquivFin x)
  let targetEquiv : Fin (2 ^ ell) ≃ Fin (2 ^ ell) :=
    (rawBlockSpanSideColorGlobalEquivOfValid T hcard hthin hdegree
      right.1 right.2 hrightHeader hrightValid hrightSupport hrightCount).trans
      (globalBlockColorEquivFin y)
  let commonEquiv : Fin (2 ^ (ell - 1)) ≃ Fin (2 ^ (ell - 1)) :=
    (rawTwoToTwoCommonSideColorEquivOfValid T hcard hthin hdegree hell
      left.1 right.1 left.2 right.2 hleftHeader hleftValid hrightHeader hrightValid
      hleftSupport hrightSupport hcommonCount hTwoRaw).trans
      (aVertexCommonSideColorEquivFin I.regular.thin (globalBlockWitness x)
        (globalBlockWitness y) hell (globalBlockWitness_twoToTwo hTwo))
  have hleftMapValid : isTwoToOne leftMap :=
    isTwoToOne_of_relabel sourceEquiv commonEquiv
      leftMap (globalBlockTwoToTwoScanFunctionLeft I I.regular.thin hell hTwo)
      hleftRel hleftSemantic
  have hrightMapValid : isTwoToOne rightMap :=
    isTwoToOne_of_relabel targetEquiv commonEquiv
      rightMap (globalBlockTwoToTwoScanFunctionRight I I.regular.thin hell hTwo)
      hrightRel hrightSemantic
  have hπ₁ : isTwoToOne π₁ := by
    have hleftEq : leftMap = π₁ := congrArg Prod.fst hpair
    simpa [hleftEq] using hleftMapValid
  have hπ₂ : isTwoToOne π₂ := by
    have hrightEq : rightMap = π₂ := congrArg Prod.snd hpair
    simpa [hrightEq] using hrightMapValid
  refine ⟨.twoToTwo π₁ π₂, ?_, ?_⟩
  · simpa [constraintEncode] using
      (constraintDecode?_encode
        (.twoToTwo (n := 2 ^ ell) (t := 2 ^ (ell - 1)) π₁ π₂))
  · exact ⟨hπ₁, hπ₂⟩

theorem canonicalCatalogueDirectConstraint?_valid
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (u v : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length)
    {c : Constraint (2 ^ ell) (2 ^ (ell - 1))}
    (hc : canonicalCatalogueDirectConstraint? T hcard hthin hdegree u v = some c) :
    validConstraint c := by
  classical
  unfold canonicalCatalogueDirectConstraint? at hc
  cases hraw : rawCandidateConstraintMapsFromDirectScan? T
      (canonicalCatalogueCodeAt T hcard hthin hdegree u)
      (canonicalCatalogueCodeAt T hcard hthin hdegree v) with
  | none =>
      simp only [canonicalCatalogueConstraintCodeDirect?] at hc
      rw [hraw] at hc
      simp [constraintDecodeOption?] at hc
  | some maps =>
      cases maps with
      | inl σ =>
          have hdecode := canonicalCatalogueDirectOneToOneCode_decode
            T hcard hthin hdegree hell u v σ hraw
          rcases hdecode with ⟨rawPerm, hperm⟩
          have hc' :
              constraintDecodeOption? (n := 2 ^ ell) (t := 2 ^ (ell - 1))
                  (.inl (finFunctionEncode (2 ^ ell) (2 ^ ell) σ) :
                    ConstraintCode (2 ^ ell) (2 ^ (ell - 1))) = some c := by
            simp only [canonicalCatalogueConstraintCodeDirect?] at hc
            rw [hraw] at hc
            simpa [canonicalCatalogueConstraintCodeDirect?] using hc
          have hc'' :
              constraintDecode? (n := 2 ^ ell) (t := 2 ^ (ell - 1))
                  (.inl (finFunctionEncode (2 ^ ell) (2 ^ ell) σ) :
                    ConstraintCode (2 ^ ell) (2 ^ (ell - 1))) = some c := by
            simpa [constraintDecodeOption?] using hc'
          have heq : Constraint.oneToOne rawPerm = c :=
            Option.some.inj (hperm.symm.trans hc'')
          rw [← heq]
          trivial
      | inr maps =>
          rcases maps with ⟨π₁, π₂⟩
          have hvalid := canonicalCatalogueDirectTwoToTwoCode_valid
            T hcard hthin hdegree hell u v π₁ π₂ hraw
          rcases hvalid with ⟨cc, hdecode, hcc⟩
          have hc' :
              constraintDecodeOption? (n := 2 ^ ell) (t := 2 ^ (ell - 1))
                  (.inr (finFunctionEncode (2 ^ ell) (2 ^ (ell - 1)) π₁,
                    finFunctionEncode (2 ^ ell) (2 ^ (ell - 1)) π₂) :
                    ConstraintCode (2 ^ ell) (2 ^ (ell - 1))) = some c := by
            simp only [canonicalCatalogueConstraintCodeDirect?] at hc
            rw [hraw] at hc
            simpa [canonicalCatalogueConstraintCodeDirect?] using hc
          have hc'' :
              constraintDecode? (n := 2 ^ ell) (t := 2 ^ (ell - 1))
                  (.inr (finFunctionEncode (2 ^ ell) (2 ^ (ell - 1)) π₁,
                    finFunctionEncode (2 ^ ell) (2 ^ (ell - 1)) π₂) :
                    ConstraintCode (2 ^ ell) (2 ^ (ell - 1))) = some c := by
            simpa [constraintDecodeOption?] using hc'
          have heq : cc = c := Option.some.inj (hdecode.symm.trans hc'')
          rw [← heq]
          exact hcc

theorem canonicalCatalogueDirectConstraint?_diagonal
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (u : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length) :
    canonicalCatalogueDirectConstraint? T hcard hthin hdegree u u =
      some (.oneToOne (1 : Equiv.Perm (Fin (2 ^ ell)))) := by
  let code : RawCandidateCode m k := canonicalCatalogueCodeAt T hcard hthin hdegree u
  have hall := canonicalCatalogueCodeAt_raw_valid T hcard hthin hdegree u
  have hheader : rawLegitimateHeader? T k code.1 = true := by
    simpa [code] using hall.1
  have hsupport : (rawLocalSupport T code.1).card = 3 * k :=
    rawLocalSupport_card_of_rawLegitimateHeader T hcard code.1 hheader
  have hvalid : rawLocalBlockSpanValid? (ell := ell) T code.1 code.2 = true := by
    rw [← rawLocalBlockSpanValidDirect?_eq_raw T code.1 hsupport]
    simpa [code] using hall.2
  have hdiagonal : rawCandidatePairCodeEq? code code = true :=
    (rawCandidatePairCodeEq?_eq_true_iff code code).2 rfl
  have hscan : rawCandidateConstraintMapsFromScan? (ell := ell) T code code =
      some (.inl (fun i : Fin (2 ^ ell) => i)) := by
    simp [rawCandidateConstraintMapsFromScan?, hheader, hvalid, hdiagonal]
  have hdirect : rawCandidateConstraintMapsFromDirectScan? T code code =
      some (.inl (fun i : Fin (2 ^ ell) => i)) := by
    rw [rawCandidateConstraintMapsFromDirectScan?_eq_of_card (ell := ell) T code code]
    exact hscan
  have hcode : canonicalCatalogueConstraintCodeDirect? T hcard hthin hdegree u u =
      some (.inl (finFunctionEncode (2 ^ ell) (2 ^ ell)
        (fun i : Fin (2 ^ ell) => i))) := by
    simp [canonicalCatalogueConstraintCodeDirect?, code, hdirect]
  unfold canonicalCatalogueDirectConstraint?
  rw [hcode]
  have hdecode := constraintDecode?_encode
    (.oneToOne (n := 2 ^ ell) (t := 2 ^ (ell - 1))
      (1 : Equiv.Perm (Fin (2 ^ ell))))
  have hid : finFunctionEncode (2 ^ ell) (2 ^ ell)
      (fun i : Fin (2 ^ ell) => i) =
      finFunctionEncode (2 ^ ell) (2 ^ ell)
        (1 : Equiv.Perm (Fin (2 ^ ell))) := by
    congr 1
  rw [hid]
  simpa [constraintEncode, permutationEncode, constraintDecodeOption?] using hdecode

/-- Every edge of the global-block game between decoded catalogue vertices has a direct decoded
constraint.  This is the converse existence half of the edge correspondence; it lets the direct
edge table inherit the reverse and transitive witnesses of the global-block game. -/

theorem canonicalCatalogueDirectConstraint?_some_of_semantic
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (u v : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length)
    {c : Constraint (2 ^ ell) (2 ^ (ell - 1))}
    (hgame :
      globalBlockGameConstraint
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
          hell
          (canonicalCatalogueVertexAt T hcard hthin hdegree u)
          (canonicalCatalogueVertexAt T hcard hthin hdegree v) = some c) :
    ∃ d, canonicalCatalogueDirectConstraint? T hcard hthin hdegree u v = some d := by
  let left : RawCandidateCode m k := canonicalCatalogueCodeAt T hcard hthin hdegree u
  let right : RawCandidateCode m k := canonicalCatalogueCodeAt T hcard hthin hdegree v
  have hleftAll := canonicalCatalogueCodeAt_raw_valid T hcard hthin hdegree u
  have hrightAll := canonicalCatalogueCodeAt_raw_valid T hcard hthin hdegree v
  have hleftHeader : rawLegitimateHeader? T k left.1 = true := by
    simpa [left] using hleftAll.1
  have hrightHeader : rawLegitimateHeader? T k right.1 = true := by
    simpa [right] using hrightAll.1
  have hleftSupport : (rawLocalSupport T left.1).card = 3 * k :=
    rawLocalSupport_card_of_rawLegitimateHeader T hcard left.1 hleftHeader
  have hrightSupport : (rawLocalSupport T right.1).card = 3 * k :=
    rawLocalSupport_card_of_rawLegitimateHeader T hcard right.1 hrightHeader
  have hleftValid : rawLocalBlockSpanValid? (ell := ell) T left.1 left.2 = true := by
    rw [← rawLocalBlockSpanValidDirect?_eq_raw T left.1 hleftSupport]
    simpa [left] using hleftAll.2
  have hrightValid : rawLocalBlockSpanValid? (ell := ell) T right.1 right.2 = true := by
    rw [← rawLocalBlockSpanValidDirect?_eq_raw T right.1 hrightSupport]
    simpa [right] using hrightAll.2
  have hleftVertex :
      rawCandidateVertexOfValid T hcard hthin hdegree left.1 left.2
          hleftHeader hleftValid = canonicalCatalogueVertexAt T hcard hthin hdegree u := by
    apply Option.some.inj
    exact (rawCandidateVertexOfValid_decode T hcard hthin hdegree left.1 left.2
      hleftHeader hleftValid).symm.trans
      (canonicalCatalogueVertexAt_spec T hcard hthin hdegree u)
  have hrightVertex :
      rawCandidateVertexOfValid T hcard hthin hdegree right.1 right.2
          hrightHeader hrightValid = canonicalCatalogueVertexAt T hcard hthin hdegree v := by
    apply Option.some.inj
    exact (rawCandidateVertexOfValid_decode T hcard hthin hdegree right.1 right.2
      hrightHeader hrightValid).symm.trans
      (canonicalCatalogueVertexAt_spec T hcard hthin hdegree v)
  have hsome := rawCandidateConstraintMapsFromScan?_some_of_valid_of_gameConstraint
    T hcard hthin hdegree hell left right hleftHeader hleftValid
      hrightHeader hrightValid (by
        refine ⟨c, ?_⟩
        simpa [left, right, hleftVertex, hrightVertex] using hgame)
  rcases hsome with ⟨raw, hscan⟩
  have hdirect : rawCandidateConstraintMapsFromDirectScan? T left right = some raw := by
    rw [rawCandidateConstraintMapsFromDirectScan?_eq_of_card (ell := ell) T left right]
    exact hscan
  cases raw with
  | inl σ =>
      obtain ⟨rawPerm, hdecode⟩ :=
        canonicalCatalogueDirectOneToOneCode_decode
          T hcard hthin hdegree hell u v σ (by simpa [left, right] using hdirect)
      refine ⟨.oneToOne rawPerm, ?_⟩
      unfold canonicalCatalogueDirectConstraint?
      simp only [canonicalCatalogueConstraintCodeDirect?]
      rw [show canonicalCatalogueCodeAt T hcard hthin hdegree u = left by rfl,
        show canonicalCatalogueCodeAt T hcard hthin hdegree v = right by rfl]
      rw [hdirect]
      simpa [constraintDecodeOption?] using hdecode
  | inr maps =>
      rcases maps with ⟨π₁, π₂⟩
      obtain ⟨d, hdecode, _⟩ :=
        canonicalCatalogueDirectTwoToTwoCode_valid
          T hcard hthin hdegree hell u v π₁ π₂
          (by simpa [left, right] using hdirect)
      refine ⟨d, ?_⟩
      unfold canonicalCatalogueDirectConstraint?
      simp only [canonicalCatalogueConstraintCodeDirect?]
      rw [show canonicalCatalogueCodeAt T hcard hthin hdegree u = left by rfl,
        show canonicalCatalogueCodeAt T hcard hthin hdegree v = right by rfl]
      rw [hdirect]
      simpa [constraintDecodeOption?] using hdecode

theorem canonicalCatalogueDirectConstraint_transport_of_some
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (u v : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length)
    {d : Constraint (2 ^ ell) (2 ^ (ell - 1))}
    (hconstraint : canonicalCatalogueDirectConstraint? T hcard hthin hdegree u v = some d) :
    ∃ raw : RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1)),
      ∃ c, ∃ quotient : Equiv.Perm (Fin (2 ^ (ell - 1))),
        rawCandidateConstraintMapsFromDirectScan? T
            (canonicalCatalogueCodeAt T hcard hthin hdegree u)
            (canonicalCatalogueCodeAt T hcard hthin hdegree v) = some raw ∧
        globalBlockGameConstraint
            (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
            hell
            (canonicalCatalogueVertexAt T hcard hthin hdegree u)
            (canonicalCatalogueVertexAt T hcard hthin hdegree v) = some c ∧
        (∀ a b, accepts d a b ↔
          accepts
            (relabelConstraint
              (canonicalCatalogueRawColorEquiv T hcard hthin hdegree u).symm
              (canonicalCatalogueRawColorEquiv T hcard hthin hdegree v).symm
              quotient c) a b) := by
  let scan : Option (RawConstraintMaps (2 ^ ell) (2 ^ (ell - 1))) :=
    rawCandidateConstraintMapsFromDirectScan? T
      (canonicalCatalogueCodeAt T hcard hthin hdegree u)
      (canonicalCatalogueCodeAt T hcard hthin hdegree v)
  by_cases hraw : scan = none
  · have hnone : canonicalCatalogueDirectConstraint? T hcard hthin hdegree u v = none := by
      simp [canonicalCatalogueDirectConstraint?, canonicalCatalogueConstraintCodeDirect?, scan,
        hraw, constraintDecodeOption?]
    rw [hnone] at hconstraint
    cases hconstraint
  · obtain ⟨raw, hraw⟩ := Option.ne_none_iff_exists'.mp hraw
    have hraw' : rawCandidateConstraintMapsFromDirectScan? T
          (canonicalCatalogueCodeAt T hcard hthin hdegree u)
          (canonicalCatalogueCodeAt T hcard hthin hdegree v) = some raw := by
      simpa [scan] using hraw
    obtain ⟨c, quotient, hgame, hiff⟩ :=
      canonicalCatalogueDirectConstraint_transport
        T hcard hthin hdegree hell u v raw d hraw' hconstraint
    exact ⟨raw, c, quotient, hraw', hgame, hiff⟩

theorem canonicalCatalogueDirectConstraint_symmetric
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (u v : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length)
    {d : Constraint (2 ^ ell) (2 ^ (ell - 1))}
    (h : canonicalCatalogueDirectConstraint? T hcard hthin hdegree u v = some d) :
    ∃ d', canonicalCatalogueDirectConstraint? T hcard hthin hdegree v u = some d' ∧
      sameKind d d' ∧ ∀ {a b}, accepts d a b ↔ accepts d' b a := by
  obtain ⟨raw, c, quotient, hraw, hgame, hiff⟩ :=
    canonicalCatalogueDirectConstraint_transport_of_some
      T hcard hthin hdegree hell u v h
  obtain ⟨c', hgame', hcc, hsemiff⟩ :=
    globalBlockGameConstraint_symmetric
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
      hell hgame
  obtain ⟨d', hd'⟩ :=
    canonicalCatalogueDirectConstraint?_some_of_semantic
      T hcard hthin hdegree hell v u hgame'
  obtain ⟨raw', c'', quotient', hraw', hgame'', hiff'⟩ :=
    canonicalCatalogueDirectConstraint_transport_of_some
      T hcard hthin hdegree hell v u hd'
  have hcEq : c'' = c' := Option.some.inj (hgame''.symm.trans hgame')
  subst c''
  have hkdc := sameKind_of_valid_accepts_relabel
    (by positivity : 0 < 2 ^ ell)
    (canonicalCatalogueDirectConstraint?_valid T hcard hthin hdegree hell u v h)
    (globalBlockGameConstraint_valid
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
      hell hgame)
    (canonicalCatalogueRawColorEquiv T hcard hthin hdegree u).symm
    (canonicalCatalogueRawColorEquiv T hcard hthin hdegree v).symm
    quotient hiff
  have hkdpc := sameKind_of_valid_accepts_relabel
    (by positivity : 0 < 2 ^ ell)
    (canonicalCatalogueDirectConstraint?_valid T hcard hthin hdegree hell v u hd')
    (globalBlockGameConstraint_valid
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
      hell hgame')
    (canonicalCatalogueRawColorEquiv T hcard hthin hdegree v).symm
    (canonicalCatalogueRawColorEquiv T hcard hthin hdegree u).symm
    quotient' hiff'
  have hkind := sameKind_trans hkdc
    (sameKind_trans hcc (sameKind_symm hkdpc))
  have hsem1 := canonicalCatalogueDirectConstraint_accepts_semantic
    T hcard hthin hdegree u v quotient hiff
  have hsem2 := canonicalCatalogueDirectConstraint_accepts_semantic
    T hcard hthin hdegree v u quotient' hiff'
  refine ⟨d', hd', hkind, ?_⟩
  intro a b
  exact (hsem1 a b).trans
    ((hsemiff (a := canonicalCatalogueRawColorEquiv T hcard hthin hdegree u a)
      (b := canonicalCatalogueRawColorEquiv T hcard hthin hdegree v b)).trans
      (hsem2 b a).symm)

/-- Transitivity for the direct decoder, inherited from the global-block game.  The first edge is
one-to-one, as required by the transitive-game interface; the endpoint and intermediate color
equivalences transport the accepted-pair implication to the explicit coordinates. -/

theorem canonicalCatalogueDirectConstraint_transitive
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (u v w : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length)
    {σ : Equiv.Perm (Fin (2 ^ ell))}
    (hxy : canonicalCatalogueDirectConstraint? T hcard hthin hdegree u v =
      some (Constraint.oneToOne (n := 2 ^ ell) (t := 2 ^ (ell - 1)) σ))
    {d : Constraint (2 ^ ell) (2 ^ (ell - 1))}
    (hyz : canonicalCatalogueDirectConstraint? T hcard hthin hdegree v w =
      some d) :
    ∃ d', canonicalCatalogueDirectConstraint? T hcard hthin hdegree u w = some d' ∧
      sameKind d d' ∧
        ∀ {a b e},
          accepts (Constraint.oneToOne (n := 2 ^ ell) (t := 2 ^ (ell - 1)) σ) a b →
          accepts d b e → accepts d' a e := by
  obtain ⟨raw₁, c₁, quotient₁, hraw₁, hgame₁, hiff₁⟩ :=
    canonicalCatalogueDirectConstraint_transport_of_some
      T hcard hthin hdegree hell u v hxy
  obtain ⟨raw₂, c₂, quotient₂, hraw₂, hgame₂, hiff₂⟩ :=
    canonicalCatalogueDirectConstraint_transport_of_some
      T hcard hthin hdegree hell v w hyz
  have hk₁ := sameKind_of_valid_accepts_relabel
    (by positivity : 0 < 2 ^ ell)
    (canonicalCatalogueDirectConstraint?_valid T hcard hthin hdegree hell u v hxy)
    (globalBlockGameConstraint_valid
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
      hell hgame₁)
    (canonicalCatalogueRawColorEquiv T hcard hthin hdegree u).symm
    (canonicalCatalogueRawColorEquiv T hcard hthin hdegree v).symm
    quotient₁ hiff₁
  cases c₁ with
  | oneToOne τ =>
      obtain ⟨c₃, hgame₃, hkind₃, himp⟩ :=
        globalBlockGameConstraint_transitive
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
          hell hgame₁ hgame₂
      obtain ⟨d₃, hd₃⟩ :=
        canonicalCatalogueDirectConstraint?_some_of_semantic
          T hcard hthin hdegree hell u w hgame₃
      obtain ⟨raw₃, c₃', quotient₃, hraw₃, hgame₃', hiff₃⟩ :=
        canonicalCatalogueDirectConstraint_transport_of_some
          T hcard hthin hdegree hell u w hd₃
      have hc₃Eq : c₃' = c₃ := Option.some.inj (hgame₃'.symm.trans hgame₃)
      subst c₃'
      have hk₂ := sameKind_of_valid_accepts_relabel
        (by positivity : 0 < 2 ^ ell)
        (canonicalCatalogueDirectConstraint?_valid T hcard hthin hdegree hell v w hyz)
        (globalBlockGameConstraint_valid
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
          hell hgame₂)
        (canonicalCatalogueRawColorEquiv T hcard hthin hdegree v).symm
        (canonicalCatalogueRawColorEquiv T hcard hthin hdegree w).symm
        quotient₂ hiff₂
      have hk₃ := sameKind_of_valid_accepts_relabel
        (by positivity : 0 < 2 ^ ell)
        (canonicalCatalogueDirectConstraint?_valid T hcard hthin hdegree hell u w hd₃)
        (globalBlockGameConstraint_valid
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
          hell hgame₃)
        (canonicalCatalogueRawColorEquiv T hcard hthin hdegree u).symm
        (canonicalCatalogueRawColorEquiv T hcard hthin hdegree w).symm
        quotient₃ hiff₃
      have hkind := sameKind_trans hk₂
        (sameKind_trans hkind₃ (sameKind_symm hk₃))
      have hsem₁ := canonicalCatalogueDirectConstraint_accepts_semantic
        T hcard hthin hdegree u v quotient₁ hiff₁
      have hsem₂ := canonicalCatalogueDirectConstraint_accepts_semantic
        T hcard hthin hdegree v w quotient₂ hiff₂
      have hsem₃ := canonicalCatalogueDirectConstraint_accepts_semantic
        T hcard hthin hdegree u w quotient₃ hiff₃
      refine ⟨d₃, hd₃, hkind, ?_⟩
      intro a b e hab hbe
      have hab' :
          accepts (Constraint.oneToOne (n := 2 ^ ell) (t := 2 ^ (ell - 1)) τ)
            (canonicalCatalogueRawColorEquiv T hcard hthin hdegree u a)
            (canonicalCatalogueRawColorEquiv T hcard hthin hdegree v b) :=
        (hsem₁ a b).1 hab
      have hbe' :
          accepts c₂
            (canonicalCatalogueRawColorEquiv T hcard hthin hdegree v b)
            (canonicalCatalogueRawColorEquiv T hcard hthin hdegree w e) :=
        (hsem₂ b e).1 hbe
      have hae' := himp hab' hbe'
      exact (hsem₃ a e).2 hae'
  | twoToTwo π₁ π₂ =>
      simp [sameKind] at hk₁

/-- The direct edge decoder as a transitive game on the catalogue index.  Every edge and every
validity witness is computed by the direct scan, not transported from the global-block game. -/

def canonicalCatalogueDirectGame
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) :
    Game (Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length) (2 ^ ell) (2 ^ (ell - 1)) where
  edge := canonicalCatalogueDirectConstraint? T hcard hthin hdegree
  valid_edge := by
    intro u v c h
    exact canonicalCatalogueDirectConstraint?_valid T hcard hthin hdegree hell u v h
  diagonal := by
    intro u
    exact canonicalCatalogueDirectConstraint?_diagonal T hcard hthin hdegree u
  symmetric := by
    intro u v c h
    exact canonicalCatalogueDirectConstraint_symmetric T hcard hthin hdegree hell u v h
  transitive := by
    intro u v w σ c hσ hc
    exact canonicalCatalogueDirectConstraint_transitive T hcard hthin hdegree hell u v w hσ hc

/-- `canonicalCatalogueDirectGame` as a `TransitiveGame.BundledGame` with `L` vertices, alphabet
`2 ^ ell` and quotient alphabet `2 ^ (ell - 1)`. -/
def canonicalCatalogueDirectBundledGame
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) :
    TransitiveGame.BundledGame where
  vertexCard :=
    (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length
  alphabetCard := 2 ^ ell
  quotientCard := 2 ^ (ell - 1)
  game := canonicalCatalogueDirectGame T hcard hthin hdegree hell

/-- The global-block game transported to the catalogue index along
`canonicalCatalogueVertexEquiv`. -/
def canonicalCatalogueGame
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) :
    Game (Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length) (2 ^ ell) (2 ^ (ell - 1)) :=
  transportGame
    (canonicalCatalogueVertexEquiv T hcard hthin hdegree).symm
    (globalBlockGame
      (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin hell)

/-- `canonicalCatalogueGame` as a `TransitiveGame.BundledGame`. -/
def canonicalCatalogueBundledGame
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) :
    TransitiveGame.BundledGame where
  vertexCard :=
    (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length
  alphabetCard := 2 ^ ell
  quotientCard := 2 ^ (ell - 1)
  game := canonicalCatalogueGame T hcard hthin hdegree hell

/-- Every edge of the global-block game has a direct representative, whose accepted pairs are
those of the semantic constraint relabeled by the endpoint color equivalences
`canonicalCatalogueRawColorEquiv` and a quotient permutation. -/

theorem canonicalCatalogueDirectConstraint_semanticWitness
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (u v : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length)
    {c : Constraint (2 ^ ell) (2 ^ (ell - 1))}
    (hgame :
      globalBlockGameConstraint
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
          hell
          (canonicalCatalogueVertexEquiv T hcard hthin hdegree u)
          (canonicalCatalogueVertexEquiv T hcard hthin hdegree v) = some c) :
    ∃ d, canonicalCatalogueDirectConstraint? T hcard hthin hdegree u v = some d ∧
      ∃ quotient : Equiv.Perm (Fin (2 ^ (ell - 1))),
        ∀ a b, accepts d a b ↔
          accepts
            (relabelConstraint
              (canonicalCatalogueRawColorEquiv T hcard hthin hdegree u).symm
              (canonicalCatalogueRawColorEquiv T hcard hthin hdegree v).symm
              quotient c) a b := by
  obtain ⟨d, hd⟩ :=
    canonicalCatalogueDirectConstraint?_some_of_semantic
      T hcard hthin hdegree hell u v (by
        simpa [canonicalCatalogueVertexEquiv] using hgame)
  obtain ⟨raw, c', quotient, hraw, hgame', hiff⟩ :=
    canonicalCatalogueDirectConstraint_transport_of_some
      T hcard hthin hdegree hell u v hd
  have hc : c' = c := Option.some.inj (hgame'.symm.trans (by
    simpa [canonicalCatalogueVertexEquiv] using hgame))
  subst c'
  exact ⟨d, hd, quotient, hiff⟩

/-- The direct game and the catalogue game have the same `JDelta` colorings: vertex-dependent
color relabeling preserves the supported-list coloring predicate.  The two-to-two clause and the
one-to-one clause are handled separately, using the same edge witness. -/

theorem canonicalCatalogueDirectBundledHasJDeltaColoring_iff
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) (j : ℕ) (δ : ℝ) :
    BundledHasJDeltaColoring
        (canonicalCatalogueDirectBundledGame (ell := ell) (k := k) T
          hcard hthin hdegree hell) j δ ↔
      BundledHasJDeltaColoring
        (canonicalCatalogueBundledGame (ell := ell) (k := k) T
          hcard hthin hdegree hell) j δ := by
  classical
  change
    (∃ X : Finset (Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
        hcard hthin hdegree).length),
      ∃ A : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
        hcard hthin hdegree).length → Finset (Fin (2 ^ ell)),
        JDeltaColoring
          (canonicalCatalogueDirectGame T hcard hthin hdegree hell) X A j δ) ↔
    (∃ X : Finset (Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
        hcard hthin hdegree).length),
      ∃ A : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
        hcard hthin hdegree).length → Finset (Fin (2 ^ ell)),
        JDeltaColoring
          (canonicalCatalogueGame T hcard hthin hdegree hell) X A j δ)
  constructor
  · rintro ⟨X, A, hA⟩
    let E := fun u :
        Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
          hcard hthin hdegree).length =>
      canonicalCatalogueRawColorEquiv T hcard hthin hdegree u
    let B := fun u => (A u).map (E u).toEmbedding
    refine ⟨X, B, ?_⟩
    rcases hA with ⟨hdensity, hcardA, htwo, hone⟩
    refine ⟨hdensity, ?_, ?_, ?_⟩
    · intro u hu
      rw [Finset.card_map]
      exact hcardA u hu
    · intro u hu v hv π₁ π₂ hsem
      have hgame :
          globalBlockGameConstraint
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
              hell
              (canonicalCatalogueVertexEquiv T hcard hthin hdegree u)
            (canonicalCatalogueVertexEquiv T hcard hthin hdegree v) =
          some (Constraint.twoToTwo π₁ π₂) := by
        simpa [canonicalCatalogueGame, transportGame, globalBlockGame] using hsem
      obtain ⟨d, hd, quotient, hrel⟩ :=
        canonicalCatalogueDirectConstraint_semanticWitness
          T hcard hthin hdegree hell u v hgame
      have hrel' : ∀ a b, accepts d a b ↔
          accepts (relabelConstraint (E u).symm (E v).symm quotient
            (.twoToTwo π₁ π₂)) a b := by
        simpa [E] using hrel
      have hkind := sameKind_of_valid_accepts_relabel
        (by positivity : 0 < 2 ^ ell)
        (canonicalCatalogueDirectConstraint?_valid T hcard hthin hdegree hell u v hd)
        (globalBlockGameConstraint_valid
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
          hell hgame)
        (E u).symm (E v).symm quotient hrel'
      cases d with
      | oneToOne ρ =>
          simp [sameKind] at hkind
      | twoToTwo α β =>
          obtain ⟨a, ha, b, hb, hab⟩ := htwo u hu v hv α β hd
          refine ⟨E u a, ?_, E v b, ?_, ?_⟩
          · exact Finset.mem_map.mpr ⟨a, ha, rfl⟩
          · exact Finset.mem_map.mpr ⟨b, hb, rfl⟩
          · have haccd : accepts (Constraint.twoToTwo α β) a b := by
              simpa [accepts] using hab
            have haccr := (hrel' a b).1 haccd
            have haccc := (accepts_relabelConstraint_iff
              (E u).symm (E v).symm quotient
              (Constraint.twoToTwo π₁ π₂) a b).1 haccr
            simpa [accepts] using haccc
    · intro u hu v hv σ hsem a
      have hgame :
          globalBlockGameConstraint
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
              hell
              (canonicalCatalogueVertexEquiv T hcard hthin hdegree u)
            (canonicalCatalogueVertexEquiv T hcard hthin hdegree v) =
          some (Constraint.oneToOne (n := 2 ^ ell) (t := 2 ^ (ell - 1)) σ) := by
        simpa [canonicalCatalogueGame, transportGame, globalBlockGame] using hsem
      obtain ⟨d, hd, quotient, hrel⟩ :=
        canonicalCatalogueDirectConstraint_semanticWitness
          T hcard hthin hdegree hell u v hgame
      have hrel' : ∀ a b, accepts d a b ↔
          accepts (relabelConstraint (E u).symm (E v).symm quotient
            (Constraint.oneToOne (n := 2 ^ ell) (t := 2 ^ (ell - 1)) σ)) a b := by
        simpa [E] using hrel
      have hkind := sameKind_of_valid_accepts_relabel
        (by positivity : 0 < 2 ^ ell)
        (canonicalCatalogueDirectConstraint?_valid T hcard hthin hdegree hell u v hd)
        (globalBlockGameConstraint_valid
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
          hell hgame)
        (E u).symm (E v).symm quotient hrel'
      cases d with
      | oneToOne ρ =>
          have hsig : σ a = E v (ρ ((E u).symm a)) := by
            have haccr := (hrel' ((E u).symm a) (ρ ((E u).symm a))).1
              (by simp [accepts])
            have haccc := (accepts_relabelConstraint_iff
              (E u).symm (E v).symm quotient
              (Constraint.oneToOne (n := 2 ^ ell) (t := 2 ^ (ell - 1)) σ)
              ((E u).symm a) (ρ ((E u).symm a))).1 haccr
            simpa [accepts] using haccc
          have hdirect := hone u hu v hv ρ hd
          constructor
          · intro ha
            obtain ⟨x, hx, hxa⟩ := Finset.mem_map.mp ha
            have hxeq : x = (E u).symm a := by
              simpa using congrArg (E u).symm hxa
            have hx' : (E u).symm a ∈ A u := by
              simpa [hxeq] using hx
            have hy := (hdirect ((E u).symm a)).1 hx'
            have hm : E v (ρ ((E u).symm a)) ∈ B v := by
              exact Finset.mem_map.mpr ⟨ρ ((E u).symm a), hy, rfl⟩
            simpa [hsig] using hm
          · intro ha
            have hm : E v (ρ ((E u).symm a)) ∈ B v := by
              simpa [hsig] using ha
            have hy : ρ ((E u).symm a) ∈ A v := by
              exact (Finset.mem_map' (E v).toEmbedding).mp hm
            have hx := (hdirect ((E u).symm a)).2 hy
            exact Finset.mem_map.mpr ⟨(E u).symm a, hx, by simp⟩
      | twoToTwo π₁ π₂ =>
          simp [sameKind] at hkind
  · rintro ⟨X, A, hA⟩
    let E := fun u :
        Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
          hcard hthin hdegree).length =>
      canonicalCatalogueRawColorEquiv T hcard hthin hdegree u
    let B := fun u => (A u).map (E u).symm.toEmbedding
    refine ⟨X, B, ?_⟩
    rcases hA with ⟨hdensity, hcardA, htwo, hone⟩
    refine ⟨hdensity, ?_, ?_, ?_⟩
    · intro u hu
      rw [Finset.card_map]
      exact hcardA u hu
    · intro u hu v hv α β hdirect
      obtain ⟨raw, c, quotient, hraw, hgame, hrel⟩ :=
        canonicalCatalogueDirectConstraint_transport_of_some
          T hcard hthin hdegree hell u v hdirect
      have hsem :
          (canonicalCatalogueGame T hcard hthin hdegree hell).edge u v = some c := by
        simpa [canonicalCatalogueGame, transportGame, globalBlockGame,
          canonicalCatalogueVertexEquiv] using hgame
      have hrel' : ∀ a b, accepts (Constraint.twoToTwo α β) a b ↔
          accepts (relabelConstraint (E u).symm (E v).symm quotient c) a b := by
        simpa [E] using hrel
      have hkind := sameKind_of_valid_accepts_relabel
        (by positivity : 0 < 2 ^ ell)
        (canonicalCatalogueDirectConstraint?_valid T hcard hthin hdegree hell u v hdirect)
        (globalBlockGameConstraint_valid
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
          hell hgame)
        (E u).symm (E v).symm quotient hrel'
      cases c with
      | oneToOne σ =>
          simp [sameKind] at hkind
      | twoToTwo π₁ π₂ =>
          obtain ⟨a, ha, b, hb, hab⟩ := htwo u hu v hv π₁ π₂ hsem
          refine ⟨(E u).symm a, ?_, (E v).symm b, ?_, ?_⟩
          · exact Finset.mem_map.mpr ⟨a, ha, rfl⟩
          · exact Finset.mem_map.mpr ⟨b, hb, rfl⟩
          · have haccc0 : accepts (Constraint.twoToTwo π₁ π₂) a b := by
              simpa [accepts] using hab
            have haccc : accepts (Constraint.twoToTwo π₁ π₂)
                (E u ((E u).symm a)) (E v ((E v).symm b)) := by
              simpa using haccc0
            have haccr := (accepts_relabelConstraint_iff
              (E u).symm (E v).symm quotient
              (Constraint.twoToTwo π₁ π₂)
              ((E u).symm a) ((E v).symm b)).2 haccc
            have haccd := (hrel' ((E u).symm a) ((E v).symm b)).2 haccr
            simpa [accepts] using haccd
    · intro u hu v hv ρ hdirect a
      obtain ⟨raw, c, quotient, hraw, hgame, hrel⟩ :=
        canonicalCatalogueDirectConstraint_transport_of_some
          T hcard hthin hdegree hell u v hdirect
      have hsem :
          (canonicalCatalogueGame T hcard hthin hdegree hell).edge u v = some c := by
        simpa [canonicalCatalogueGame, transportGame, globalBlockGame,
          canonicalCatalogueVertexEquiv] using hgame
      have hrel' : ∀ a b,
          accepts (Constraint.oneToOne (n := 2 ^ ell) (t := 2 ^ (ell - 1)) ρ) a b ↔
          accepts (relabelConstraint (E u).symm (E v).symm quotient c) a b := by
        simpa [E] using hrel
      have hkind := sameKind_of_valid_accepts_relabel
        (by positivity : 0 < 2 ^ ell)
        (canonicalCatalogueDirectConstraint?_valid T hcard hthin hdegree hell u v hdirect)
        (globalBlockGameConstraint_valid
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
          hell hgame)
        (E u).symm (E v).symm quotient hrel'
      cases c with
      | oneToOne σ =>
          have hsig : σ (E u a) = E v (ρ a) := by
            have haccr := (hrel' a (ρ a)).1 (by simp [accepts])
            have haccc := (accepts_relabelConstraint_iff
              (E u).symm (E v).symm quotient
              (Constraint.oneToOne (n := 2 ^ ell) (t := 2 ^ (ell - 1)) σ)
              a (ρ a)).1 haccr
            simpa [accepts] using haccc
          have hsemone := hone u hu v hv σ hsem
          constructor
          · intro ha
            obtain ⟨s, hs, hsa⟩ := Finset.mem_map.mp ha
            have hse : s = E u a := by
              simpa using congrArg (E u) hsa
            have hxa : E u a ∈ A u := by
              simpa [hse] using hs
            have hya := (hsemone (E u a)).1 hxa
            have hm : ρ a ∈ B v := by
              apply Finset.mem_map.mpr
              refine ⟨σ (E u a), hya, ?_⟩
              simpa using congrArg (E v).symm hsig
            exact hm
          · intro ha
            obtain ⟨s, hs, hsa⟩ := Finset.mem_map.mp ha
            have hse : s = E v (ρ a) := by
              simpa using congrArg (E v) hsa
            have hy0 : E v (ρ a) ∈ A v := by
              simpa [hse] using hs
            have hya : σ (E u a) ∈ A v := by
              rw [hsig]
              exact hy0
            have hxa := (hsemone (E u a)).2 hya
            exact Finset.mem_map.mpr ⟨E u a, hxa, by simp⟩
      | twoToTwo π₁ π₂ =>
          simp [sameKind] at hkind

/-- The edge table of the direct game: the `L * L` optional constraints of
`canonicalCatalogueDirectConstraint?`, in row-major order, encoded as blobs. -/
def canonicalCatalogueDirectEdgeTableBits
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5) :
    List Bool :=
  let L := (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
    hcard hthin hdegree).length
  encodeBlobs
    (List.ofFn fun i : Fin (L * L) =>
      encodeOptConstraint
        (canonicalCatalogueDirectConstraint? T hcard hthin hdegree
          (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2))

/-- The bit encoding of the direct game: the unary vertex count, alphabet and quotient sizes,
followed by `canonicalCatalogueDirectEdgeTableBits`; it equals the `TransitiveGame.encode` of
`canonicalCatalogueDirectBundledGame` (`canonicalCatalogueDirectEncoding_eq_encode`). -/
def canonicalCatalogueDirectEncoding
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5) :
    List Bool :=
  let L := (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
    hcard hthin hdegree).length
  wirePair (DKKMS.unary L)
    (wirePair (DKKMS.unary (2 ^ ell))
      (wirePair (DKKMS.unary (2 ^ (ell - 1)))
      (canonicalCatalogueDirectEdgeTableBits (ell := ell) (k := k) T hcard hthin hdegree)))

theorem canonicalCatalogueDirectEncoding_eq_encode
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) :
    canonicalCatalogueDirectEncoding (ell := ell) (k := k) T hcard hthin hdegree =
      TransitiveGame.encode
        (canonicalCatalogueDirectBundledGame (k := k) T hcard hthin hdegree hell) := by
  simp only [canonicalCatalogueDirectEncoding, TransitiveGame.encode,
    canonicalCatalogueDirectBundledGame, canonicalCatalogueDirectEdgeTableBits,
    TransitiveGame.edgeTableBits]
  rfl

theorem canonicalCatalogueConstraint?_eq_semantic
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (u v : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length) :
    canonicalCatalogueConstraint? T hcard hthin hdegree hell u v =
      globalBlockGameConstraint
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin hell
        (canonicalCatalogueVertexEquiv T hcard hthin hdegree u)
        (canonicalCatalogueVertexEquiv T hcard hthin hdegree v) := by
  simp only [canonicalCatalogueConstraint?, canonicalCatalogueVertexEquiv]
  dsimp
  rw [← canonicalCatalogueCode_eq_encode_vertex T hcard hthin hdegree u,
    ← canonicalCatalogueCode_eq_encode_vertex T hcard hthin hdegree v]
  simp [
    localCharacteristicGlobalBlockGameConstraintCode?_encode,
    globalBlockGameConstraintCode_decode]

theorem canonicalCatalogueGame_edge
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (u v : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length) :
    (canonicalCatalogueGame T hcard hthin hdegree hell).edge u v =
      canonicalCatalogueConstraint? T hcard hthin hdegree hell u v := by
  rw [canonicalCatalogueConstraint?_eq_semantic T hcard hthin hdegree hell u v]
  rfl

/-- The edge table of the catalogue game, encoded as for `canonicalCatalogueDirectEdgeTableBits`. -/
def canonicalCatalogueEdgeTableBits
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) :
    List Bool :=
  let L := (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
    hcard hthin hdegree).length
  encodeBlobs
    (List.ofFn fun i : Fin (L * L) =>
      encodeOptConstraint
        (canonicalCatalogueConstraint? T hcard hthin hdegree hell
          (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2))

/-- The bit encoding of the catalogue game, in the format of `canonicalCatalogueDirectEncoding`. -/
def canonicalCatalogueEncoding
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) :
    List Bool :=
  let L := (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
    hcard hthin hdegree).length
  wirePair (DKKMS.unary L)
    (wirePair (DKKMS.unary (2 ^ ell))
      (wirePair (DKKMS.unary (2 ^ (ell - 1)))
      (canonicalCatalogueEdgeTableBits (k := k) T hcard hthin hdegree hell)))

theorem canonicalCatalogueEncoding_eq_encode
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) :
    canonicalCatalogueEncoding (k := k) T hcard hthin hdegree hell =
      TransitiveGame.encode (canonicalCatalogueBundledGame (k := k) T hcard hthin hdegree hell) := by
  simp only [canonicalCatalogueEncoding, TransitiveGame.encode,
    canonicalCatalogueBundledGame, canonicalCatalogueEdgeTableBits,
    TransitiveGame.edgeTableBits]
  congr 1
  congr 1
  congr 1
  apply congrArg encodeBlobs
  apply congrArg List.ofFn
  funext i
  change
    encodeOptConstraint
        (canonicalCatalogueConstraint? T hcard hthin hdegree hell
          (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) =
      encodeOptConstraint
        ((canonicalCatalogueGame T hcard hthin hdegree hell).edge
          (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
  have hedge := canonicalCatalogueGame_edge T hcard hthin hdegree hell
    (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  exact congrArg encodeOptConstraint hedge.symm

/-- The `JDelta` colorings of the catalogue game are those of the global-block game, transported
along the vertex relabeling. -/
theorem canonicalCatalogueBundledHasJDeltaColoring_iff
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) (j : ℕ) (δ : ℝ) :
    BundledHasJDeltaColoring
        (canonicalCatalogueBundledGame (ell := ell) (k := k) T
          hcard hthin hdegree hell) j δ ↔
      ∃ X : Finset (GlobalBlockVertex
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k),
        ∃ A : GlobalBlockVertex
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k →
            Finset (Fin (2 ^ ell)),
          JDeltaColoring
            (globalBlockGame (k := k)
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
              hell)
            X A j δ := by
  let I := ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree
  let e := (canonicalCatalogueVertexEquiv (ell := ell) (k := k) T
    hcard hthin hdegree).symm
  let G := globalBlockGame (k := k) I.regular.thin hell
  constructor
  · rintro ⟨X, A, hA⟩
    change JDeltaColoring (transportGame e G) X A j δ at hA
    exact ⟨pullSupport e X, pullLists e A,
      jDeltaColoring_pull e G X A hA⟩
  · rintro ⟨X, A, hA⟩
    have hA' := jDeltaColoring_push e G X A hA
    refine ⟨pushSupport e X, pushLists e A, ?_⟩
    change JDeltaColoring (transportGame e G)
      (pushSupport e X) (pushLists e A) j δ
    exact hA'

theorem canonicalCatalogueBundledHasNoJDeltaColoring_iff
    {n m ell k : ℕ}
    (T : ExecutableSourceEncoding.Raw.SourceTable n m)
    (hcard : ∀ e : Fin m,
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e ∩
        ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈
          ExecutableSourceEncoding.Raw.sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) (j : ℕ) (δ : ℝ) :
    BundledHasNoJDeltaColoring
        (canonicalCatalogueBundledGame (ell := ell) (k := k) T
          hcard hthin hdegree hell) j δ ↔
      ¬ (∃ X : Finset (GlobalBlockVertex
        (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k),
        ∃ A : GlobalBlockVertex
          (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).inst ell k →
            Finset (Fin (2 ^ ell)),
          JDeltaColoring
            (globalBlockGame (k := k)
              (ExecutableSourceEncoding.Raw.sourceTableToBundled T hcard hthin hdegree).regular.thin
              hell)
            X A j δ) := by
  rw [BundledHasNoJDeltaColoring, canonicalCatalogueBundledHasJDeltaColoring_iff]

end
end ExecutableExplicitGame
end UniqueGames.KMS
