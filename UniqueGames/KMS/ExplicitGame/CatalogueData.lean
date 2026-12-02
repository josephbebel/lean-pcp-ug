import UniqueGames.KMS.Candidate.Enumeration

/-!
# The normalized candidate catalogue without proof arguments

In the Khot–Minzer–Safra (KMS) reduction, the vertices of the explicit target game are listed by
a catalogue of candidate codes. The catalogue in `UniqueGames.KMS.Candidate.Enumeration`
(`rawCandidateCanonicalCodeCatalogue`) takes as arguments the proofs that the source table is
regular, which the coloring theorems use but a machine computing the list cannot receive. This
file defines the same normalization on Boolean data alone: close each accepted local table under
row span, keep its Boolean equation header, and remove duplicate codes with `List.dedup` (which
keeps the last occurrence).

The theorems `rawCandidateCanonicalCodeData_eq`, `rawCandidateCanonicalCodeDataList_eq` and
`rawCandidateCanonicalCodeDataCatalogue_eq` show that, on a source table satisfying the
regularity conditions, this list equals the proof-indexed one. The density and coloring
arguments are proved for the proof-indexed catalogue, and a machine can compute the list defined
here.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open ExecutableCandidateEnumeration
open ExecutableRowReduction
open ExecutableSourceEncoding
open ExecutableSourceEncoding.Raw
open SourceEncoding

/-! ## Normalized codes -/

/-- A normalized candidate code: an equation header in `Fin m → Bool` and a local
characteristic table, with no source-table proofs attached. -/
abbrev RawCanonicalCode (m k : ℕ) := (Fin m → Bool) × LocalSubspaceBitString k

/-- Normalize a candidate: keep its header and replace its local table by the characteristic
table of the row span of its generator rows. -/
def rawCandidateCanonicalCodeData {m k : ℕ}
    (candidate : RawCandidateCode m k) : RawCanonicalCode m k :=
  (candidate.1,
    rowSpanCharacteristicBits
      (rawLocalSubspaceGeneratorRowsDirect k candidate.2))

/-- The normalized candidate list, in the order of `rawCandidateCodes`. -/
def rawCandidateCanonicalCodeDataList
    {n m ell k : ℕ} (T : SourceTable n m) : List (RawCanonicalCode m k) :=
  (rawCandidateCodes (ell := ell) (k := k) T).map rawCandidateCanonicalCodeData

/-- The normalized candidate catalogue: the normalized list with duplicates removed. -/
def rawCandidateCanonicalCodeDataCatalogue
    {n m ell k : ℕ} (T : SourceTable n m) : List (RawCanonicalCode m k) :=
  (rawCandidateCanonicalCodeDataList (ell := ell) (k := k) T).dedup

/-! ## Agreement with the proof-indexed catalogue -/

theorem rawCandidateCanonicalCodeData_eq
    {n m k : ℕ} (T : SourceTable n m)
    (hcard : ∀ e : Fin m, (sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (sourceTableVarsFinset T e ∩ sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈ sourceTableVarsFinset T e)).card = 5)
    (candidate : RawCandidateCode m k) :
    rawCandidateCanonicalCodeData candidate =
      rawCandidateCanonicalCode T hcard hthin hdegree candidate.1 candidate.2 := by
  rcases candidate with ⟨sourceBits, localBits⟩
  apply Prod.ext
  · funext e
    dsimp [rawCandidateCanonicalCodeData, rawCandidateCanonicalCode]
    change sourceBits e = decide (e ∈ bitsFinset sourceBits)
    simp only [mem_bitsFinset_iff]
    cases sourceBits e <;> simp
  · simp [rawCandidateCanonicalCodeData, rawCandidateCanonicalCode]

theorem rawCandidateCanonicalCodeDataList_eq
    {n m ell k : ℕ} (T : SourceTable n m)
    (hcard : ∀ e : Fin m, (sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (sourceTableVarsFinset T e ∩ sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈ sourceTableVarsFinset T e)).card = 5) :
    rawCandidateCanonicalCodeDataList (ell := ell) (k := k) T =
      rawCandidateCanonicalCodeList (ell := ell) (k := k) T hcard hthin hdegree := by
  unfold rawCandidateCanonicalCodeDataList rawCandidateCanonicalCodeList
  apply List.map_congr_left
  intro candidate _hmem
  exact rawCandidateCanonicalCodeData_eq T hcard hthin hdegree candidate

/-- On a source table with three variables per equation, at most one variable shared by two
distinct equations, and every variable in five equations, the normalized catalogue equals
`rawCandidateCanonicalCodeCatalogue`. -/
theorem rawCandidateCanonicalCodeDataCatalogue_eq
    {n m ell k : ℕ} (T : SourceTable n m)
    (hcard : ∀ e : Fin m, (sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (sourceTableVarsFinset T e ∩ sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈ sourceTableVarsFinset T e)).card = 5) :
    rawCandidateCanonicalCodeDataCatalogue (ell := ell) (k := k) T =
      rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T hcard hthin hdegree := by
  unfold rawCandidateCanonicalCodeDataCatalogue rawCandidateCanonicalCodeCatalogue
  exact congrArg List.dedup
    (rawCandidateCanonicalCodeDataList_eq T hcard hthin hdegree)

end ComputationalEncoding
end UniqueGames.KMS
