import UniqueGames.KMS.ExplicitGame.Basic

/-!
# Direct map tables for the explicit catalogue game

In the Khot–Minzer–Safra (KMS) reduction, `UniqueGames.KMS.ExplicitGame.Basic` proves that the
normalized candidate catalogue defines a valid game and decodes its constraint codes into
constraints; decoding a 1-to-1 code builds a permutation with `Equiv.ofBijective`. This file
writes the encoded game without that decoding step: in the same catalogue order, each
constraint is emitted directly as the function tables returned by the scan
`rawCandidateConstraintMapsFromDirectScan?`.

The main results are that this encoding equals `canonicalCatalogueDirectEncoding`
(`canonicalCatalogueDirectDataEncoding_eq_directEncoding`) and hence `TransitiveGame.encode` of
`canonicalCatalogueDirectBundledGame` (`canonicalCatalogueDirectDataEncoding_eq_encode`), for
`1 ≤ ell`.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open DKKMS
open ExecutableSourceEncoding.Raw
open ExecutableCandidateEnumeration
open ExecutableExplicitGame
open TransitiveGame

/-! ## Direct map tables -/

/-- The constraint blob of the ordered catalogue pair `(u, v)`, written from the scan
`rawCandidateConstraintMapsFromDirectScan?`.

No edge gives the empty blob; a 1-to-1 constraint gives the tag `[true]` and its function table;
a 2-to-2 constraint gives the tag `[true, true]` and its two function tables. No permutation or
quotient equivalence is constructed. -/
def canonicalCatalogueDirectDataConstraintBits
    {n m ell k : ℕ} (T : SourceTable n m)
    (hcard : ∀ e : Fin m, (sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (sourceTableVarsFinset T e ∩ sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈ sourceTableVarsFinset T e)).card = 5)
    (u v : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length) : List Bool :=
  let left : RawCandidateCode m k := canonicalCatalogueCodeAt T hcard hthin hdegree u
  let right : RawCandidateCode m k := canonicalCatalogueCodeAt T hcard hthin hdegree v
  match rawCandidateConstraintMapsFromDirectScan? (ell := ell) (k := k) T left right with
  | none => wirePair [] []
  | some (.inl σ) => wirePair [true] (encodeFinFun σ)
  | some (.inr (π₁, π₂)) =>
      wirePair [true, true] (wirePair (encodeFinFun π₁) (encodeFinFun π₂))

/-- The complete edge table of the catalogue game written from
`canonicalCatalogueDirectDataConstraintBits`, the ordered pairs laid out along
`finProdFinEquiv`. -/
def canonicalCatalogueDirectDataEdgeTableBits
    {n m ell k : ℕ} (T : SourceTable n m)
    (hcard : ∀ e : Fin m, (sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (sourceTableVarsFinset T e ∩ sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈ sourceTableVarsFinset T e)).card = 5) : List Bool :=
  let L := (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
    hcard hthin hdegree).length
  encodeBlobs
    (List.ofFn fun i : Fin (L * L) =>
      canonicalCatalogueDirectDataConstraintBits (ell := ell) (k := k) T
        hcard hthin hdegree
        (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)

/-- The target bit string: the catalogue length, `2 ^ ell` and `2 ^ (ell - 1)` in unary, then
`canonicalCatalogueDirectDataEdgeTableBits`. -/
def canonicalCatalogueDirectDataEncoding
    {n m ell k : ℕ} (T : SourceTable n m)
    (hcard : ∀ e : Fin m, (sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (sourceTableVarsFinset T e ∩ sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈ sourceTableVarsFinset T e)).card = 5) : List Bool :=
  let L := (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
    hcard hthin hdegree).length
  wirePair (DKKMS.unary L)
    (wirePair (DKKMS.unary (2 ^ ell))
      (wirePair (DKKMS.unary (2 ^ (ell - 1)))
        (canonicalCatalogueDirectDataEdgeTableBits (ell := ell) (k := k) T
          hcard hthin hdegree)))

/-! ## Agreement with the decoded game -/

/-- For `1 ≤ ell`, each directly written blob equals `encodeOptConstraint` of the decoded
constraint `canonicalCatalogueDirectConstraint?` at the same pair. -/
theorem canonicalCatalogueDirectDataConstraintBits_eq
    {n m ell k : ℕ} (T : SourceTable n m)
    (hcard : ∀ e : Fin m, (sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (sourceTableVarsFinset T e ∩ sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈ sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell)
    (u v : Fin (rawCandidateCanonicalCodeCatalogue (ell := ell) (k := k) T
      hcard hthin hdegree).length) :
    canonicalCatalogueDirectDataConstraintBits T hcard hthin hdegree u v =
      encodeOptConstraint
        (canonicalCatalogueDirectConstraint? T hcard hthin hdegree u v) := by
  simp only [canonicalCatalogueDirectDataConstraintBits, canonicalCatalogueDirectConstraint?,
    canonicalCatalogueConstraintCodeDirect?]
  cases hraw : rawCandidateConstraintMapsFromDirectScan? (ell := ell) (k := k) T
      (canonicalCatalogueCodeAt T hcard hthin hdegree u)
      (canonicalCatalogueCodeAt T hcard hthin hdegree v) with
  | none =>
      simp [constraintDecodeOption?, encodeOptConstraint]
  | some raw =>
      cases raw with
      | inl σ =>
          have hdecode := canonicalCatalogueDirectOneToOneCode_decode
            T hcard hthin hdegree hell u v σ hraw
          rcases hdecode with ⟨rawPerm, hdecode⟩
          have hdecopt :
              (some (Sum.inl (finFunctionEncode (2 ^ ell) (2 ^ ell) σ)) :
                Option (ConstraintCode (2 ^ ell) (2 ^ (ell - 1)))).bind
                  constraintDecode? =
                some (.oneToOne (t := 2 ^ (ell - 1)) rawPerm) := by
            simp [hdecode]
          simp only [constraintDecodeOption?]
          rw [hdecopt]
          have hbits :
              wirePair [true] (encodeFinFun σ) =
                encodeOptConstraint
                  (some (.oneToOne (t := 2 ^ (ell - 1)) rawPerm)) := by
            simp only [encodeOptConstraint]
            simp only [constraintDecode?, permutationDecode?, finFunctionDecode?_encode,
              Option.bind_some, Option.map] at hdecode
            split at hdecode
            · rename_i hopt hEq
              split at hEq
              · rename_i hbij
                simp only [Option.some.injEq] at hEq
                have hraw' : hopt = rawPerm :=
                  Constraint.oneToOne.inj (Option.some.inj hdecode)
                have hfun : σ = (fun i => rawPerm i) := by
                  funext i
                  have hi : σ i = (Equiv.ofBijective σ hbij) i := by rfl
                  rw [hi, hEq, hraw']
                rw [hfun]
              · simp at hEq
            · simp at hdecode
          exact hbits
      | inr maps =>
          rcases maps with ⟨π₁, π₂⟩
          have hvalid := canonicalCatalogueDirectTwoToTwoCode_valid
            T hcard hthin hdegree hell u v π₁ π₂ hraw
          rcases hvalid with ⟨c, hdecode, _hc⟩
          have hdecopt :
              (some (Sum.inr
                (finFunctionEncode (2 ^ ell) (2 ^ (ell - 1)) π₁,
                  finFunctionEncode (2 ^ ell) (2 ^ (ell - 1)) π₂)) :
                Option (ConstraintCode (2 ^ ell) (2 ^ (ell - 1)))).bind
                  constraintDecode? = some c := by
            simp [hdecode]
          simp only [constraintDecodeOption?]
          rw [hdecopt]
          simp only [encodeOptConstraint]
          simp only [constraintDecode?, finFunctionDecode?_encode,
            Option.bind_some, Option.map] at hdecode
          cases hdecode
          rfl

theorem canonicalCatalogueDirectDataEdgeTableBits_eq
    {n m ell k : ℕ} (T : SourceTable n m)
    (hcard : ∀ e : Fin m, (sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (sourceTableVarsFinset T e ∩ sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈ sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) :
    canonicalCatalogueDirectDataEdgeTableBits (ell := ell) (k := k) T
        hcard hthin hdegree =
      canonicalCatalogueDirectEdgeTableBits (ell := ell) (k := k) T
        hcard hthin hdegree := by
  simp only [canonicalCatalogueDirectDataEdgeTableBits,
    canonicalCatalogueDirectEdgeTableBits]
  apply congrArg encodeBlobs
  apply congrArg List.ofFn
  funext i
  exact canonicalCatalogueDirectDataConstraintBits_eq
    T hcard hthin hdegree hell (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

theorem canonicalCatalogueDirectDataEncoding_eq_directEncoding
    {n m ell k : ℕ} (T : SourceTable n m)
    (hcard : ∀ e : Fin m, (sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (sourceTableVarsFinset T e ∩ sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈ sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) :
    canonicalCatalogueDirectDataEncoding (ell := ell) (k := k) T
        hcard hthin hdegree =
      canonicalCatalogueDirectEncoding (ell := ell) (k := k) T
        hcard hthin hdegree := by
  simp only [canonicalCatalogueDirectDataEncoding,
    canonicalCatalogueDirectEncoding]
  rw [canonicalCatalogueDirectDataEdgeTableBits_eq T hcard hthin hdegree hell]

/-- For `1 ≤ ell`, the directly written target string is `TransitiveGame.encode` of
`canonicalCatalogueDirectBundledGame`. -/
theorem canonicalCatalogueDirectDataEncoding_eq_encode
    {n m ell k : ℕ} (T : SourceTable n m)
    (hcard : ∀ e : Fin m, (sourceTableVarsFinset T e).card = 3)
    (hthin : ∀ e e' : Fin m, e ≠ e' →
      (sourceTableVarsFinset T e ∩ sourceTableVarsFinset T e').card ≤ 1)
    (hdegree : ∀ i : Fin n,
      (Finset.univ.filter
        (fun e : Fin m => i ∈ sourceTableVarsFinset T e)).card = 5)
    (hell : 1 ≤ ell) :
    canonicalCatalogueDirectDataEncoding (ell := ell) (k := k) T
        hcard hthin hdegree =
      TransitiveGame.encode
        (canonicalCatalogueDirectBundledGame (ell := ell) (k := k) T
          hcard hthin hdegree hell) := by
  rw [canonicalCatalogueDirectDataEncoding_eq_directEncoding
    T hcard hthin hdegree hell]
  exact canonicalCatalogueDirectEncoding_eq_encode
    T hcard hthin hdegree hell

end ComputationalEncoding
end UniqueGames.KMS
