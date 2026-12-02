import UniqueGames.KMS.ExplicitGame.RawData
import UniqueGames.DKKMS.WirePairReader
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

namespace UniqueGames.KMS.ComputationalEncoding

open UniqueGames.DKKMS Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

theorem encodeBlobs_eq_flatMap (blobs : List (List Bool)) :
    encodeBlobs blobs = blobs.flatMap (fun blob => wirePair blob []) := by
  induction blobs with
  | nil => rfl
  | cons blob blobs ih => simp [encodeBlobs, wirePair, ih]

/-- Write edge blobs in row-major order, with the same framing as the catalogue serializer. -/
def frontierEdgeTable (count : ℕ) (edge : ℕ → ℕ → List Bool) : List Bool :=
  (List.range (count * count)).flatMap fun j => wirePair (edge (j / count) (j % count)) []

theorem frontierEdgeTable_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {count : α → ℕ} {edge : α → ℕ → ℕ → List Bool}
    (hcount : ComputableInPolyTime count enc encUnary)
    (hedge : ComputableInPolyTime (fun p : (α × ℕ) × ℕ => edge p.1.1 p.1.2 p.2)
      (encPair (encPair enc encUnary) encUnary) encBits) :
    ComputableInPolyTime (fun x => frontierEdgeTable (count x) (edge x)) enc encBits := by
  have hx := fst enc encUnary
  have hj := snd enc encUnary
  have hn := hcount.comp hx
  have hb := hedge.comp ((hx.prod (unary_div' hj hn)).prod (unary_mod' hj hn))
  have hframe := wirePair_computableInPolyTime.comp (hb.prod (const []))
  apply (flatMapToBitsWithInput (range.comp (unary_mul' hcount hcount))
    (f := fun x j => wirePair (edge x (j / count x) (j % count x)) [])
    (by simpa only [Function.comp_def] using hframe)).of_enc_eq
  intro x
  simp only [frontierEdgeTable, Function.comp_def]

/-- Write the vertex and alphabet headers in front of a serialized edge table. -/
def frontierCatalogueEncoding (ell count : ℕ) (edges : List Bool) : List Bool :=
  wirePair (unary count) (wirePair (unary (2 ^ ell)) (wirePair (unary (2 ^ (ell - 1))) edges))

theorem frontierCatalogueEncoding_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    (ell : ℕ) {count : α → ℕ} {edges : α → List Bool}
    (hcount : ComputableInPolyTime count enc encUnary)
    (hedges : ComputableInPolyTime edges enc encBits) :
    ComputableInPolyTime (fun x => frontierCatalogueEncoding ell (count x) (edges x)) enc encBits := by
  have pack := wirePair_computableInPolyTime
  exact pack.comp (((bitsReplicate true).comp hcount).prod
    (pack.comp ((const (unary (2 ^ ell))).prod
      (pack.comp ((const (unary (2 ^ (ell - 1)))).prod hedges)))))

open ExecutableSourceEncoding.Raw in
theorem frontierEdgeTable_eq_raw {n m ell k : ℕ} (T : SourceTable n m)
    (catalogue : List (RawCanonicalCode m k)) (edge : ℕ → ℕ → List Bool)
    (hedge : ∀ u v : Fin catalogue.length,
      edge u.val v.val = rawCanonicalDataConstraintBitsOf (ell := ell) T catalogue u v) :
    frontierEdgeTable catalogue.length edge =
      rawCanonicalDataEdgeTableBitsOf (ell := ell) T catalogue := by
  let count := catalogue.length
  have hlist : (List.range (count * count)).map (fun j => edge (j / count) (j % count)) =
      List.ofFn (fun i : Fin (count * count) =>
        rawCanonicalDataConstraintBitsOf (ell := ell) T catalogue
          (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) := by
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      let i : Fin (count * count) := ⟨j, by simpa using hj'⟩
      rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      exact hedge (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  unfold rawCanonicalDataEdgeTableBitsOf
  rw [encodeBlobs_eq_flatMap, ← hlist, List.flatMap_map]
  rfl

/-- Serialize a table of label indices, with a flag that fails if any entry is undefined. -/
def frontierIndexTableEncoding (entries : List (Bool × ℕ)) : Bool × List Bool :=
  (entries.all Prod.fst, entries.flatMap fun e => wirePair (unary e.2) [])

theorem frontierIndexTableEncoding_computableInPolyTime :
    ComputableInPolyTime frontierIndexTableEncoding (encList (encPair encBool encUnary))
      (encPair encBool encBits) := by
  let entry := encPair encBool encUnary
  let input := encList entry
  have hlist := id' (encIn := input)
  have hentry := snd input entry
  have hvalid := allWithInput hlist (test := fun _ e => e.1) hentry.fst'
  have hbits := wirePair_computableInPolyTime.comp
    (((bitsReplicate true).comp hentry.snd').prod (const []))
  have htable := flatMapToBitsWithInput hlist (f := fun _ e => wirePair (unary e.2) [])
    (by simpa only [Function.comp_def, unary] using hbits)
  exact hvalid.prod htable

theorem frontierIndexTableEncoding_bits (entries : List (Bool × ℕ)) :
    (frontierIndexTableEncoding entries).2 = encodeNats (entries.map Prod.snd) := by
  simp only [frontierIndexTableEncoding, encodeNats, encodeBlobs_eq_flatMap,
    List.map_map, List.flatMap_map, Function.comp_def]

/-- When every label entry agrees with a finite map, the serialized table is its exact wire. -/
theorem frontierIndexTableEncoding_eq {n m : ℕ} (f : Fin n → Fin m) :
    frontierIndexTableEncoding (List.ofFn fun i => (true, (f i).val)) =
      (true, encodeFinFun f) := by
  apply Prod.ext
  · simp [frontierIndexTableEncoding, List.all_eq_true]
  · simp [frontierIndexTableEncoding_bits, encodeFinFun, List.map_ofFn, Function.comp_def]

end UniqueGames.KMS.ComputationalEncoding
