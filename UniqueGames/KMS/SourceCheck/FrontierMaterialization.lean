import ForMathlib.Data.List.IndexedWindow
import UniqueGames.KMS.Encoding.FrontierSourceChecks
import UniqueGames.KMS.SourceCheck.Materialization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Polynomial-time materialization of the KMS source rows

The source parser supplies the dimensions and the row-major payload. The
writer visits rows and incidence columns in decreasing order, emits the
right-hand side after each row, and terminates the row tape with an end marker.
-/

namespace UniqueGames.KMS.ComputationalEncoding

open ExecutableSourceEncoding.Raw
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Enumerate unary indices in descending order. -/
theorem reverseRange_computableInPolyTime :
    ComputableInPolyTime (fun n : ℕ => (List.range n).reverse) encUnary (encList encUnary) := by
  have hn := fst encUnary encUnary
  have hi := snd encUnary encUnary
  apply (mapWithInput range (f := fun n i => n - 1 - i)
    (unary_sub' (unary_sub' hn (const 1)) hi)).of_enc_eq
  intro n
  simp only [List.range_eq_range', List.reverse_range', Nat.zero_add]

/-- The binary image of one row, before any separator or end marker. -/
def frontierSourceRowWord (p : SourcePayload) (e : ℕ) : List Bool :=
  (List.range p.1).reverse.flatMap (fun i => rawSourceRowCellBits (.data (frontierSourceBit p e i))) ++
    rawSourceRowCellBits (.rhs (frontierSourceBit p e p.1))

theorem frontierSourceRowWord_computableInPolyTime :
    ComputableInPolyTime (fun x : SourcePayload × ℕ => frontierSourceRowWord x.1 x.2)
      (encPair (encPair encUnary (encPair encUnary encBits)) encUnary) encBits := by
  let source := encPair encUnary (encPair encUnary encBits)
  let row := encPair source encUnary
  have hn := (fst source encUnary).fst'
  have hb := frontierSourceBit_computableInPolyTime
  have hdata : ComputableInPolyTime
      (fun x : (SourcePayload × ℕ) × ℕ => rawSourceRowCellBits (.data
        (frontierSourceBit x.1.1 x.1.2 x.2)))
      (encPair row encUnary) encBits :=
    (of_finite (fun b => rawSourceRowCellBits (.data b)) (encIn := encBool)).comp hb
  have hrhs : ComputableInPolyTime
      (fun x : SourcePayload × ℕ => rawSourceRowCellBits (.rhs
        (frontierSourceBit x.1 x.2 x.1.1))) row encBits := by
    exact (of_finite (fun b => rawSourceRowCellBits (.rhs b)) (encIn := encBool)).comp
      (hb.comp ((id' (encIn := row)).prod hn))
  exact bitsAppend (flatMapToBitsWithInput (reverseRange_computableInPolyTime.comp hn) hdata) hrhs

/-- Materialize every row, with one separator between successive rows and one end marker.
The zero-row source produces the end marker by itself. -/
def frontierSourceRowsWord (p : SourcePayload) : List Bool :=
  (List.range p.2.1).reverse.flatMap (fun e =>
    (if e + 1 < p.2.1 then rawSourceRowCellBits .separator else []) ++
      frontierSourceRowWord p e) ++ rawSourceRowCellBits .endMarker

theorem frontierSourceRowsWord_computableInPolyTime :
    ComputableInPolyTime frontierSourceRowsWord
      (encPair encUnary (encPair encUnary encBits)) encBits := by
  let source := encPair encUnary (encPair encUnary encBits)
  have hm := (id' (encIn := source)).snd'.fst'
  have hp := fst source encUnary
  have he := snd source encUnary
  have hsep := (unary_lt' (unary_add' he (const 1)) (hm.comp hp)).ite
    (const (encOut := encBits) (rawSourceRowCellBits .separator)) (const [])
  exact bitsAppend (flatMapToBitsWithInput (reverseRange_computableInPolyTime.comp hm)
    (f := fun p e => (if e + 1 < p.2.1 then rawSourceRowCellBits .separator else []) ++
      frontierSourceRowWord p e)
    (bitsAppend (by simpa only [Function.comp_def, decide_eq_true_eq] using hsep)
      frontierSourceRowWord_computableInPolyTime))
    (const (rawSourceRowCellBits .endMarker))

theorem frontierSourceRowWord_eq (n m : ℕ) (source : List Bool) (e : Fin m) :
    frontierSourceRowWord (n, m, source) e.val =
      rawSourceRowBinaryWord (rawSourceRowWordFromList n m source e) := by
  simp only [frontierSourceRowWord, ← sourceFinList_map_val, List.flatMap_map,
    rawSourceRowWordFromList, rawSourceRowBinaryWord, List.flatMap_append]
  simp [frontierSourceBit, sourceBitIndex]

/-- The incidence bits in a complete row come from the contiguous source
window for that row, read in decreasing column order. -/
theorem frontierSourceRowWord_eq_window (n m : ℕ) (source : List Bool) (e : ℕ)
    (h : e * (n + 1) + n ≤ source.length) :
    frontierSourceRowWord (n, m, source) e =
      ((source.drop (e * (n + 1))).take n).reverse.flatMap
        (fun bit => rawSourceRowCellBits (.data bit)) ++
        rawSourceRowCellBits (.rhs (source.getD (e * (n + 1) + n) false)) := by
  have hwindow := congrArg List.reverse (source.map_range_getD_eq_take_drop (e * (n + 1)) n false h)
  rw [← List.map_reverse] at hwindow
  simp only [frontierSourceRowWord, frontierSourceBit]
  rw [← hwindow, List.flatMap_map]

theorem frontierSourceRowsWord_eq (n m : ℕ) (source : List Bool) :
    frontierSourceRowsWord (n, m, source) =
      rawSourceRowBinaryWord (rawSourceRowsMaterializeFromList n m source) := by
  let row (e : Fin m) := frontierSourceRowWord (n, m, source) e.val
  have continuation (rows : List (Fin m)) :
      rows.flatMap (fun e => rawSourceRowCellBits .separator ++ row e) ++
        rawSourceRowCellBits .endMarker =
      rawSourceRowBinaryWord (rawSourceRowsContinuationFromList n m source rows) := by
    induction rows with
    | nil => rfl
    | cons e rows ih =>
      simp only [List.flatMap_cons, List.append_assoc, rawSourceRowsContinuationFromList]
      rw [ih]
      simp [row, frontierSourceRowWord_eq, rawSourceRowBinaryWord]
  unfold frontierSourceRowsWord rawSourceRowsMaterializeFromList
  rw [← sourceFinList_map_val]
  simp only [List.flatMap_map]
  cases m with
  | zero => rfl
  | succ m =>
    let rows := (finList m).map (fun i => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m + 1)))
    have hrows : ∀ e ∈ rows, e.val + 1 < m + 1 := by
      intro e he
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp he
      exact Nat.succ_lt_succ f.isLt
    have hsep : rows.flatMap (fun e : Fin (m + 1) =>
        (if e.val + 1 < m + 1 then rawSourceRowCellBits .separator else []) ++
          frontierSourceRowWord (n, m + 1, source) e.val) =
        rows.flatMap (fun e => rawSourceRowCellBits .separator ++
          frontierSourceRowWord (n, m + 1, source) e.val) := by
      apply List.flatMap_congr
      intro e he
      rw [ite_eq_left (hrows e he)]
    simp only [finList, List.flatMap_cons, lt_self_iff_false, ite_false,
      List.nil_append, List.append_assoc, rawSourceRowsTapeWordFromList]
    have hfirst := frontierSourceRowWord_eq n (m + 1) source (Fin.last m)
    change frontierSourceRowWord (n, m + 1, source) m = _ at hfirst
    rw [hsep, continuation rows, hfirst]
    simp only [rawSourceRowBinaryWord, List.flatMap_append]
    rfl

/-- Materialize the row tape of a self-delimiting wire, rejecting a malformed framing. -/
def frontierMaterializeSource (bits : List Bool) : Option (List Bool) :=
  let parsed := frontierSourceParse bits
  if parsed.1 then some (frontierSourceRowsWord parsed.2) else none

theorem frontierMaterializeSource_computableInPolyTime :
    ComputableInPolyTime frontierMaterializeSource encBits (encOption encBits) := by
  have hp := frontierSourceParse_computableInPolyTime
  exact hp.fst'.ite
    ((optionSome encBits).comp (frontierSourceRowsWord_computableInPolyTime.comp hp.snd'))
    (const none)

theorem frontierMaterializeSource_eq (bits : List Bool) :
    frontierMaterializeSource bits = rawSourceRowsBinaryMaterializeInput bits := by
  unfold frontierMaterializeSource rawSourceRowsBinaryMaterializeInput rawSourceRowsMaterializeInput
  rw [rawSourceThinDecodeInput_eq_frontier]
  obtain ⟨ok, n, m, source⟩ := frontierSourceParse bits
  cases ok <;> simp [frontierSourceRowsWord_eq]

theorem rawSourceRowsBinaryMaterializeInput_computableInPolyTime :
    ComputableInPolyTime rawSourceRowsBinaryMaterializeInput encBits (encOption encBits) :=
  frontierMaterializeSource_computableInPolyTime.of_enc_eq (fun bits =>
    congrArg (encOption encBits) (frontierMaterializeSource_eq bits).symm)

end UniqueGames.KMS.ComputationalEncoding
