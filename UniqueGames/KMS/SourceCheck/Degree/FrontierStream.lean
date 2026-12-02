import ForMathlib.Complexity.DelimitedBitStream
import UniqueGames.KMS.SourceCheck.Degree.Counter
import UniqueGames.KMS.SourceCheck.FrontierMaterialization

/-!
# Variable-degree checks on a delimited stream

The writer lists the incidence bits of each variable in one record.
The finite reader counts up to six, checking for degree five at every
separator, and rejects empty column records.
-/

namespace UniqueGames.KMS.ComputationalEncoding

open ExecutableSourceEncoding (SourceBitString)
open ExecutableSourceEncoding.Raw ForMathlib.DelimitedBitStream
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

def rawSourceDegreeParser : Parser RawSourceDegreeCount where
  start := .zero
  step c b := if b then rawSourceDegreeCountIncrement c else c
  accept := rawSourceDegreeCountAccept
  acceptEmpty := false

theorem rawSourceDegreeParser_foldl (bits : List Bool) (c : RawSourceDegreeCount) :
    bits.foldl rawSourceDegreeParser.step c = rawSourceDegreeCountFold c bits := by
  induction bits generalizing c with
  | nil => rfl
  | cons bit bits ih => exact ih _

/-- Incidences of variable `i` in descending row order. -/
def rawSourceDegreeColumn {n m : ℕ} (bits : SourceBitString n m) (i : Fin n) : List Bool :=
  (finList m).map fun e => sourceVarBit bits e i

def rawSourceDegreeStream {n m : ℕ} (bits : SourceBitString n m) : List Bool :=
  (finList n).flatMap fun i => encodeRecord (rawSourceDegreeColumn bits i)

theorem rawSourceDegreeParser_recordVerdict_column {n m : ℕ}
    (bits : SourceBitString n m) (i : Fin n) :
    rawSourceDegreeParser.recordVerdict (rawSourceDegreeColumn bits i) =
      Nat.beq (sourceVariableDegree bits i) 5 := by
  cases m with
  | zero => rfl
  | succ m =>
      have hnonempty : (rawSourceDegreeColumn bits i).isEmpty = false := rfl
      unfold Parser.recordVerdict
      rw [hnonempty]
      change rawSourceDegreeCountAccept
        ((rawSourceDegreeColumn bits i).foldl rawSourceDegreeParser.step .zero) = _
      rw [rawSourceDegreeParser_foldl]
      exact Bool.eq_iff_iff.mpr (by
        rw [Nat.beq_eq]
        exact rawSourceDegreeVariableCounter_accept_iff bits i)

theorem rawSourceDegreeParser_verdict_source {n m : ℕ} (bits : SourceBitString n m) :
    rawSourceDegreeParser.verdict (rawSourceDegreeStream bits) = sourceDegreeFive? bits := by
  unfold rawSourceDegreeStream sourceDegreeFive?
  rw [← List.flatMap_map, rawSourceDegreeParser.verdict_records, List.all_map]
  simp only [Function.comp_def, rawSourceDegreeParser_recordVerdict_column]

def frontierDegreeColumn (p : SourcePayload) (i : ℕ) : List Bool :=
  (List.range p.2.1).reverse.map fun e => frontierSourceBit p e i

def frontierDegreeStream (p : SourcePayload) : List Bool :=
  (List.range p.1).reverse.flatMap fun i => encodeRecord (frontierDegreeColumn p i)

theorem frontierDegreeColumn_computableInPolyTime :
    ComputableInPolyTime (fun x : SourcePayload × ℕ => frontierDegreeColumn x.1 x.2)
      (encPair (encPair encUnary (encPair encUnary encBits)) encUnary) encBits := by
  let source := encPair encUnary (encPair encUnary encBits)
  let column := encPair source encUnary
  have hp := fst source encUnary
  have hrows := reverseRange_computableInPolyTime.comp hp.snd'.fst'
  have hcol := fst column encUnary
  have he := snd column encUnary
  have hb := frontierSourceBit_computableInPolyTime.comp ((hcol.fst'.prod he).prod hcol.snd')
  exact mapToBitsWithInput hrows (f := fun x e => frontierSourceBit x.1 e x.2)
    (by simpa only [Function.comp_def] using hb)

theorem frontierDegreeStream_computableInPolyTime :
    ComputableInPolyTime frontierDegreeStream (encPair encUnary (encPair encUnary encBits)) encBits := by
  have hvars := reverseRange_computableInPolyTime.comp (fst encUnary (encPair encUnary encBits))
  exact flatMapToBitsWithInput hvars (f := fun p i => encodeRecord (frontierDegreeColumn p i))
    (encodeRecord_computableInPolyTime.comp frontierDegreeColumn_computableInPolyTime)

theorem frontierDegreeStream_eq (n m : ℕ) (source : List Bool) :
    frontierDegreeStream (n, m, source) = rawSourceDegreeStream (rawSourceBitsOfList n m source) := by
  simp [frontierDegreeStream, frontierDegreeColumn, rawSourceDegreeStream, rawSourceDegreeColumn,
    ← sourceFinList_map_val, List.flatMap_map, List.map_map, Function.comp_def,
    frontierSourceBit, sourceVarBit, rawSourceBitsOfList, sourceBitIndex]

theorem frontierDegreeStream_length (p : SourcePayload) :
    (frontierDegreeStream p).length = p.1 * (2 * p.2.1 + 2) := by
  unfold frontierDegreeStream
  rw [List.length_flatMap_of_forall_length_eq
    (f := fun i => encodeRecord (frontierDegreeColumn p i)) (k := 2 * p.2.1 + 2)]
  · simp
  · simp [encodeRecord_length, frontierDegreeColumn]

theorem frontierDegreeStream_verdict (p : SourcePayload) :
    rawSourceDegreeParser.verdict (frontierDegreeStream p) = frontierSourceDegreeFive p := by
  obtain ⟨n, m, source⟩ := p
  rw [frontierDegreeStream_eq, rawSourceDegreeParser_verdict_source, frontierSourceDegreeFive_eq]

end UniqueGames.KMS.ComputationalEncoding
