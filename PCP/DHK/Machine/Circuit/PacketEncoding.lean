import PCP.DHK.Machine.Circuit.Eval
import PCP.DHK.Machine.Dynamic.FrontierSplice

/-! Native framing and parsing for the algebraic-circuit predicate packet. -/

namespace PCP.DHK.Encoding

open UniqueGames.DKKMS Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open PCP.HPS.QuadEq (readUnary readUnary_computableInPolyTime unaryBits)

def encodeCircuitPacket (p width : List Bool) (count : ℕ)
    (env : Fin count → List Bool) (body : List Bool) : List Bool :=
  wirePair p (wirePair width (unaryBits count ++ encodeFinWords count env body))

/-- Read exactly the declared number of environment entries, leaving the circuit body verbatim. -/
def decodeCircuitEnvironment (count : ℕ) (bits : List Bool) : Option (List ℕ × List Bool) :=
  if fixedWordFramesValid count bits then
    some ((List.range count).map (fun k => Cslib.BitString.binaryValue (fixedWordAt k bits)),
      fixedWordTail count bits)
  else none

theorem decodeCircuitEnvironment_eq (count : ℕ) (bits : List Bool) :
    decodeCircuitEnvironment count bits =
      (decodeFinWords count bits).map (fun q =>
        (List.ofFn (fun i => Cslib.BitString.binaryValue (q.1 i)), q.2)) := by
  unfold decodeCircuitEnvironment
  rw [fixedWordFramesValid_decode]
  cases h : decodeFinWords count bits with
  | none => rfl
  | some q =>
    obtain ⟨words, tail⟩ := q
    rw [eq_encodeFinWords_of_decode_eq_some count bits words tail h]
    simp only [Option.isSome_some, ite_true, Option.map_some, fixedWordTail_encodeFinWords]
    congr 2
    apply List.ext_getElem
    · simp
    · intro k hk _
      have hlt : k < count := by simpa using hk
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rw [fixedWordAt_encodeFinWords count words tail ⟨k, hlt⟩]

abbrev encCircuitEnvironment : (List ℕ × List Bool) ↪ List Bool :=
  encPair (encList encNat) encBits

theorem decodeCircuitEnvironment_computableInPolyTime :
    ComputableInPolyTime (fun x : ℕ × List Bool => decodeCircuitEnvironment x.1 x.2)
      (encPair encUnary encBits) (encOption encCircuitEnvironment) := by
  let input := encPair encUnary encBits
  have hcount := fst encUnary encBits
  have hsrc := snd encUnary encBits
  have hw : ComputableInPolyTime (fun x : (ℕ × List Bool) × ℕ =>
      Cslib.BitString.binaryValue (fixedWordAt x.2 x.1.2))
      (encPair input encUnary) encNat :=
    bitsBinaryValue.comp (runtimeWordAt_computableInPolyTime.comp
      ((snd input encUnary).prod ((fst input encUnary).snd')))
  have hvalues := mapWithInput (f := fun x k => Cslib.BitString.binaryValue (fixedWordAt k x.2))
    (unary_range' hcount) hw
  exact ite' runtimeWordFramesValid_computableInPolyTime
    ((optionSome encCircuitEnvironment).comp (hvalues.prod runtimeWordTail_computableInPolyTime))
    (const none)

def decodeCircuitPayload (bits : List Bool) : Option (List ℕ × List Bool) :=
  (readUnary bits).bind fun q => decodeCircuitEnvironment q.1 q.2

theorem decodeCircuitPayload_computableInPolyTime :
    ComputableInPolyTime decodeCircuitPayload encBits (encOption encCircuitEnvironment) := by
  have hbody : ComputableInPolyTime (fun x : List Bool × (ℕ × List Bool) =>
      decodeCircuitEnvironment x.2.1 x.2.2) (encPair encBits (encPair encUnary encBits))
      (encOption encCircuitEnvironment) :=
    decodeCircuitEnvironment_computableInPolyTime.comp (snd encBits (encPair encUnary encBits))
  have h := readUnary_computableInPolyTime.optionElimWithInput
    (body := fun _ x => decodeCircuitEnvironment x.1 x.2) (const none) hbody
  apply h.of_enc_eq
  intro bits
  cases hd : readUnary bits <;> simp [decodeCircuitPayload, hd]

abbrev encCircuitPacketData : (ℕ × ℕ × List ℕ × List Bool) ↪ List Bool :=
  encPair encNat (encPair encNat encCircuitEnvironment)

/-- The modulus and constant width remain binary, even when their values are very large. -/
def decodeCircuitPacket (bits : List Bool) : Option (ℕ × ℕ × List ℕ × List Bool) :=
  if fixedWordFramesValid 2 bits then
    (decodeCircuitPayload (fixedWordTail 2 bits)).map fun q =>
      (Cslib.BitString.binaryValue (fixedWordAt 0 bits),
        Cslib.BitString.binaryValue (fixedWordAt 1 bits), q)
  else none

theorem decodeCircuitPacket_eq (bits : List Bool) :
    decodeCircuitPacket bits = (do
      let (p, rest) ← decodeWirePair? bits
      let (w, tail) ← decodeWirePair? rest
      let (count, data) ← readUnary tail
      let (environment, body) ← decodeFinWords count data
      return (Cslib.BitString.binaryValue p, Cslib.BitString.binaryValue w,
        List.ofFn (fun i => Cslib.BitString.binaryValue (environment i)), body)) := by
  unfold decodeCircuitPacket
  cases hp : decodeWirePair? bits with
  | none => simp [fixedWordFramesValid, hp]
  | some first =>
    obtain ⟨p, rest⟩ := first
    have he := eq_wirePair_of_decodeWirePair hp
    cases hw : decodeWirePair? rest with
    | none => simp [he, fixedWordFramesValid, hw]
    | some second =>
      obtain ⟨w, tail⟩ := second
      have hr := eq_wirePair_of_decodeWirePair hw
      simp only [he, hr, fixedWordFramesValid, fixedWordTail, fixedWordAt, decodeWirePair?_wirePair,
        wirePairSuffix_wirePair, wirePairPrefix_wirePair, Option.isSome_some, Bool.and_self,
        ite_true, decodeCircuitPayload, decodeCircuitEnvironment_eq]
      cases hc : readUnary tail with
      | none => simp [bind, hc]
      | some header =>
        obtain ⟨count, data⟩ := header
        cases hd : decodeFinWords count data <;> simp [bind, hc, hd]

theorem decodeCircuitPacket_computableInPolyTime :
    ComputableInPolyTime decodeCircuitPacket encBits (encOption encCircuitPacketData) := by
  have hdata := decodeCircuitPayload_computableInPolyTime.comp
    (fixedWordTail_computableInPolyTime 2)
  have hp := bitsBinaryValue.comp (fixedWordAt_computableInPolyTime 0)
  have hw := bitsBinaryValue.comp (fixedWordAt_computableInPolyTime 1)
  let data := encCircuitEnvironment
  have hin := fst encBits data
  have hout : ComputableInPolyTime
      (fun x : List Bool × (List ℕ × List Bool) =>
        (Cslib.BitString.binaryValue (fixedWordAt 0 x.1),
          Cslib.BitString.binaryValue (fixedWordAt 1 x.1), x.2))
      (encPair encBits data) encCircuitPacketData :=
    (hp.comp hin).prod ((hw.comp hin).prod (snd encBits data))
  exact ite' (fixedWordFramesValid_computableInPolyTime 2)
    (optionMapWithInput (f := fun bits q =>
      (Cslib.BitString.binaryValue (fixedWordAt 0 bits),
        Cslib.BitString.binaryValue (fixedWordAt 1 bits), q)) hdata hout) (const none)

def frontierCircuitPacketPredicate (bits : List Bool) : List Bool :=
  [match decodeCircuitPacket bits with
   | none => false
   | some (p, width, env, body) =>
       evalAlgCircuitPredicate p width env.length (fun i => env[i.val]) body]

end PCP.DHK.Encoding
