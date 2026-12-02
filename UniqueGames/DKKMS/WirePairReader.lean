import UniqueGames.DKKMS.WirePair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder

namespace UniqueGames.DKKMS

open Turing.MultiTapeTM

/-- The current position in a doubled-bit frame. -/
inductive WirePairState
  | start | zero | one | suffix | invalid
  deriving DecidableEq

instance : Finite WirePairState :=
  Finite.of_surjective (fun i : Fin 5 =>
    [WirePairState.start, .zero, .one, .suffix, .invalid][i]) fun q => by
      cases q
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]

/-- Translate doubled-bit framing to Frontier's pair encoding in a single left-to-right pass. -/
@[simps q₀ step final]
def wirePairReader : Transducer Bool WirePairState where
  q₀ := .start
  step
    | .start, false => (.zero, [])
    | .start, true => (.one, [])
    | .zero, false => (.start, [true, false])
    | .one, true => (.start, [true, true])
    | .zero, true => (.suffix, [false])
    | .one, false => (.invalid, [])
    | .suffix, b => (.suffix, [b])
    | .invalid, _ => (.invalid, [])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

theorem wirePairReader_suffix (w : List Bool) : wirePairReader.run .suffix w = w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [Transducer.run_cons, ih]

theorem wirePairReader_encode (x y : List Bool) :
    wirePairReader.run .start (wirePair x y) = encPair encBits encBits (x, y) := by
  induction x with
  | nil =>
    change wirePairReader.run .start (false :: true :: y) = _
    simp [Transducer.run_cons, wirePairReader_suffix]
  | cons b x ih =>
    change wirePairReader.run .start (b :: b :: wirePair x y) = _
    cases b <;> simp [Transducer.run_cons, ih, encPair, frame]

/-- The bundled wire format as an encoding of two bit strings. -/
def wirePairEncoding : (List Bool × List Bool) ↪ List Bool :=
  ⟨fun p => wirePair p.1 p.2, fun _ _ h =>
    let ⟨hx, hy⟩ := wirePair_inj h
    Prod.ext hx hy⟩

theorem wireTransducer_computableInPolyTime (T : Transducer Bool WirePairState) :
    ComputableInPolyTime (T.run T.q₀) encBits encBits := by
  have hcert : ComputableInDegree (T.run T.q₀) encBits encBits 1 1 := by
    refine ⟨⟨fun w => 2 * w.length + 3, fun _ => 0,
      ⟨3, fun _ => by simp only [encBits, Function.Embedding.refl_apply, pow_one]; omega⟩,
      DegreeBounded.const 0, 0, _, inferInstance, T.toTM, T.computesInTimeAndSpace_toTM⟩,
      ⟨3, fun w => ?_⟩⟩
    have hlen := (T.computesInTimeAndSpace_toTM w).length_output_le
    simpa only [encBits, Function.Embedding.refl_apply, pow_one] using
      hlen.trans (by omega : 2 * w.length + 3 ≤ 3 * (w.length + 1))
  exact hcert.computableInPolyTime

theorem wirePairEncoding_to_encPair_computableInPolyTime :
    ComputableInPolyTime (id : List Bool × List Bool → List Bool × List Bool)
      wirePairEncoding (encPair encBits encBits) := by
  have hword : ComputableInPolyTime wirePairEncoding wirePairEncoding encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  apply ((wireTransducer_computableInPolyTime wirePairReader).comp hword).of_enc_eq
  rintro ⟨x, y⟩
  exact (wirePairReader_encode x y).symm

theorem wirePairEncoding_fst_computableInPolyTime :
    ComputableInPolyTime Prod.fst wirePairEncoding encBits :=
  (ComputableInPolyTime.fst encBits encBits).comp wirePairEncoding_to_encPair_computableInPolyTime

theorem wirePairEncoding_snd_computableInPolyTime :
    ComputableInPolyTime Prod.snd wirePairEncoding encBits :=
  (ComputableInPolyTime.snd encBits encBits).comp wirePairEncoding_to_encPair_computableInPolyTime

theorem wirePairReader_invalid (w : List Bool) : wirePairReader.run .invalid w = [] := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [Transducer.run_cons, ih]

theorem unframe_wirePairReader (w : List Bool) :
    unframe (wirePairReader.run .start w) = wirePairPrefix w := by
  induction w using List.twoStepInduction with
  | nil => rfl
  | singleton b => cases b <;> rfl
  | cons_cons a b w ih _ =>
    cases a <;> cases b <;>
      simp [Transducer.run_cons, wirePairReader_invalid, wirePairPrefix, unframe, ih]

theorem wirePairPrefix_computableInPolyTime :
    ComputableInPolyTime wirePairPrefix encBits encBits := by
  have h := ((ComputableInPolyTime.fst encBits encBits).comp
    (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime).comp
    (wireTransducer_computableInPolyTime wirePairReader)
  exact h.of_enc_eq fun w => (unframe_wirePairReader w).symm

/-- Follow the framing transitions and emit one bit indicating whether the separator was read. -/
@[simps q₀ step final]
def wirePairCheck : Transducer Bool WirePairState where
  q₀ := .start
  step q b := ((wirePairReader.step q b).1, [])
  final q := [decide (q = .suffix)]
  length_step_le _ _ := by simp
  length_final_le _ := by simp

theorem wirePairCheck_finished (q : WirePairState)
    (hq : q = .suffix ∨ q = .invalid) (w : List Bool) :
    wirePairCheck.run q w = [decide (q = .suffix)] := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rcases hq with rfl | rfl <;> simp [Transducer.run_cons, ih]

theorem wirePairCheck_read (r w : List Bool) :
    wirePairCheck.run .start w = [(readWirePair r w).isSome] := by
  induction w using List.twoStepInduction generalizing r with
  | nil => rfl
  | singleton b => cases b <;> rfl
  | cons_cons a b w ih _ =>
    cases a <;> cases b <;>
      simp [Transducer.run_cons, readWirePair, wirePairCheck_finished]
    all_goals apply ih

/-- The Frontier machine accepts exactly the well-formed frames and returns both words. -/
theorem decodeWirePair_computableInPolyTime :
    ComputableInPolyTime decodeWirePair? encBits (encOption (encPair encBits encBits)) := by
  have hvalid : ComputableInPolyTime (fun w => (decodeWirePair? w).isSome) encBits encBool :=
    (wireTransducer_computableInPolyTime wirePairCheck).of_enc_eq fun w =>
      (wirePairCheck_read [] w).symm
  let pairDecoder := Decoder.pair Decoder.bits Decoder.bits
  have hpair := pairDecoder.computableInPolyTime.comp
    (wireTransducer_computableInPolyTime wirePairReader)
  have hsome : ComputableInPolyTime
      (fun p : List Bool × List Bool => some p)
      (encPair encBits encBits) (encOption (encPair encBits encBits)) := by fun_prop
  apply (ComputableInPolyTime.ite' hvalid (hsome.comp hpair)
    (ComputableInPolyTime.const none)).of_enc_eq
  intro w
  cases h : decodeWirePair? w with
  | none => simp
  | some p =>
    obtain ⟨x, y⟩ := p
    rw [eq_wirePair_of_decodeWirePair h]
    simp only [Option.isSome_some, ite_true, Function.comp_apply,
      wirePairReader_q₀, wirePairReader_encode]
    rw [pairDecoder.decode_enc]

theorem wirePairSuffix_computableInPolyTime :
    ComputableInPolyTime wirePairSuffix encBits encBits :=
  ComputableInPolyTime.optionElimWithInput decodeWirePair_computableInPolyTime
    (ComputableInPolyTime.const [])
    ((ComputableInPolyTime.snd encBits encBits).comp
      (ComputableInPolyTime.snd encBits (encPair encBits encBits)))

theorem iterate_wirePairSuffix_computableInPolyTime (i : ℕ) :
    ComputableInPolyTime (wirePairSuffix^[i]) encBits encBits := by
  induction i with
  | zero => exact ComputableInPolyTime.id'
  | succ i ih =>
    rw [Function.iterate_succ']
    exact wirePairSuffix_computableInPolyTime.comp ih

end UniqueGames.DKKMS
