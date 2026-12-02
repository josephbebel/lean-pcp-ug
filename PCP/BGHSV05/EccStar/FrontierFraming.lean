import PCP.BGHSV05.Machine.EccStage.FrontierRequest
import PCP.BGHSV05.Machine.Transducer.Circuit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words

/-! Linear CSLib Frontier certificates for the ECC generator's self-delimiting frames. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

theorem computableInO_bghsv2Frame :
    ComputableInO bghsv2Frame encBits encBits List.length List.length := by
  have htag := computableInO_eccUnaryTag.comp_linear ComputableInO.lengthUnary
  have hcopy : ComputableInO (fun w : List Bool => w) encBits encBits
      List.length List.length := ComputableInO.id'
  exact ((htag.bitsAppend' hcopy).of_enc_eq fun _ => rfl).mono 2
    (fun _ => by omega) (fun _ => by omega)

theorem computableInO_bghsv2DecodeFrame :
    ComputableInO bghsv2DecodeFrame encBits (encOption (encPair encBits encBits))
      List.length List.length := by
  have hparse := computableInO_bghsv2DecodeUnary
  have hfields := hparse.optionGetD (0, [])
  have hm := hfields.fst'
  have hrest := hfields.snd'
  have hlen := ComputableInO.lengthUnary.comp_linear hrest
  have hfit := computableInO_eccUnaryLe.comp_linear (hm.prod hlen)
  have hvalid := hparse.optionIsSome.and' hfit
  have hcuts := hrest.prod hm
  have htake := ComputableInDegree.bitsTake.inO_one.comp_linear hcuts
  have hdrop := ComputableInDegree.bitsDrop.inO_one.comp_linear hcuts
  have hresult := ComputableInO.some'.comp_linear (htake.prod hdrop)
  have h := hvalid.ite hresult (ComputableInO.const none)
  refine (h.of_enc_eq fun w => ?_).mono 7 (fun w => ?_) (fun w => ?_)
  · cases hp : bghsv2DecodeUnary w with
    | none => simp [bghsv2DecodeFrame, hp]
    | some p =>
      obtain ⟨m, rest⟩ := p
      by_cases hm : m ≤ rest.length <;> simp [bghsv2DecodeFrame, hp, hm]
  all_goals simp only [encBits_apply]; split <;> omega

theorem encodePosNum_eq_natBits (n : PosNum) :
    Computability.encodePosNum n = (n : ℕ).bits := by
  induction n with
  | one => rfl
  | bit0 n ih =>
    rw [Computability.encodePosNum, PosNum.cast_bit0, ← two_mul,
      Nat.bit0_bits _ (Nat.ne_of_gt n.to_nat_pos), ih]
  | bit1 n ih =>
    rw [Computability.encodePosNum, PosNum.cast_bit1, ← two_mul, Nat.bit1_bits, ih]

theorem encodeNat_eq_encNat (n : ℕ) : Computability.encodeNat n = encNat n := by
  have hcast := Num.to_of_nat n
  cases h : (n : Num) with
  | zero =>
    have hn : n = 0 := by simpa [h] using hcast.symm
    subst n
    rfl
  | pos p =>
    have hn : (p : ℕ) = n := by simpa [h] using hcast
    rw [Computability.encodeNat, h, Computability.encodeNum, encodePosNum_eq_natBits, hn,
      encNat_apply]

theorem computableInO_natField :
    ComputableInO natField encNat encBits
      (fun n => (encNat n).length) (fun n => (encNat n).length) := by
  have hcopy : ComputableInO Computability.encodeNat encNat encBits
      (fun n => (encNat n).length) (fun n => (encNat n).length) :=
    .of_eq fun n => encodeNat_eq_encNat n
  exact (computableInO_bghsv2Frame.comp_linear hcopy).of_enc_eq fun _ => rfl

/-- Carry the last bit in finite control, accepting the empty representation of zero. -/
def eccCanonicalBinaryT : Transducer Bool Bool where
  q₀ := true
  step _ b := (b, [])
  final b := [b]
  length_step_le _ _ := by simp
  length_final_le _ := by simp

theorem eccCanonicalBinaryT_run (b : Bool) (w : List Bool) :
    eccCanonicalBinaryT.run b w = [w.getLastD b] := by
  induction w generalizing b with
  | nil => rfl
  | cons x w ih =>
    rw [List.getLastD_cons, Transducer.run_cons]
    exact ih x

theorem computableInO_eccCanonicalBinary :
    ComputableInO (fun w : List Bool => w.getLastD true) encBits encBool
      List.length List.length :=
  (ComputableInDegree.of_transducer eccCanonicalBinaryT fun w =>
    (eccCanonicalBinaryT_run true w).symm).inO_one

theorem eccCanonicalBinary_encodePosNum (p : PosNum) (b : Bool) :
    (Computability.encodePosNum p).getLastD b = true := by
  induction p generalizing b with
  | one => rfl
  | bit0 p ih => rw [Computability.encodePosNum, List.getLastD_cons]; exact ih false
  | bit1 p ih => rw [Computability.encodePosNum, List.getLastD_cons]; exact ih true

theorem eccCanonicalBinary_encodeNat (n : ℕ) : (Computability.encodeNat n).getLastD true = true := by
  unfold Computability.encodeNat
  cases (n : Num) with
  | zero => rfl
  | pos p => exact eccCanonicalBinary_encodePosNum p true

theorem eccCanonicalBinary_ofBits (w : List Bool) (h : w.getLastD true = true) :
    encNat (ofBits w) = w := by
  rw [encNat_apply, bits_ofBits, List.rdropWhile_eq_self_iff]
  intro hn
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hn] at h
  change w.getLast hn = true at h
  simp [h]

/-- Retain exactly those frames which contain a canonical binary payload. -/
def eccDecodeCanonicalFrame (w : List Bool) : Option (List Bool × List Bool) :=
  (bghsv2DecodeFrame w).filter fun p => p.1.getLastD true

theorem eccDecodeCanonicalFrame_encoding (w : List Bool) :
    encOption (encPair encNat encBits) (bghsv2DecodeNatFrame w) =
      encOption (encPair encBits encBits) (eccDecodeCanonicalFrame w) := by
  cases h : bghsv2DecodeFrame w with
  | none => simp [bghsv2DecodeNatFrame, eccDecodeCanonicalFrame, h]
  | some p =>
    obtain ⟨payload, tail⟩ := p
    have hword := bghsv2DecodeFrame_eq_some_iff.mp h
    by_cases hc : payload.getLastD true = true
    · have hcanonical := eccCanonicalBinary_ofBits payload hc
      have hdecode : bghsv2DecodeNatFrame w = some (ofBits payload, tail) :=
        bghsv2DecodeNatFrame_eq_some_iff.mpr (by
          rwa [encodeNat_eq_encNat, hcanonical])
      simp [eccDecodeCanonicalFrame, hdecode, h, hc, Option.filter, encOption, encPair, hcanonical,
        -List.getLastD_eq_getLast?, -encNat_apply]
    · have hn : ¬ Computability.encodeNat (Computability.decodeNat payload) = payload := by
        intro he
        apply hc
        rw [← he]
        exact eccCanonicalBinary_encodeNat _
      simp [bghsv2DecodeNatFrame, eccDecodeCanonicalFrame, h, hc, hn, Option.filter,
        -List.getLastD_eq_getLast?]

/-- Decode canonical binary numeral frames in time linear in the entire input word. -/
theorem computableInO_bghsv2DecodeNatFrame :
    ComputableInO bghsv2DecodeNatFrame encBits (encOption (encPair encNat encBits))
      List.length List.length := by
  have hframe := computableInO_bghsv2DecodeFrame
  have hfields := hframe.optionGetD ([], [])
  have htest := computableInO_eccCanonicalBinary.comp_linear hfields.fst'
  have h := htest.ite hframe (ComputableInO.const none)
  refine (h.of_enc_eq fun w => ?_).mono 2 (fun w => ?_) (fun w => ?_)
  · rw [eccDecodeCanonicalFrame_encoding]
    cases hd : bghsv2DecodeFrame w with
    | none => simp [eccDecodeCanonicalFrame, hd]
    | some p =>
      obtain ⟨payload, tail⟩ := p
      by_cases hc : payload.getLastD true = true <;>
        simp [eccDecodeCanonicalFrame, hd, hc, Option.filter, -List.getLastD_eq_getLast?]
  all_goals simp only [encBits_apply]; split <;> omega

end PCP.BGHSV05
