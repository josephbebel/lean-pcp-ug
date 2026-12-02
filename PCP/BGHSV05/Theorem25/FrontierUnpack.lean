import PCP.BGHSV05.Theorem25.FrontierUnpackCodec
import PCP.BGHSV05.Theorem25.FrontierUnpackRepeat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedParts

/-! # Native linear geometric unpack stage -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman.VariableLength

abbrev GeometricUnpackFields := (ℕ × ℕ) × (List Bool × List Bool)

def geometricUnpackEncoding : GeometricUnpackFields ↪ List Bool :=
  encPair (encPair encNat encNat) (encPair encBits encBits)

def geometricUnpackSize (p : GeometricUnpackFields) : ℕ := (geometricUnpackEncoding p).length

theorem geometricUnpack_bitsLength_le (p : GeometricUnpackFields) :
    p.2.2.length ≤ geometricUnpackSize p := by
  simp only [geometricUnpackSize, geometricUnpackEncoding, encPair_apply, List.length_append,
    length_frame, encBits_apply]
  omega

theorem computableInO_geometricQuarter :
    ComputableInO (fun w : List Bool => w.length / 4) encBits encUnary List.length List.length := by
  have h := Universal.Windowed.half_inO.comp_linear Universal.Windowed.half_inO
  refine (h.comp_linear ComputableInO.lengthUnary).of_enc_eq fun w => ?_
  simp only [Function.comp_apply, Nat.div_div_eq_div_mul]

def geometricUnpackGuard (p : GeometricUnpackFields) : Bool :=
  decide (p.1.1 ≤ p.2.2.length / 4 ∧ 0 < p.1.2 ∧ p.1.2 ≤ p.2.2.length / 4)

theorem computableInO_geometricUnpackGuard :
    ComputableInO geometricUnpackGuard geometricUnpackEncoding encBool
      geometricUnpackSize geometricUnpackSize := by
  have hid : ComputableInO (id : GeometricUnpackFields → GeometricUnpackFields)
      geometricUnpackEncoding geometricUnpackEncoding geometricUnpackSize geometricUnpackSize :=
    ComputableInO.id'
  have ht := hid.fst'.fst'
  have hk := hid.fst'.snd'
  have hw := hid.snd'.snd'
  have hnat : ComputableInO (fun n : ℕ => n) encUnary encNat
      (fun n => (encUnary n).length) (fun n => (encUnary n).length) := by
    simpa only [encUnary_apply, List.length_replicate] using ComputableInO.unaryToNat
  have hq := hnat.comp_linear (computableInO_geometricQuarter.comp_linear hw)
  have hz : ComputableInO (fun _ : GeometricUnpackFields => 0) geometricUnpackEncoding encNat
      geometricUnpackSize geometricUnpackSize := .const 0
  have hcmp := ComputableInDegree.natLt.inO_one
  have hT := (hcmp.comp_linear (hq.prod ht)).not'
  have hKpos := hcmp.comp_linear (hz.prod hk)
  have hK := (hcmp.comp_linear (hq.prod hk)).not'
  refine ((hT.and' (hKpos.and' hK)).of_enc_eq fun p => ?_).mono 8 ?_ ?_
  · have hnot (a b : ℕ) : (!decide (a < b)) = decide (b ≤ a) := by
      by_cases h : a < b
      · simp [h, Nat.not_le.mpr h]
      · simp [h, Nat.le_of_not_lt h]
    simp [geometricUnpackGuard, Function.comp_apply, hnot]
  all_goals intro p; omega

def frontierGeometricUnpack (p : GeometricUnpackFields) : List Bool :=
  if geometricUnpackGuard p then
    let q := p.2.2.length / 4
    let second := p.2.2.drop (2 * q)
    let block := second.take p.1.2
    if p.2.2.length = 4 * q ∧ second = bghsv2RepeatedList q block then
      bghsv2SimEncode p.1.1 (bghsv2Frame p.2.1 ++ block)
    else []
  else []

theorem computableInO_geometricDouble :
    ComputableInO (fun n : ℕ => 2 * n) encUnary encUnary
      (fun n => (encUnary n).length) (fun n => (encUnary n).length) := by
  have hid := ComputableInDegree.id' (enc := encUnary)
  have h := ComputableInDegree.unaryAdd (d := 1) (e := 1) hid hid (by decide) (by decide)
  simpa only [Nat.two_mul] using h.inO_one

theorem computableInO_geometricUnaryTag :
    ComputableInO bghsv2UnaryNat encUnary encBits
      (fun n => (encUnary n).length) (fun n => (encUnary n).length) := by
  have hraw : ComputableInO (fun n : ℕ => List.replicate n true) encUnary encBits
      (fun n => (encUnary n).length) (fun n => (encUnary n).length) :=
    .of_eq fun _ => rfl
  have he : ComputableInO (fun _ : ℕ => [false]) encUnary encBits
      (fun n => (encUnary n).length) (fun n => (encUnary n).length) := .const _
  exact ((hraw.bitsAppend' he).of_enc_eq fun _ => rfl).mono 2
    (fun n => by omega) (fun n => by omega)

theorem computableInO_frontierGeometricUnpack :
    ComputableInO frontierGeometricUnpack geometricUnpackEncoding encBits
      geometricUnpackSize geometricUnpackSize := by
  have hid : ComputableInO (id : GeometricUnpackFields → GeometricUnpackFields)
      geometricUnpackEncoding geometricUnpackEncoding geometricUnpackSize geometricUnpackSize :=
    ComputableInO.id'
  have ht := ComputableInO.natToUnary.comp hid.fst'.fst'
  have hk := ComputableInO.natToUnary.comp hid.fst'.snd'
  have hx := hid.snd'.fst'
  have hw := hid.snd'.snd'
  have hq := computableInO_geometricQuarter.comp_linear hw
  have htwo := computableInO_geometricDouble.comp_linear hq
  have hfour := computableInO_geometricDouble.comp_linear htwo
  have hlen := computableInO_sourceTailUnaryEq.comp_linear
    ((ComputableInO.lengthUnary.comp_linear hw).prod hfour)
  have hsecond := ComputableInDegree.bitsDrop.inO_one.comp_linear (hw.prod htwo)
  have hblock := ComputableInDegree.bitsTake.inO_one.comp_linear (hsecond.prod hk)
  have hrep := computableInO_bghsv2RepeatedList.comp_linear (hq.prod hblock)
  have heq := computableInO_eccCompareBits.comp_linear (hsecond.prod hrep)
  have hout := (computableInO_geometricUnaryTag.comp_linear ht).bitsAppend'
    ((computableInO_bghsv2Frame.comp_linear hx).bitsAppend' hblock)
  have he : ComputableInO (fun _ : GeometricUnpackFields => []) geometricUnpackEncoding encBits
      geometricUnpackSize geometricUnpackSize := .const []
  have h := computableInO_geometricUnpackGuard.ite ((hlen.and' heq).ite hout he) he
  refine (h.of_enc_eq fun p => ?_).mono 32 ?_ ?_
  · simp only [frontierGeometricUnpack, Function.comp_apply, id_eq, Bool.and_eq_true,
      decide_eq_true_eq, bghsv2SimEncode]
    rw [show 2 * (2 * (p.2.2.length / 4)) = 4 * (p.2.2.length / 4) by omega]
  all_goals
    intro p
    simp only [id_eq]
    have hb := geometricUnpack_bitsLength_le p
    split
    · rename_i hp
      have hguard := of_decide_eq_true (show geometricUnpackGuard p = true from hp)
      have ht' : p.1.1 ≤ p.2.2.length := hguard.1.trans (Nat.div_le_self _ _)
      have hk' : p.1.2 ≤ p.2.2.length := hguard.2.2.trans (Nat.div_le_self _ _)
      split <;> omega
    · omega

def parseGeometricUnpack (w : List Bool) : GeometricUnpackFields :=
  let f := (bghsv2DecodeFrame w).getD ([], [])
  let m := (bghsv2DecodeMessage f.1).getD ([], 0, 0)
  ((m.2.1, m.2.2), (m.1, f.2))

theorem computableInO_parseGeometricUnpack :
    ComputableInO parseGeometricUnpack encBits geometricUnpackEncoding List.length List.length := by
  have hf := computableInO_bghsv2DecodeFrame.optionGetD ([], [])
  have hm := (computableInO_bghsv2DecodeMessage.comp_linear hf.fst').optionGetD ([], 0, 0)
  have h := hm.snd'.prod (hm.fst'.prod hf.snd')
  exact (h.of_enc_eq fun _ => rfl).mono 3 (fun _ => by omega) (fun _ => by omega)

theorem frontierGeometricUnpack_parse_eq_explicit (w : List Bool) :
    frontierGeometricUnpack (parseGeometricUnpack w) = bghsv2HatUnpackExplicit w := by
  have hm0 : bghsv2DecodeMessage [] = none := rfl
  cases hf : bghsv2DecodeFrame w with
  | none => simp [parseGeometricUnpack, frontierGeometricUnpack, geometricUnpackGuard,
      bghsv2HatUnpackExplicit, hf, hm0]
  | some frame =>
    obtain ⟨payload, bits⟩ := frame
    cases hm : bghsv2DecodeMessage payload with
    | none => simp [parseGeometricUnpack, frontierGeometricUnpack, geometricUnpackGuard,
        bghsv2HatUnpackExplicit, hf, hm]
    | some m =>
      obtain ⟨msg, T, K⟩ := m
      simp only [parseGeometricUnpack, frontierGeometricUnpack, geometricUnpackGuard,
        bghsv2HatUnpackExplicit, hf, hm, Option.getD_some]
      by_cases h : T ≤ bits.length / 4 ∧ 0 < K ∧ K ≤ bits.length / 4
      · simp [h]
      · have hn : ¬ (bits.length = 4 * (bits.length / 4) ∧ T ≤ bits.length / 4 ∧
            0 < K ∧ K ≤ bits.length / 4 ∧
              bits.drop (2 * (bits.length / 4)) = bghsv2RepeatedList (bits.length / 4)
                ((bits.drop (2 * (bits.length / 4))).take K)) :=
            fun hp => h ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
        simp [h, hn]

theorem computableInO_bghsv2HatUnpackExplicit :
    ComputableInO bghsv2HatUnpackExplicit encBits encBits List.length List.length :=
  (computableInO_frontierGeometricUnpack.comp_linear computableInO_parseGeometricUnpack).of_enc_eq
    fun w => congrArg encBits (frontierGeometricUnpack_parse_eq_explicit w).symm

/-- Normalize the source input after the ECC extraction step. -/
def frontierSourceHatEmit : List Bool → List Bool := sourceEmitExplicit ∘ bghsv2HatUnpackExplicit

theorem computableInO_frontierSourceHatEmit :
    ComputableInO frontierSourceHatEmit encBits encBits List.length List.length :=
  computableInO_sourceEmitExplicit.comp_linear computableInO_bghsv2HatUnpackExplicit

theorem geometricUnpack_drop_secondHalf (t : ℕ) (w : Fin (4 * t) → Bool) :
    (List.ofFn w).drop (2 * t) = List.ofFn (bghsv2SecondHalf t w) := by
  refine List.ext_getElem (by simp; omega) ?_
  intro n h₁ h₂
  simp [List.getElem_drop, bghsv2SecondHalf]

theorem bghsv2RepeatedList_take_original {t K : ℕ} (hK : 0 < K) (hKt : K ≤ t)
    (y : Fin K → Bool) : (bghsv2RepeatedList t (List.ofFn y)).take K = List.ofFn y := by
  have hr : 0 < hatRepeatCount t K := by
    change 0 < (t ⌈/⌉ K)
    rw [Nat.ceilDiv_eq_add_pred_div]
    exact Nat.div_pos (by omega) hK
  rw [bghsv2RepeatedList_eq_stream, List.take_take, Nat.min_eq_left (show K ≤ 2 * t by omega),
    List.length_ofFn]
  obtain ⟨r, er⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  rw [er]
  change ((List.ofFn y ++ sourceRepeatWord (List.ofFn y, r)) ++ _).take K = List.ofFn y
  rw [List.append_assoc, List.take_left' (by simp)]

theorem bghsv2HatUnpackExplicit_hatInput_frame (msg : List Bool) (T K t : ℕ)
    (hL : eccStarLength bghsv2EccData (bghsv2EncodeMessage msg T K).length ≤ t)
    (hT : T ≤ t) (hK : 0 < K) (hKt : K ≤ t) (y : Fin K → Bool) :
    bghsv2HatUnpackExplicit (bghsv2Frame (bghsv2EncodeMessage msg T K) ++
      List.ofFn (bghsv2HatInput msg T K t hL hK hKt y)) =
      bghsv2SimEncode T (bghsv2Frame msg ++ List.ofFn y) := by
  have htail := geometricUnpack_drop_secondHalf t (bghsv2HatInput msg T K t hL hK hKt y)
  rw [bghsv2HatInput_secondHalf, ← bghsv2RepeatedList_ofFn hK hKt] at htail
  simp only [bghsv2HatUnpackExplicit, bghsv2DecodeFrame_append, bghsv2DecodeMessage_encode,
    List.length_ofFn, Nat.mul_div_cancel_left t (by decide : 0 < 4), htail,
    bghsv2RepeatedList_take_original hK hKt, hT, hK, hKt, and_self, ite_true]

end PCP.BGHSV05
