import PCP.BGHSV05.Theorem25.UnpackSpec
import PCP.BGHSV05.EccStar.FrontierFraming
import PCP.BGHSV05.Machine.EccStage.FrontierCompare

/-! # Linear Frontier decoder for the geometric unpacker header -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

theorem computableInO_bghsv2DecodeMessage :
    ComputableInO bghsv2DecodeMessage encBits (encOption (encPair encBits (encPair encNat encNat)))
      List.length List.length := by
  have hx := computableInO_bghsv2DecodeFrame
  have hxv := hx.optionGetD ([], [])
  have ht := computableInO_bghsv2DecodeNatFrame.comp_linear hxv.snd'
  have htv := ht.optionGetD (0, [])
  have hk := computableInO_bghsv2DecodeNatFrame.comp_linear htv.snd'
  have hkv := hk.optionGetD (0, [])
  have hnil : ComputableInO (fun _ : List Bool => []) encBits encBits List.length List.length :=
    .const []
  have hend := computableInO_eccCompareBits.comp_linear (hkv.snd'.prod hnil)
  have hp := hx.optionIsSome.and' (ht.optionIsSome.and' (hk.optionIsSome.and' hend))
  have hsome := ComputableInO.some'.comp_linear (hxv.fst'.prod (htv.fst'.prod hkv.fst'))
  have hnone : ComputableInO (fun _ : List Bool => none) encBits
      (encOption (encPair encBits (encPair encNat encNat))) List.length List.length := .const none
  have h := hp.ite hsome hnone
  refine (h.of_enc_eq fun w => ?_).mono 8 ?_ ?_
  · cases hx : bghsv2DecodeFrame w with
    | none => simp [bghsv2DecodeMessage, hx, Function.comp_apply]
    | some x =>
      obtain ⟨x, rest⟩ := x
      cases ht : bghsv2DecodeNatFrame rest with
      | none => simp [bghsv2DecodeMessage, hx, ht, Function.comp_apply]
      | some t =>
        obtain ⟨T, tail⟩ := t
        cases hk : bghsv2DecodeNatFrame tail with
        | none => simp [bghsv2DecodeMessage, hx, ht, hk, Function.comp_apply]
        | some k =>
          obtain ⟨K, remain⟩ := k
          cases remain <;> simp [bghsv2DecodeMessage, hx, ht, hk, Function.comp_apply]
  all_goals
    intro w
    split <;> omega

end PCP.BGHSV05
