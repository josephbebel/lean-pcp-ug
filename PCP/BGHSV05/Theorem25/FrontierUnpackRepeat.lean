import PCP.BGHSV05.Theorem25.FrontierSourceTail
import PCP.BGHSV05.Theorem25.UnpackSpec

/-! # Streaming form of the geometrically padded repetition -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman.VariableLength

theorem sourceRepeatWord_getD_mod (w : List Bool) (r i : ℕ)
    (hw : 0 < w.length) (hi : i < r * w.length) :
    (sourceRepeatWord (w, r)).getD i false = w.getD (i % w.length) false := by
  have ha : i / w.length < r := (Nat.div_lt_iff_lt_mul hw).mpr hi
  have hm := Nat.mod_lt i hw
  simpa only [Nat.mod_add_div] using sourceRepeatWord_getD w r (i / w.length) (i % w.length) ha hm

theorem bghsv2RepeatedList_eq_stream (t : ℕ) (w : List Bool) :
    bghsv2RepeatedList t w =
      (sourceRepeatWord (w, hatRepeatCount t w.length) ++
        List.replicate (2 * t - hatRepeatCount t w.length * w.length) false).take (2 * t) := by
  let r := hatRepeatCount t w.length
  let rep := sourceRepeatWord (w, r)
  have hlen : rep.length = r * w.length := sourceRepeatWord_length _ _
  have hp : 2 * t ≤ (rep ++ List.replicate (2 * t - r * w.length) false).length := by
    simp only [List.length_append, List.length_replicate, hlen]
    omega
  apply List.ext_getElem
  · rw [bghsv2RepeatedList_length, List.length_take, Nat.min_eq_left hp]
  · intro i hi1 hi2
    have hi : i < 2 * t := by simpa using hi1
    rw [List.getElem_take]
    simp only [bghsv2RepeatedList, List.getElem_map, List.getElem_range]
    change (if i < repeatCount t w.length * w.length then w.getD (i % w.length) false
      else false) = (rep ++ List.replicate (2 * t - r * w.length) false)[i]'(hi.trans_le hp)
    change (if i < r * w.length then w.getD (i % w.length) false else false) = _
    by_cases h : i < r * w.length
    · have hidx : i < rep.length := by rwa [hlen]
      have hw : 0 < w.length := by
        by_contra hz
        have he : w.length = 0 := by omega
        simp [he] at h
      rw [ite_eq_left h, List.getElem_append_left hidx, ← List.getD_eq_getElem _ _ hidx]
      exact (sourceRepeatWord_getD_mod w r i hw h).symm
    · have hidx : rep.length ≤ i := by omega
      rw [ite_eq_right h, List.getElem_append_right hidx]
      simp

theorem computableInO_unpackUnarySub :
    ComputableInO (fun p : ℕ × ℕ => p.1 - p.2) (encPair encUnary encUnary) encUnary
      (fun p => p.1 + p.2) (fun p => p.1 + p.2) := by
  apply computableInO_sourceUnaryArithmetic
    (ComputableInPolyTime.binary_sub' (by fun_prop) (by fun_prop))
  intro p
  omega

def unpackZerosTransducer : Transducer Bool Unit where
  q₀ := ()
  step _ _ := ((), [false])
  final _ := []
  length_step_le _ _ := by simp
  length_final_le _ := by simp

theorem unpackZerosTransducer_run (w : List Bool) :
    unpackZerosTransducer.run () w = List.replicate w.length false := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [Transducer.run_cons]
    change false :: unpackZerosTransducer.run () w = _
    rw [ih, List.length_cons, List.replicate_succ]

theorem computableInO_unpackZeros :
    ComputableInO (fun n : ℕ => List.replicate n false) encUnary encBits (fun n => n) (fun n => n) := by
  have h : ComputableInDegree (fun n : ℕ => List.replicate n false) encUnary encBits 1 1 :=
    ComputableInDegree.of_transducer unpackZerosTransducer fun n => by
      change List.replicate n false = unpackZerosTransducer.run () (List.replicate n true)
      rw [unpackZerosTransducer_run, List.length_replicate]
  simpa only [id_eq, encUnary_apply, List.length_replicate] using h.inO_one

theorem computableInO_bghsv2RepeatedList :
    ComputableInO (fun p : ℕ × List Bool => bghsv2RepeatedList p.1 p.2)
      (encPair encUnary encBits) encBits
      (fun p => (encPair encUnary encBits p).length) (fun p => (encPair encUnary encBits p).length) := by
  let e := encPair encUnary encBits
  have hid := ComputableInO.id' (encMid := e)
  have ht := hid.fst'
  have hw := hid.snd'
  have hk := ComputableInO.lengthUnary.comp_linear hw
  have hx : ComputableInO (fun _ : ℕ × List Bool => []) e encBits
      (fun p => (e p).length) (fun p => (e p).length) := .const []
  have hf := (ht.prod hk).prod (hx.prod hw)
  have hrep := computableInO_sourceTailRepeat.comp_linear hf
  have hrl := computableInO_hatRepeatLength.comp (ht.prod hk)
  have hdouble := ComputableInDegree.unaryAdd (d := 1) (e := 1)
    (ComputableInDegree.fst encUnary encBits) (ComputableInDegree.fst encUnary encBits)
    (by decide) (by decide)
  have hpad := computableInO_unpackUnarySub.comp (hdouble.inO_one.prod hrl)
  have hz := computableInO_unpackZeros.comp hpad
  have h := ComputableInDegree.bitsTake.inO_one.comp_linear
    ((hrep.bitsAppend' hz).prod hdouble.inO_one)
  refine (h.of_enc_eq fun p => ?_).mono 20 ?_ ?_
  · rw [bghsv2RepeatedList_eq_stream]
    simp only [encBits_apply, sourceTailRepeat, sourceTailBlock, Function.comp_apply,
      List.take_length]
    rw [Nat.two_mul]
  all_goals
    intro p
    simp only [e, encPair_apply, encBits_apply, encUnary_apply, List.length_append,
      List.length_replicate, length_frame, id_eq, Function.comp_apply]
    have hr : hatRepeatCount p.1 p.2.length * p.2.length ≤ p.1 + p.2.length := by
      change (p.1 ⌈/⌉ p.2.length) * p.2.length ≤ p.1 + p.2.length
      rw [Nat.ceilDiv_eq_add_pred_div]
      exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
    omega

end PCP.BGHSV05
