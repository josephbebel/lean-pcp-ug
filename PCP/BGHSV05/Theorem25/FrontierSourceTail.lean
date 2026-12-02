import PCP.BGHSV05.Theorem25.FrontierRepeat
import PCP.BGHSV05.Theorem25.FrontierRepeatCount
import PCP.BGHSV05.Machine.EccStage.FrontierCompare

/-! # Native source simulation tail on decoded fields -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

abbrev SourceTailFields := (ℕ × ℕ) × (List Bool × List Bool)

def sourceTailEncoding : SourceTailFields ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encPair encBits encBits)

def sourceTailSize (p : SourceTailFields) : ℕ := (sourceTailEncoding p).length

theorem sourceTailSize_eq (p : SourceTailFields) :
    sourceTailSize p = 4 * p.1.1 + 2 * p.1.2 + 2 * p.2.1.length + p.2.2.length + 4 := by
  simp only [sourceTailSize, sourceTailEncoding, encPair_apply, List.length_append, length_frame,
    encUnary_apply, List.length_replicate, encBits_apply]
  omega

def sourceTailBlock (p : SourceTailFields) : List Bool := p.2.2.take p.1.2

def sourceTailRepeat (p : SourceTailFields) : List Bool :=
  sourceRepeatWord (sourceTailBlock p, hatRepeatCount p.1.1 p.1.2)

theorem computableInO_sourceTailRepeat :
    ComputableInO sourceTailRepeat sourceTailEncoding encBits sourceTailSize sourceTailSize := by
  have hid : ComputableInO (id : SourceTailFields → SourceTailFields)
      sourceTailEncoding sourceTailEncoding sourceTailSize sourceTailSize := ComputableInO.id'
  have hk := hid.fst'.snd'
  have hy := hid.snd'.snd'
  have hblock : ComputableInO sourceTailBlock sourceTailEncoding encBits
      sourceTailSize sourceTailSize :=
    (ComputableInDegree.bitsTake.inO_one.comp_linear (hy.prod hk)).mono 2
      (fun p => by omega) (fun p => by omega)
  have hcount := computableInO_hatRepeatCount.comp hid.fst'
  have hin := hblock.prod hcount
  have hrep : ComputableInO sourceRepeatWord (encPair encBits encUnary) encBits
      sourceRepeatBudget sourceRepeatBudget := by
    apply (computableInBigO_sourceRepeatWord.weaken ⟨1, fun p => by omega⟩ ?_).with_output_bound
    · refine ⟨1, fun p => ?_⟩
      rcases p with ⟨w, r⟩
      simp only [encBits_apply, sourceRepeatWord_length, Nat.one_mul, sourceRepeatBudget]
      nlinarith
    · refine ⟨1, fun p => ?_⟩
      simp only [Nat.one_mul, sourceRepeatBudget]
      nlinarith
  refine (hrep.comp hin).mono 10 ?_ ?_ <;> intro p <;>
    have hb := sourceRepeatBudget_hatRepeatCount p.1.1 p.1.2 (sourceTailBlock p)
      (by simp [sourceTailBlock, List.length_take]) <;>
    simp only [sourceTailSize_eq, Function.comp_apply, id_eq] at * <;>
    omega

theorem computableInO_sourceTailUnaryEq :
    ComputableInO (fun p : ℕ × ℕ => decide (p.1 = p.2)) (encPair encUnary encUnary) encBool
      (fun p => (encPair encUnary encUnary p).length)
      (fun p => (encPair encUnary encUnary p).length) := by
  have hcopy : ComputableInO (fun p : ℕ × ℕ =>
      (List.replicate p.1 true, List.replicate p.2 true)) (encPair encUnary encUnary)
      (encPair encBits encBits) (fun p => (encPair encUnary encUnary p).length)
      (fun p => (encPair encUnary encUnary p).length) := .of_eq fun _ => rfl
  refine (computableInO_eccCompareBits.comp_linear hcopy).of_enc_eq fun p => ?_
  simp only [Function.comp_apply, encBool_apply]
  congr 1
  by_cases h : p.1 = p.2
  · simp [h]
  · have hl : List.replicate p.1 true ≠ List.replicate p.2 true := fun he =>
      h (by simpa using congrArg List.length he)
    simp [h, hl]

def sourceTailAccept (p : SourceTailFields) : Bool :=
  decide (p.1.2 ≠ 0 ∧ hatRepeatCount p.1.1 p.1.2 ≠ 0 ∧
    hatCompleteLength p.1.1 p.1.2 = p.2.2.length ∧
    p.2.2.take (hatRepeatCount p.1.1 p.1.2 * p.1.2) = sourceTailRepeat p)

theorem computableInO_sourceTailAccept :
    ComputableInO sourceTailAccept sourceTailEncoding encBool sourceTailSize sourceTailSize := by
  have hid : ComputableInO (id : SourceTailFields → SourceTailFields) sourceTailEncoding
      sourceTailEncoding sourceTailSize sourceTailSize := ComputableInO.id'
  have ht := hid.fst'.fst'
  have hk := hid.fst'.snd'
  have hy := hid.snd'.snd'
  have hr := computableInO_hatRepeatCount.comp hid.fst'
  have hl := computableInO_hatRepeatLength.comp hid.fst'
  have hz : ComputableInO (fun _ : SourceTailFields => 0) sourceTailEncoding encUnary
      sourceTailSize sourceTailSize := .const 0
  have hK := (computableInO_sourceTailUnaryEq.comp_linear (hk.prod hz)).not'
  have hR := (computableInO_sourceTailUnaryEq.comp_linear (hr.prod hz)).not'
  have hylen := ComputableInO.lengthUnary.comp_linear hy
  have hadd := ComputableInDegree.unaryAdd (d := 1) (e := 1)
    (ComputableInDegree.fst encUnary encUnary) (ComputableInDegree.snd encUnary encUnary)
    (by decide) (by decide)
  have hsum := hadd.inO_one.comp_linear (hl.prod ht)
  have hlen := computableInO_sourceTailUnaryEq.comp_linear (hsum.prod hylen)
  have hp := ComputableInDegree.bitsTake.inO_one.comp_linear (hy.prod hl)
  have heq := computableInO_eccCompareBits.comp_linear (hp.prod computableInO_sourceTailRepeat)
  have h := hK.and' (hR.and' (hlen.and' heq))
  refine (h.of_enc_eq fun p => ?_).mono 20 ?_ ?_
  · simp [sourceTailAccept, Function.comp_apply, hatCompleteLength]
  all_goals
    intro p
    simp only [id_eq, sourceTailSize_eq]
    omega

def frontierSourceTail (p : SourceTailFields) : List Bool :=
  if sourceTailAccept p then
    bghsv2Frame (p.2.1 ++ sourceTailBlock p) ++
      p.2.2.drop (hatRepeatCount p.1.1 p.1.2 * p.1.2)
  else []

theorem computableInO_frontierSourceTail :
    ComputableInO frontierSourceTail sourceTailEncoding encBits sourceTailSize sourceTailSize := by
  have hid : ComputableInO (id : SourceTailFields → SourceTailFields) sourceTailEncoding
      sourceTailEncoding sourceTailSize sourceTailSize := ComputableInO.id'
  have hx := hid.snd'.fst'
  have hy := hid.snd'.snd'
  have hk := hid.fst'.snd'
  have hblock := ComputableInDegree.bitsTake.inO_one.comp_linear (hy.prod hk)
  have hf := computableInO_bghsv2Frame.comp_linear (hx.bitsAppend' hblock)
  have hl := computableInO_hatRepeatLength.comp hid.fst'
  have hd := ComputableInDegree.bitsDrop.inO_one.comp_linear (hy.prod hl)
  have he : ComputableInO (fun _ : SourceTailFields => []) sourceTailEncoding encBits
      sourceTailSize sourceTailSize := .const []
  have h := computableInO_sourceTailAccept.ite (hf.bitsAppend' hd) he
  refine (h.of_enc_eq fun _ => rfl).mono 8 ?_ ?_ <;>
    intro p <;> simp only [id_eq, sourceTailSize_eq] <;> split <;> omega

theorem frontierSourceTail_eq_explicit (T K : ℕ) (xs y : List Bool) :
    frontierSourceTail ((T, K), (xs, y)) = sourceEmitExplicit (bghsv2UnaryNat T ++
      (bghsv2Frame (bghsv2UnaryNat K ++ xs) ++ y)) := by
  have hT := bghsv2DecodeUnary_eq_some_iff.mpr
    (rfl : bghsv2UnaryNat T ++ (bghsv2Frame (bghsv2UnaryNat K ++ xs) ++ y) = _)
  have hf := bghsv2DecodeFrame_eq_some_iff.mpr
    (rfl : bghsv2Frame (bghsv2UnaryNat K ++ xs) ++ y = _)
  have hk := bghsv2DecodeUnary_eq_some_iff.mpr (rfl : bghsv2UnaryNat K ++ xs = _)
  simp only [sourceEmitExplicit, hT, hf, hk]
  by_cases h : K ≠ 0 ∧ hatRepeatCount T K ≠ 0 ∧ hatCompleteLength T K = y.length
  · have hfit : hatRepeatCount T K * K ≤ y.length := by
      rw [← h.2.2]
      exact Nat.le_add_right _ _
    have hc := sourceBlocksConsistent_iff_repeat (hatRepeatCount T K) K y
      (Nat.pos_of_ne_zero h.1) hfit
    simp only [frontierSourceTail, sourceTailAccept, sourceTailBlock, sourceTailRepeat]
    simp [h.1, h.2.1, h.2.2, Nat.pos_iff_ne_zero, hc]
  · have h' : ¬ (0 < K ∧ 0 < hatRepeatCount T K ∧ hatCompleteLength T K = y.length) := by
      simpa only [Nat.pos_iff_ne_zero] using h
    have hraw : ¬ (0 < K ∧ 0 < hatRepeatCount T K ∧ hatCompleteLength T K = y.length ∧
        sourceBlocksConsistent (hatRepeatCount T K) K y) := fun hc => h' ⟨hc.1, hc.2.1, hc.2.2.1⟩
    have htyped : sourceTailAccept ((T, K), (xs, y)) = false := by
      apply decide_eq_false
      intro hc
      exact h ⟨hc.1, hc.2.1, hc.2.2.1⟩
    simp only [frontierSourceTail, htyped, Bool.false_eq_true, ite_false, hraw]

/-- A failed field decode yields width zero, so the tail rejects that input. -/
def parseSourceTail (w : List Bool) : SourceTailFields :=
  let t := (bghsv2DecodeUnary w).getD (0, [])
  let f := (bghsv2DecodeFrame t.2).getD ([], [])
  let k := (bghsv2DecodeUnary f.1).getD (0, [])
  ((t.1, k.1), (k.2, f.2))

theorem computableInO_parseSourceTail :
    ComputableInO parseSourceTail encBits sourceTailEncoding List.length List.length := by
  have ht := computableInO_bghsv2DecodeUnary.optionGetD (0, [])
  have hf := (computableInO_bghsv2DecodeFrame.comp_linear ht.snd').optionGetD ([], [])
  have hk := (computableInO_bghsv2DecodeUnary.comp_linear hf.fst').optionGetD (0, [])
  have h := (ht.fst'.prod hk.fst').prod (hk.snd'.prod hf.snd')
  exact (h.of_enc_eq fun _ => rfl).mono 4 (fun p => by omega) (fun p => by omega)

theorem frontierSourceTail_parse_eq_explicit (w : List Bool) :
    frontierSourceTail (parseSourceTail w) = sourceEmitExplicit w := by
  have hu : bghsv2DecodeUnary [] = none := rfl
  have hf : bghsv2DecodeFrame [] = none := rfl
  cases ht : bghsv2DecodeUnary w with
  | none => simp [sourceEmitExplicit, frontierSourceTail, sourceTailAccept, parseSourceTail, ht, hu, hf]
  | some t =>
    obtain ⟨T, suffix⟩ := t
    cases hframe : bghsv2DecodeFrame suffix with
    | none =>
      simp [sourceEmitExplicit, frontierSourceTail, sourceTailAccept, parseSourceTail, ht, hframe, hu]
    | some frame =>
      obtain ⟨msg, y⟩ := frame
      cases hk : bghsv2DecodeUnary msg with
      | none =>
        simp [sourceEmitExplicit, frontierSourceTail, sourceTailAccept, parseSourceTail, ht, hframe, hk]
      | some k =>
        obtain ⟨K, xs⟩ := k
        have hw := bghsv2DecodeUnary_eq_some_iff.mp ht
        have hs := bghsv2DecodeFrame_eq_some_iff.mp hframe
        have hm := bghsv2DecodeUnary_eq_some_iff.mp hk
        simp only [parseSourceTail, ht, hframe, hk, Option.getD_some]
        rw [hw, hs, hm]
        exact frontierSourceTail_eq_explicit T K xs y

theorem computableInO_sourceEmitExplicit :
    ComputableInO sourceEmitExplicit encBits encBits List.length List.length :=
  (computableInO_frontierSourceTail.comp_linear computableInO_parseSourceTail).of_enc_eq
    fun w => congrArg encBits (frontierSourceTail_parse_eq_explicit w).symm

end PCP.BGHSV05
