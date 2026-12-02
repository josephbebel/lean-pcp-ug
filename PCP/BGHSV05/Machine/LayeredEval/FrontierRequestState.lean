import PCP.BGHSV05.Machine.LayeredEval.FrontierLayerWire
import PCP.BGHSV05.Machine.LayeredEval.FrontierTokenizer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible

/-! Build the evaluator's working width from the length of the original request. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

def evaluatorSuffixReader : InputReader Bool Unit where
  q₀ := ()
  step _ b := (some (), some b)

theorem evaluatorSuffixReader_read (w : List Bool) :
    evaluatorSuffixReader.read evaluatorSuffixReader.q₀ w = (w, w.length) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [InputReader.read_cons_of_some (q' := evaluatorSuffixReader.q₀) _ _ rfl]
    rw [ih]
    rfl

/-- Tokenize the request prefix and transfer the untouched value suffix to work tape zero. -/
theorem transformsTapesAt_tokenizeWithSuffix (ps : List (List Bool))
    (hmarker : ∀ p ∈ ps, p ≠ [true, false]) (suffix : List Bool) :
    let header := frameTokenizerWire (ps ++ [[true, false]])
    let x := header ++ suffix
    TransformsTapesAt (frameTokenizerTM.seq (appendRead evaluatorSuffixReader (0 : Fin 1)))
      (fun input p ws => input = x ∧ p.val = 1 ∧ ws = (fun _ => []))
      (fun input _ _ p' ws' e => input = x ∧ p'.val = x.length + 1 ∧
        ws' = (fun _ => suffix) ∧ e = encList encBits (ps ++ [[true, false]]) ++ [true])
      ((3 * (frameTokenizerWire ps).length + 10) + (2 * suffix.length + 4))
      ((3 * (frameTokenizerWire ps).length + 11) + (suffix.length + 2)) := by
  intro header x
  let p₀ : Fin (x.length + 2) := ⟨header.length + 1, by simp [x]⟩
  have hdrop : x.drop (p₀.val - 1) = suffix := by simp [p₀, x]
  have h₀ : TransformsTapesAt frameTokenizerTM
      (fun input p ws => input = x ∧ p.val = 1 ∧ ws = (fun _ => []))
      (fun input _ _ p' ws' e => input = x ∧ p'.val = header.length + 1 ∧
        ws' = (fun _ => []) ∧ e = encList encBits (ps ++ [[true, false]]) ++ [true])
      (3 * (frameTokenizerWire ps).length + 10) (3 * (frameTokenizerWire ps).length + 11) :=
    (transformsTapesAt_frameTokenizer ps hmarker).imp
      (by rintro _ _ _ ⟨rfl, hp, hws⟩; exact ⟨0, suffix, hp, hws, by simp [x, header]⟩)
      (by rintro _ _ _ _ _ _ ⟨hi, hp, _⟩ ⟨hp', hws, he⟩
          exact ⟨hi, by rw [hp', hp]; simp [header, Nat.add_comm], hws, he⟩) le_rfl le_rfl
  have h₁ : TransformsTapesAt (appendRead evaluatorSuffixReader (0 : Fin 1))
      (fun input p ws => input = x ∧ p.val = header.length + 1 ∧ ws = (fun _ => []))
      (fun input _ _ p' ws' e => input = x ∧ p'.val = x.length + 1 ∧
        ws' = (fun _ => suffix) ∧ e = []) (2 * suffix.length + 4) (suffix.length + 2) := by
    have h := transformsTapesAt_appendRead evaluatorSuffixReader (0 : Fin 1) x p₀ (by simp [p₀]) []
    simp only [hdrop, evaluatorSuffixReader_read, List.nil_append, List.length_nil] at h
    refine h.imp (by rintro _ _ _ ⟨hi, hp, rfl⟩; exact ⟨hi, hp, rfl⟩) ?_ (by omega) (by omega)
    rintro _ _ _ _ _ _ ⟨hi, _, rfl⟩ ⟨hp', hws, he⟩
    refine ⟨hi, ?_, ?_, he⟩
    · simp only [hp', p₀, x, List.length_append]
      omega
    · rw [hws]
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      simp [hi]
  simpa only [List.append_nil] using h₀.seq_eq h₁

theorem bodyWidth_eq_binaryLength (n : ℕ) : bodyWidth n = (encNat (n + 1)).length + 2 := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  have hu : (n + 1).size ≤ Nat.log 2 (n + 1) + 1 :=
    Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) (n + 1))
  have hl : Nat.log 2 (n + 1) < (n + 1).size :=
    Nat.lt_size.mpr (Nat.pow_log_le_self 2 (by omega))
  unfold bodyWidth
  omega

/-- Compute the fixed address width in time linear in the raw request length. -/
theorem computableInO_bodyWidth :
    ComputableInO bodyWidth encUnary encUnary (fun n => n) (fun n => n) := by
  have hn : ComputableInDegree (fun n : ℕ => n + 1) encUnary encUnary 1 1 :=
    .unaryAdd (.id' (enc := encUnary)) (.const 1) (by decide) (by decide)
  have hbin : ComputableInO (fun n : ℕ => n) encUnary encNat
      (fun n => (encUnary n).length) (fun n => (encUnary n).length) := by
    simpa only [encUnary_apply, List.length_replicate] using ComputableInO.unaryToNat
  have hread : ComputableInDegree (fun n => encNat n) encNat encBits 1 1 :=
    (ComputableInDegree.id' (enc := encNat)).of_enc_eq fun _ => rfl
  have hlen := (hread.inO_one.comp_linear (hbin.comp_linear hn.inO_one)).bitsLengthUnary'
  have hlen' := hlen.computableInDegree .self .self le_rfl
  have hadd := ComputableInDegree.unaryAdd hlen' (ComputableInDegree.const 2)
    (show max 1 1 ≤ 1 by decide) (show max 1 1 ≤ 1 by decide)
  have h := hadd.inO_one.of_enc_eq (encC := encUnary) (g := bodyWidth)
    (fun n => congrArg encUnary (bodyWidth_eq_binaryLength n))
  simpa only [encUnary_apply, List.length_replicate] using h

def frontierRequestState (x : List Bool × List Bool) : FrontierLayerState :=
  (bodyWidth x.1.length, x.2)

/-- Once the tokenizer has exposed the value suffix, package it with a width
computed from the full original request. -/
theorem computableInO_frontierRequestState :
    ComputableInO frontierRequestState (encPair encBits encBits) frontierLayerStateEncoding
      (fun x => (encPair encBits encBits x).length) (fun x => (encPair encBits encBits x).length) := by
  have hwidth : ComputableInO bodyWidth encUnary encUnary
      (fun n => (encUnary n).length) (fun n => (encUnary n).length) := by
    simpa only [encUnary_apply, List.length_replicate] using computableInO_bodyWidth
  have h := (hwidth.comp_linear (ComputableInO.fst encBits encBits).bitsLengthUnary').prod
    (ComputableInO.snd encBits encBits)
  exact h.mono 2 (fun _ => by omega) (fun _ => by omega)

end PCP.BGHSV05
