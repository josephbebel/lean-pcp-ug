import PCP.BGHSV05.EccStar.FrontierFraming
import PCP.BGHSV05.EccStar.Segments
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible

/-! The ECC request tail on native CSLib Frontier machines. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman Codes.Spielman.VariableLength

/-- Replace the bits of a nonzero length by zeros and append the two high bits of its scale. -/
def eccDyadicScaleT : Transducer Bool Bool where
  q₀ := false
  step _ _ := (true, [false])
  final seen := if seen then [false, true] else [true]
  length_step_le _ _ := by simp
  length_final_le seen := by cases seen <;> decide

theorem eccDyadicScaleT_run_true (w : List Bool) :
    eccDyadicScaleT.run true w = List.replicate (w.length + 1) false ++ [true] := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [Transducer.run_cons]
    change false :: eccDyadicScaleT.run true w = _
    rw [ih, List.length_cons, List.replicate_succ]
    rfl

theorem eccDyadicScaleT_run_false (w : List Bool) (h : w ≠ []) :
    eccDyadicScaleT.run false w = List.replicate (w.length + 1) false ++ [true] := by
  cases w with
  | nil => exact (h rfl).elim
  | cons b w =>
    rw [Transducer.run_cons]
    change false :: eccDyadicScaleT.run true w = _
    rw [eccDyadicScaleT_run_true, List.length_cons, List.replicate_succ]
    rfl

theorem eccSize_eq_succ_log2 {n : ℕ} (hn : n ≠ 0) : n.size = n.log2 + 1 := by
  rw [Nat.log2_eq_log_two]
  apply Nat.le_antisymm
  · exact Nat.size_le.mpr
      ((Nat.log_lt_iff_lt_pow (by decide) hn).mp (Nat.lt_succ_self _))
  · have h := (Nat.log_lt_iff_lt_pow (by decide) hn).mpr (Nat.lt_size_self n)
    omega

theorem eccDyadicDimension_eq_size {n : ℕ} (hn : n ≠ 0) :
    dyadicDimension n = n.size + 1 := by
  have hbit : Nat.bit true n = 2 * n + 1 := rfl
  rw [dyadicDimension, ite_eq_right hn, ← eccSize_eq_succ_log2 (show 2 * n + 1 ≠ 0 by omega),
    ← hbit, Nat.size_bit (by rw [hbit]; omega)]

theorem eccBits_two_pow (k : ℕ) : (2 ^ k : ℕ).bits = List.replicate k false ++ [true] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Nat.bit0_bits _ (by positivity), ih, List.replicate_succ]
    rfl

theorem computableInO_eccDyadicScale :
    ComputableInO dyadicScale encNat encNat
      (fun n => (encNat n).length) (fun n => (encNat n).length) := by
  refine (ComputableInDegree.of_transducer eccDyadicScaleT fun n => ?_).inO_one
  by_cases hn : n = 0
  · subst n
    rfl
  · have hbits : n.bits ≠ [] := fun h => hn (Nat.bits_eq_nil_iff.mp h)
    change (dyadicScale n).bits = eccDyadicScaleT.run false n.bits
    rw [eccDyadicScaleT_run_false n.bits hbits, dyadicScale, eccDyadicDimension_eq_size hn,
      eccBits_two_pow, Nat.size_eq_bits_len]

/-- Compute the unary dyadic scale in linear time in the original message length. -/
theorem computableInO_eccDyadicScale_length :
    ComputableInO (fun w : List Bool => dyadicScale w.length) encBits encUnary
      List.length List.length := by
  have h := ComputableInO.natToUnary.comp' <|
    computableInO_eccDyadicScale.comp_linear ComputableInO.lengthNat
  refine h.mono 5 (fun w => ?_) (fun w => ?_) <;> (
    have hscale := dyadicScale_upper w.length
    change w.length + dyadicScale w.length ≤ 5 * (w.length + 1)
    omega)

/-- Multiplication by a fixed constant is repeated unary concatenation. -/
theorem computableInO_eccUnaryMul (c : ℕ) :
    ComputableInO (fun n => c * n) encUnary encUnary
      (fun n => (encUnary n).length) (fun n => (encUnary n).length) := by
  induction c with
  | zero => simpa using (ComputableInO.const (encIn := encUnary) (encMid := encUnary) 0)
  | succ c ih =>
    have hid : ComputableInO (fun n => n) encUnary encUnary
        (fun n => (encUnary n).length) (fun n => (encUnary n).length) := ComputableInO.id'
    refine (ih.append hid (g := fun n => (c + 1) * n) (encOut := encUnary) ?_).mono 2
      (fun _ => by omega) (fun _ => by omega)
    intro n
    simp only [encUnary_apply, Nat.succ_mul, List.replicate_add]

theorem computableInO_eccUnarySub :
    ComputableInO (fun p : ℕ × ℕ => p.1 - p.2) (encPair encUnary encUnary) encUnary
      (fun p => (encPair encUnary encUnary p).length)
      (fun p => (encPair encUnary encUnary p).length) := by
  have hinput : ComputableInO (fun p : ℕ × ℕ => (encUnary p.1, p.2))
      (encPair encUnary encUnary) (encPair encBits encUnary)
      (fun p => (encPair encUnary encUnary p).length)
      (fun p => (encPair encUnary encUnary p).length) := .of_eq fun _ => rfl
  refine (ComputableInDegree.bitsDrop.inO_one.comp_linear hinput).of_enc_eq fun p => ?_
  simp [encUnary_apply, Function.comp_apply]

def eccUnaryZerosT : Transducer Bool Unit where
  q₀ := ()
  step _ _ := ((), [false])
  final _ := []
  length_step_le _ _ := by simp
  length_final_le _ := by simp

theorem eccUnaryZerosT_run (w : List Bool) :
    eccUnaryZerosT.run () w = List.replicate w.length false := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [Transducer.run_cons]
    change false :: eccUnaryZerosT.run () w = _
    rw [ih, List.length_cons, List.replicate_succ]

theorem computableInO_eccUnaryZeros :
    ComputableInO (fun n => List.replicate n false) encUnary encBits
      (fun n => (encUnary n).length) (fun n => (encUnary n).length) :=
  (ComputableInDegree.of_transducer eccUnaryZerosT fun n => by
    change List.replicate n false = eccUnaryZerosT.run () (encUnary n)
    rw [eccUnaryZerosT_run, encUnary_apply, List.length_replicate]).inO_one

/-- Prefix the decoded request with the computed dyadic scale. -/
def eccTailFields (w : List Bool) : ℕ × (ℕ × List Bool) :=
  let p := (bghsv2DecodeUnary w).getD (0, [])
  (dyadicScale p.2.length, p)

abbrev eccTailFieldsEncoding := encPair encUnary (encPair encUnary encBits)

theorem computableInO_eccTailFields :
    ComputableInO eccTailFields encBits eccTailFieldsEncoding List.length List.length := by
  have hp := computableInO_bghsv2DecodeUnary.optionGetD (0, [])
  have hscale := computableInO_eccDyadicScale_length.comp_linear hp.snd'
  exact ((hscale.prod hp).of_enc_eq fun _ => rfl).mono 2 (fun _ => by omega) (fun _ => by omega)

/-- Emit the terminator and the padded, self-delimiting message when it fits. -/
def eccTailEmit (c : ℕ) (p : ℕ × (ℕ × List Bool)) : List Bool :=
  let (n, t, u) := p
  if c * n ≤ t then
    progTerm ++ bghsv2Frame u ++ List.replicate (n - (u.length + 1 + u.length)) false
  else progTerm

theorem computableInO_eccTailEmit (c : ℕ) :
    ComputableInO (eccTailEmit c) eccTailFieldsEncoding encBits
      (fun p => (eccTailFieldsEncoding p).length) (fun p => (eccTailFieldsEncoding p).length) := by
  have hn := ComputableInO.fst encUnary (encPair encUnary encBits)
  have hp := ComputableInO.snd encUnary (encPair encUnary encBits)
  have ht := hp.fst'
  have hu := hp.snd'
  have hscale := (computableInO_eccUnaryMul c).comp_linear hn
  have hfit := computableInO_eccUnaryLe.comp_linear (hscale.prod ht)
  have hlen := ComputableInO.lengthUnary.comp_linear hu
  have hsucc := ComputableInO.unarySucc'.comp_linear hlen
  have hused := hsucc.append hlen (encOut := encUnary)
    (g := fun p => p.2.2.length + 1 + p.2.2.length)
    (fun p => by simp [Function.comp_apply, encUnary_apply, List.replicate_add])
  have hpad := computableInO_eccUnarySub.comp_linear (hn.prod hused)
  have hzeros := computableInO_eccUnaryZeros.comp_linear hpad
  have hframe := computableInO_bghsv2Frame.comp_linear hu
  have hterm := ComputableInO.const (encIn := eccTailFieldsEncoding) (encMid := encBits) progTerm
  have hout := hfit.ite ((hterm.bitsAppend' hframe).bitsAppend' hzeros) hterm
  refine (hout.of_enc_eq fun ⟨n, t, u⟩ => ?_).mono 7 (fun p => ?_) (fun p => ?_)
  · by_cases h : c * n ≤ t <;> simp [eccTailEmit, h, Function.comp_apply]
  all_goals unfold eccTailFieldsEncoding; split <;> omega

/-- The ECC generator's entire tail is linear in the encoded request length. -/
theorem computableInO_eccStarTailSegment (D : StrongRecursiveData) :
    ComputableInO (eccStarTailSegment D) encBits encBits List.length List.length := by
  let c := 2 * (8 * D.n₀ + 1)
  have hc : 0 < c := by dsimp [c]; omega
  refine ((computableInO_eccTailEmit c).comp_linear computableInO_eccTailFields).of_enc_eq fun w =>
    congrArg encBits ?_
  cases hdec : bghsv2DecodeUnary w with
  | none =>
    have hn : ¬ c * dyadicScale 0 ≤ 0 := by rw [dyadicScale_zero, Nat.mul_one]; omega
    simp [eccStarTailSegment, eccTailFields, eccTailEmit, Function.comp_apply, hdec, hn]
  | some p =>
    obtain ⟨t, u⟩ := p
    have hlen : eccStarLength D u.length = c * dyadicScale u.length :=
      eccStarLength_dyadic_eq D u.length
    by_cases hfit : c * dyadicScale u.length ≤ t
    · rw [eccStarTailSegment_eq D hdec (hlen ▸ hfit)]
      simp [eccTailFields, eccTailEmit, Function.comp_apply, hdec, hfit, bghsv2Frame,
        bghsv2UnaryNat, List.append_assoc]
    · simp [eccStarTailSegment, eccTailFields, eccTailEmit, Function.comp_apply, hdec, hfit, hlen]

end PCP.BGHSV05
