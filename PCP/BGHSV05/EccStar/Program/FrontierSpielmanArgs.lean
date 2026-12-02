import PCP.BGHSV05.EccStar.Program.FrontierAddress
import PCP.BGHSV05.EccStar.Program.FrontierSweep
import PCP.BGHSV05.EccStar.FrontierTail

/-! Reduce the systematic encoder's address queries to its recursive core. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman Codes.Spielman.VariableLength
  Codes.Spielman.SharedBinaryEncoderCircuit EccStarProgramMachine

/-- The recursive core descriptor distinguishes input variables from terminal constants
and internal argument lists. An out-of-range address has no arguments. -/
noncomputable def eccRecursiveNodeArgs (D : StrongRecursiveData) (p : ℕ × ℕ) :
    EccNodeArguments :=
  let C := recursiveCircuit D.encoderData p.1
  if h : p.2 < C.nNodes then
    let var := match C.node ⟨p.2, h⟩ with
      | .var i => some i.val
      | _ => none
    (var, natNodeArgs C p.2)
  else (none, [])

def eccCoreAddressPowerT : Transducer Bool Unit where
  q₀ := ()
  step _ _ := ((), [false])
  final _ := [true]
  length_step_le _ _ := by simp
  length_final_le _ := by simp

theorem eccCoreAddressPowerT_run (w : List Bool) :
    eccCoreAddressPowerT.run () w = List.replicate w.length false ++ [true] := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [Transducer.run_cons]
    change false :: eccCoreAddressPowerT.run () w = _
    rw [ih, List.length_cons, List.replicate_succ]
    rfl

theorem computableInPolyTime_eccCoreAddressPower :
    ComputableInPolyTime (fun n : ℕ => 2 ^ n.size) encNat encNat := by
  have h : ComputableInDegree (fun n : ℕ => 2 ^ n.size) encNat encNat 1 1 :=
    .of_transducer eccCoreAddressPowerT fun n => by
      change (2 ^ n.size : ℕ).bits = eccCoreAddressPowerT.run () n.bits
      rw [eccCoreAddressPowerT_run, eccBits_two_pow, Nat.size_eq_bits_len]
  exact h.computableInPolyTime

theorem computableInPolyTime_eccCoreAddressSize :
    ComputableInPolyTime Nat.size encNat encNat := by
  have hbits : ComputableInDegree (fun n : ℕ => encNat n) encNat encBits 1 1 :=
    (ComputableInDegree.id' (enc := encNat)).of_enc_eq fun _ => rfl
  have hn : ComputableInO (fun n : ℕ => n) encUnary encNat
      (fun n => (encUnary n).length) (fun n => (encUnary n).length) := by
    simpa only [encUnary_apply, List.length_replicate] using ComputableInO.unaryToNat
  have h := (hn.comp_linear hbits.inO_one.bitsLengthUnary').computableInPolyTime .self .self
  exact h.of_enc_eq (g := Nat.size) fun n => by rw [← length_encNat_eq_size]; rfl

def eccPaddedMessageWidth (n₀ a : ℕ) : ℕ := n₀ * 2 ^ a.size

theorem computableInPolyTime_eccPaddedMessageWidth (n₀ : ℕ) :
    ComputableInPolyTime (eccPaddedMessageWidth n₀) encNat encNat := by
  exact ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const n₀).prod
    computableInPolyTime_eccCoreAddressPower)

def eccCoreArgsLookup (lookup : ℕ × ℕ → EccNodeArguments)
    (p : (ℕ × ℕ) × ℕ) : EccNodeArguments :=
  lookup (p.1.1.size, p.2)

theorem computableInPolyTime_eccCoreArgsLookup {lookup : ℕ × ℕ → EccNodeArguments}
    (hlookup : ComputableInPolyTime lookup (encPair encNat encNat) eccNodeArgumentsEncoding) :
    ComputableInPolyTime (eccCoreArgsLookup lookup) eccZeroComposeInputEncoding
      eccNodeArgumentsEncoding := by
  let H := encPair encNat encNat
  exact hlookup.comp ((computableInPolyTime_eccCoreAddressSize.comp
    (ComputableInPolyTime.fst H encNat).fst').prod (ComputableInPolyTime.snd H encNat))

def eccPaddedArgsQuery (n₀ : ℕ) (p : ℕ × ℕ) : (ℕ × ℕ) × ℕ :=
  ((p.1, eccPaddedMessageWidth n₀ p.1), p.2 - p.1)

theorem computableInPolyTime_eccPaddedArgsQuery (n₀ : ℕ) :
    ComputableInPolyTime (eccPaddedArgsQuery n₀) (encPair encNat encNat)
      eccZeroComposeInputEncoding := by
  have ha := ComputableInPolyTime.fst encNat encNat
  have hv := ComputableInPolyTime.snd encNat encNat
  exact (ha.prod ((computableInPolyTime_eccPaddedMessageWidth n₀).comp ha)).prod
    (ComputableInPolyTime.binary_sub' hv ha)

def eccSystematicArgs (n₀ : ℕ) (lookup : ℕ × ℕ → EccNodeArguments) (p : ℕ × ℕ) :
    List ℕ :=
  if p.1 = 0 ∨ p.2 < p.1 then []
  else (eccZeroComposeArgs (eccCoreArgsLookup lookup) (eccPaddedArgsQuery n₀ p)).map (p.1 + ·)

theorem computableInPolyTime_eccSystematicArgs {n₀ : ℕ} {lookup : ℕ × ℕ → EccNodeArguments}
    (hlookup : ComputableInPolyTime lookup (encPair encNat encNat) eccNodeArgumentsEncoding) :
    ComputableInPolyTime (eccSystematicArgs n₀ lookup) (encPair encNat encNat) (encList encNat) := by
  let E := encPair encNat encNat
  have ha := ComputableInPolyTime.fst encNat encNat
  have hv := ComputableInPolyTime.snd encNat encNat
  have hargs := (computableInPolyTime_eccZeroComposeArgs
    (computableInPolyTime_eccCoreArgsLookup hlookup)).comp
    (computableInPolyTime_eccPaddedArgsQuery n₀)
  have hoff := ComputableInPolyTime.mapWith ComputableInPolyTime.binary_add ha hargs
  have he := ComputableInPolyTime.binary_lt' ha (ComputableInPolyTime.const 1)
  have hb := ComputableInPolyTime.binary_lt' hv ha
  have hn : ComputableInPolyTime (fun _ : ℕ × ℕ => ([] : List ℕ)) E (encList encNat) :=
    ComputableInPolyTime.const []
  have h := he.ite hn (hb.ite hn hoff)
  exact h.of_enc_eq (g := eccSystematicArgs n₀ lookup) fun p => by
    simp only [eccSystematicArgs, decide_eq_true_eq, Nat.lt_one_iff]
    by_cases hp : p.1 = 0 <;> simp [hp, Function.comp_apply]

theorem natNodeArgs_castOutputs {a b c : ℕ} (h : b = c)
    (C : SharedBinaryEncoderCircuit a b) (v : ℕ) :
    natNodeArgs (castOutputs h C) v = natNodeArgs C v := by
  cases h
  rfl

theorem eccZeroComposeArgs_eq_all {a b c : ℕ} (h : a ≤ b)
    (C : SharedBinaryEncoderCircuit b c) (lookup : (ℕ × ℕ) × ℕ → EccNodeArguments)
    (hl : ∀ j : Fin C.nNodes, lookup ((a, b), j.val) =
      ((match C.node j with | .var k => some k.val | _ => none), natNodeArgs C j.val))
    (hbad : ∀ j, C.nNodes ≤ j → lookup ((a, b), j) = (none, [])) (v : ℕ) :
    eccZeroComposeArgs lookup ((a, b), v) = natNodeArgs ((zeroExtendCircuit h).compose C) v := by
  by_cases hv : v < ((zeroExtendCircuit h).compose C).nNodes
  · exact eccZeroComposeArgs_eq h C lookup hl hv
  · have hsize := compose_nNodes (zeroExtendCircuit h) C
    rw [zeroExtendCircuit_nNodes_exact h] at hsize
    have h₀ : ¬ v < eccZeroNodeCount (a, b) := by omega
    have h₁ : C.nNodes ≤ v - eccZeroNodeCount (a, b) := by omega
    have hv' : ¬ v < (zeroExtendCircuit h).nNodes + C.nNodes := by simpa using hv
    simp [eccZeroComposeArgs, h₀, hbad _ h₁, eccZeroRightArgs, natNodeArgs, hv']

theorem eccPaddedArgsQuery_eq (D : StrongRecursiveData) {a : ℕ} (ha : 0 < a) :
    eccPaddedMessageWidth D.n₀ a = messageLength D.n₀ (Nat.log2 a + 1) := by
  rw [eccPaddedMessageWidth, messageLength, eccSize_eq_succ_log2 ha.ne']

theorem eccZeroComposeArgs_core_eq (D : StrongRecursiveData) {a : ℕ} (ha : 0 < a) (v : ℕ) :
    eccZeroComposeArgs (eccCoreArgsLookup (eccRecursiveNodeArgs D))
      ((a, eccPaddedMessageWidth D.n₀ a), v) = natNodeArgs (spielmanCircuit D a) v := by
  let b := messageLength D.n₀ (Nat.log2 a + 1)
  let C := recursiveCircuit D.encoderData (Nat.log2 a + 1)
  let hp : a ≤ b := (spielman_message_bounds D ha).1
  have hpa : eccPaddedMessageWidth D.n₀ a = b := eccPaddedArgsQuery_eq D ha
  rw [hpa]
  unfold spielmanCircuit
  rw [dite_eq_right ha.ne', natNodeArgs_castOutputs]
  change _ = natNodeArgs ((zeroExtendCircuit hp).compose C) v
  refine eccZeroComposeArgs_eq_all hp C _ ?_ ?_ v
  · intro j
    change eccRecursiveNodeArgs D (a.size, j.val) = _
    rw [eccSize_eq_succ_log2 ha.ne', eccRecursiveNodeArgs]
    rw [dite_eq_left j.isLt]
    simp only [C]
    cases (recursiveCircuit D.encoderData (a.log2 + 1)).node j <;> rfl
  · intro j hj
    have hbad : ¬ j < C.nNodes := by omega
    change eccRecursiveNodeArgs D (a.size, j) = _
    rw [eccSize_eq_succ_log2 ha.ne', eccRecursiveNodeArgs]
    rw [dite_eq_right hbad]

theorem natNodeArgs_wire {a b : ℕ} (f : Fin b → Fin a) (v : ℕ) :
    natNodeArgs (wireCircuit f) v = [] := by
  unfold natNodeArgs
  split <;> rfl

theorem eccSystematicArgs_eq (D : StrongRecursiveData) (p : ℕ × ℕ) :
    eccSystematicArgs D.n₀ (eccRecursiveNodeArgs D) p = eccSparseNodeArgs D p := by
  rcases p with ⟨a, v⟩
  unfold eccSparseNodeArgs spielmanSystematicCircuit
  let L : SharedBinaryEncoderCircuit a a := wireCircuit id
  let R := spielmanCircuit D a
  change _ = natNodeArgs (L.parallel R) v
  by_cases ha : a = 0
  · subst a
    simp [eccSystematicArgs, natNodeArgs, L, R, spielmanCircuit, castOutputs, spielmanBlockLength]
  · by_cases hl : v < a
    · have hL : v < L.nNodes := hl
      have h := natNodeArgs_parallel_left L R ⟨v, hL⟩
      change natNodeArgs (L.parallel R) v = natNodeArgs L v at h
      rw [h]
      simp [eccSystematicArgs, hl, L, natNodeArgs_wire]
    · have hsum : a + (v - a) = v := Nat.add_sub_of_le (by omega)
      have hp : eccSystematicArgs D.n₀ (eccRecursiveNodeArgs D) (a, v) =
          (natNodeArgs R (v - a)).map (a + ·) := by
        simp only [eccSystematicArgs, ha, hl, or_self, ↓reduceIte,
          eccPaddedArgsQuery]
        rw [eccZeroComposeArgs_core_eq D (Nat.pos_of_ne_zero ha)]
      rw [hp]
      by_cases hr : v - a < R.nNodes
      · let j : Fin R.nNodes := ⟨v - a, hr⟩
        have he := natNodeArgs_parallel_right L R j
        change natNodeArgs (L.parallel R) (a + (v - a)) =
          (natNodeArgs R (v - a)).map (a + ·) at he
        rw [hsum] at he
        exact he.symm
      · have hR : ¬ v - a < R.nNodes := hr
        have hLR : ¬ v < L.nNodes + R.nNodes := by
          change ¬ v < a + R.nNodes
          omega
        simp [natNodeArgs, hR, hLR]

theorem computableInPolyTime_eccSparseNodeArgs_of_recursive (D : StrongRecursiveData)
    (hlookup : ComputableInPolyTime (eccRecursiveNodeArgs D) (encPair encNat encNat)
      eccNodeArgumentsEncoding) :
    ComputableInPolyTime (eccSparseNodeArgs D) (encPair encNat encNat) (encList encNat) := by
  exact (computableInPolyTime_eccSystematicArgs hlookup).of_enc_eq
    (g := eccSparseNodeArgs D) fun p => congrArg (encList encNat) (eccSystematicArgs_eq D p).symm

end PCP.BGHSV05
