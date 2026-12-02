import PCP.BGHSV05.EccStar.Program.LiveSweep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-! Binary random access to the regular zero-extension layout. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman Codes.Spielman.SharedBinaryEncoderCircuit

abbrev EccZeroAddress := ℕ × (ℕ × ℕ)
abbrev eccZeroAddressEncoding := encPair encNat (encPair encNat encNat)

/-- The output address for zero extension from width a to width b.
The initial wire block is followed by one wire-and-constant block for each padding bit. -/
def eccZeroOutputAddress (p : EccZeroAddress) : ℕ :=
  if p.2.2 < p.1 then p.2.2
  else if p.2.2 < p.2.1 then 3 * p.1 + (p.2.2 - p.1) * (p.1 + 1)
  else 0

theorem computableInPolyTime_eccZeroOutputAddress :
    ComputableInPolyTime eccZeroOutputAddress eccZeroAddressEncoding encNat := by
  open ComputableInPolyTime in
  have ha := fst encNat (encPair encNat encNat)
  have hb := (snd encNat (encPair encNat encNat)).fst'
  have hi := (snd encNat (encPair encNat encNat)).snd'
  open ComputableInPolyTime in
  have hconst := binary_add' (binary_mul.comp ((const 3).prod ha))
    (binary_mul.comp ((binary_sub' hi ha).prod (binary_add' ha (const 1))))
  have h := (binary_lt' hi ha).ite hi ((binary_lt' hi hb).ite hconst (const 0))
  exact h.of_enc_eq fun p => by simp [eccZeroOutputAddress, Function.comp_apply]

theorem constFalseVector_nNodes_exact (a padding : ℕ) :
    (constFalseVector a padding).nNodes = a + padding * (a + 1) := by
  induction padding with
  | zero => simp [constFalseVector]
  | succ n ih =>
    simp [constFalseVector, ih, constFalseSharedCircuit, Nat.add_mul, Nat.add_assoc]

theorem constFalseVector_outputAddress (a padding : ℕ) (i : Fin padding) :
    ((constFalseVector a padding).outputs i).val = 2 * a + i.val * (a + 1) := by
  induction padding with
  | zero => exact i.elim0
  | succ padding ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (Fin.append
        (fun j : Fin padding => leftNode (right := a + 1) ((constFalseVector a padding).outputs j))
        (fun _ : Fin 1 => rightNode (left := (constFalseVector a padding).nNodes) (Fin.last a))
        (Fin.natAdd padding (0 : Fin 1))).val = _
      rw [Fin.append_right, rightNode_val, constFalseVector_nNodes_exact]
      change a + padding * (a + 1) + a = 2 * a + padding * (a + 1)
      omega
    · change (Fin.append
        (fun j : Fin padding => leftNode (right := a + 1) ((constFalseVector a padding).outputs j))
        (fun _ : Fin 1 => rightNode (left := (constFalseVector a padding).nNodes) (Fin.last a))
        (Fin.castAdd 1 j)).val = _
      rw [Fin.append_left]
      exact ih j

theorem castOutputs_outputAddress {a b c : ℕ} (h : b = c)
    (C : SharedBinaryEncoderCircuit a b) (i : Fin c) :
    ((castOutputs h C).outputs i).val = (C.outputs (Fin.cast h.symm i)).val := by
  cases h
  rfl

theorem eccZeroOutputAddress_eq {a b : ℕ} (h : a ≤ b) (i : Fin b) :
    eccZeroOutputAddress (a, b, i.val) = ((zeroExtendCircuit h).outputs i).val := by
  unfold zeroExtendCircuit
  rw [castOutputs_outputAddress]
  generalize h' : Fin.cast (Nat.add_sub_of_le h).symm i = j
  have hval : j.val = i.val := by rw [← h']; rfl
  rw [← hval]
  clear hval h'
  change eccZeroOutputAddress (a, b, j.val) = (Fin.append
    (fun k : Fin a => leftNode (right := (constFalseVector a (b - a)).nNodes) k)
    (fun k : Fin (b - a) => rightNode (left := a) ((constFalseVector a (b - a)).outputs k)) j).val
  induction j using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    simp [eccZeroOutputAddress, j.isLt]
  | right j =>
    rw [Fin.append_right, rightNode_val, constFalseVector_outputAddress]
    have hj : a + j.val < b := by have := j.isLt; omega
    simp only [eccZeroOutputAddress, Fin.val_natAdd, show ¬ a + j.val < a by omega,
      ite_false, ite_eq_left hj, Nat.add_sub_cancel_left]
    omega

def eccZeroNodeCount (p : ℕ × ℕ) : ℕ :=
  2 * p.1 + (p.2 - p.1) * (p.1 + 1)

theorem zeroExtendCircuit_nNodes_exact {a b : ℕ} (h : a ≤ b) :
    (zeroExtendCircuit h).nNodes = eccZeroNodeCount (a, b) := by
  have hcast {a b c : ℕ} (he : b = c) (C : SharedBinaryEncoderCircuit a b) :
      (castOutputs he C).nNodes = C.nNodes := by cases he; rfl
  rw [zeroExtendCircuit, hcast, parallel_nNodes, wireCircuit_nNodes, constFalseVector_nNodes_exact]
  simp only [eccZeroNodeCount]
  omega

theorem computableInPolyTime_eccZeroNodeCount :
    ComputableInPolyTime eccZeroNodeCount (encPair encNat encNat) encNat := by
  open ComputableInPolyTime in
  have ha := fst encNat encNat
  have hb := snd encNat encNat
  open ComputableInPolyTime in
  have h := binary_add' (binary_mul.comp ((const 2).prod ha))
    (binary_mul.comp ((binary_sub' hb ha).prod (binary_add' ha (const 1))))
  exact h.of_enc_eq fun _ => rfl

abbrev EccZeroRightInput := (ℕ × ℕ) × (Option ℕ × List ℕ)
abbrev eccZeroRightInputEncoding :=
  encPair (encPair encNat encNat) (encPair (encOption encNat) (encList encNat))

/-- Redirect a right-hand variable through the zero extension. Internal arguments keep
their numerical order and move by the extension's node count. -/
def eccZeroRightArgs (p : EccZeroRightInput) : List ℕ :=
  match p.2.1 with
  | some i => [eccZeroOutputAddress (p.1.1, p.1.2, i)]
  | none => p.2.2.map fun i => eccZeroNodeCount p.1 + i

theorem computableInPolyTime_eccZeroRightVariable :
    ComputableInPolyTime
      (fun p : EccZeroRightInput => [eccZeroOutputAddress (p.1.1, p.1.2, p.2.1.getD 0)])
      eccZeroRightInputEncoding (encList encNat) := by
  let H := encPair encNat encNat
  let R := encPair (encOption encNat) (encList encNat)
  have hh := ComputableInO.fst H R
  have hr := ComputableInO.snd H R
  have ha := hh.fst'
  have hb := hh.snd'
  have hop := hr.fst'
  have hidx := hop.optionGetD 0
  have hproj := ha.prod (hb.prod hidx)
  have hproj' : ComputableInO
      (fun p : EccZeroRightInput => (p.1.1, p.1.2, p.2.1.getD 0))
      eccZeroRightInputEncoding eccZeroAddressEncoding
      (fun p => (eccZeroRightInputEncoding p).length)
      (fun p => (eccZeroRightInputEncoding p).length) := by
    refine hproj.mono 3 (fun p => ?_) (fun p => ?_)
    all_goals simp only [H, R, eccZeroRightInputEncoding]; omega
  have hout : ComputableInPolyTime
      (fun p : EccZeroRightInput => eccZeroOutputAddress (p.1.1, p.1.2, p.2.1.getD 0))
      eccZeroRightInputEncoding encNat :=
    computableInPolyTime_eccZeroOutputAddress.comp
      (hproj'.computableInPolyTime .self .self)
  have hone : ComputableInDegree (fun n : ℕ => [n]) encNat (encList encNat) 1 1 :=
    .of_frame fun _ => by simp [encList_cons, encList_nil]
  exact hone.computableInPolyTime.comp hout

theorem computableInPolyTime_eccZeroRightInternal :
    ComputableInPolyTime
      (fun p : EccZeroRightInput => p.2.2.map (fun i => eccZeroNodeCount p.1 + i))
      eccZeroRightInputEncoding (encList encNat) := by
  let H := encPair encNat encNat
  let R := encPair (encOption encNat) (encList encNat)
  have hh := ComputableInPolyTime.fst H R
  have hl := (ComputableInPolyTime.snd H R).snd'
  exact ComputableInPolyTime.mapWith ComputableInPolyTime.binary_add
    (computableInPolyTime_eccZeroNodeCount.comp hh) hl

theorem computableInPolyTime_eccZeroRightArgs :
    ComputableInPolyTime eccZeroRightArgs eccZeroRightInputEncoding (encList encNat) := by
  let H := encPair encNat encNat
  let R := encPair (encOption encNat) (encList encNat)
  have hop := (ComputableInPolyTime.snd H R).fst'
  have h := hop.optionIsSome.ite computableInPolyTime_eccZeroRightVariable
    computableInPolyTime_eccZeroRightInternal
  refine h.of_enc_eq (g := eccZeroRightArgs) (encD := encList encNat) fun p => ?_
  rcases p with ⟨ab, tag, args⟩
  cases tag <;> rfl

open EccStarProgramMachine in
theorem natNodeArgs_composeZero_right {a b c : ℕ} (h : a ≤ b)
    (C : SharedBinaryEncoderCircuit b c) (j : Fin C.nNodes) :
    let zero := zeroExtendCircuit h
    let i := zero.nNodes + j.val
    let v := match C.node j with
      | .var k => some k.val
      | _ => none
    natNodeArgs (zero.compose C) i = eccZeroRightArgs ((a, b), v, natNodeArgs C j.val) := by
  intro zero i v
  let w : Fin (zero.compose C).nNodes :=
    Fin.cast (compose_nNodes zero C).symm (rightNode (left := zero.nNodes) j)
  change natNodeArgs (zero.compose C) w.val = _
  rw [natNodeArgs_val, natNodeArgs_val]
  have hw : (zero.compose C).node w = composeRightNode zero C j := by
    change composeNode zero C (rightNode j) = _
    exact composeNode_right zero C j
  unfold nodeArgList
  rw [hw]
  have hcount : zero.nNodes = eccZeroNodeCount (a, b) := zeroExtendCircuit_nNodes_exact h
  cases hn : C.node j <;> simp [composeRightNode, hn, v, eccZeroRightArgs, hcount]
  exact (eccZeroOutputAddress_eq h _).symm

open EccStarProgramMachine in
theorem natNodeArgs_parallel_left {a b c : ℕ} (C : SharedBinaryEncoderCircuit a b)
    (D : SharedBinaryEncoderCircuit a c) (j : Fin C.nNodes) :
    natNodeArgs (C.parallel D) j.val = natNodeArgs C j.val := by
  let w : Fin (C.parallel D).nNodes := leftNode (right := D.nNodes) j
  change natNodeArgs (C.parallel D) w.val = _
  rw [natNodeArgs_val (C.parallel D) w, natNodeArgs_val C j]
  have hn₀ : (C.parallel D).node w = parallelLeftNode C D j := parallelNode_left C D j
  simp only [nodeArgList, hn₀]
  cases hn : C.node j <;> simp [parallelLeftNode, hn]

open EccStarProgramMachine in
theorem natNodeArgs_parallel_right {a b c : ℕ} (C : SharedBinaryEncoderCircuit a b)
    (D : SharedBinaryEncoderCircuit a c) (j : Fin D.nNodes) :
    natNodeArgs (C.parallel D) (C.nNodes + j.val) =
      (natNodeArgs D j.val).map (C.nNodes + ·) := by
  let w : Fin (C.parallel D).nNodes := rightNode (left := C.nNodes) j
  change natNodeArgs (C.parallel D) w.val = _
  rw [natNodeArgs_val (C.parallel D) w, natNodeArgs_val D j]
  have hn₀ : (C.parallel D).node w = parallelRightNode C D j := parallelNode_right C D j
  simp only [nodeArgList, hn₀]
  cases hn : D.node j <;> simp [parallelRightNode, hn]

open EccStarProgramMachine in
theorem natNodeArgs_constFalseVector (a padding : ℕ) (v : ℕ) :
    natNodeArgs (constFalseVector a padding) v = [] := by
  induction padding generalizing v with
  | zero =>
    unfold natNodeArgs
    split
    · rfl
    · rfl
  | succ n ih =>
    by_cases hv : v < (constFalseVector a (n + 1)).nNodes
    · let j : Fin (constFalseVector a n).nNodes ⊕ Fin (constFalseSharedCircuit a).nNodes :=
        (finSumFinEquiv.symm) ⟨v, hv⟩
      have hj : finSumFinEquiv j = (⟨v, hv⟩ : Fin (constFalseVector a (n + 1)).nNodes) :=
        finSumFinEquiv.apply_symm_apply _
      cases hj' : j with
      | inl i =>
        rw [hj'] at hj
        have he : i.val = v := congrArg Fin.val hj
        rw [← he, constFalseVector, natNodeArgs_parallel_left]
        exact ih _
      | inr i =>
        rw [hj'] at hj
        have he : (constFalseVector a n).nNodes + i.val = v := congrArg Fin.val hj
        rw [← he, constFalseVector, natNodeArgs_parallel_right, natNodeArgs_val]
        refine Fin.lastCases ?_ (fun k => ?_) i
        · simp [nodeArgList, constFalseSharedCircuit]
        · simp [nodeArgList, constFalseSharedCircuit]
    · simp [natNodeArgs, hv]

open EccStarProgramMachine in
theorem natNodeArgs_zeroExtendCircuit {a b : ℕ} (h : a ≤ b) (v : ℕ) :
    natNodeArgs (zeroExtendCircuit h) v = [] := by
  have hcast {a b c : ℕ} (he : b = c) (C : SharedBinaryEncoderCircuit a b) :
      natNodeArgs (castOutputs he C) v = natNodeArgs C v := by cases he; rfl
  rw [zeroExtendCircuit, hcast]
  let C : SharedBinaryEncoderCircuit a a := wireCircuit id
  let D := constFalseVector a (b - a)
  change natNodeArgs (C.parallel D) v = []
  by_cases hv : v < C.nNodes
  · rw [show v = (⟨v, hv⟩ : Fin C.nNodes).val from rfl, natNodeArgs_parallel_left, natNodeArgs_val]
    rfl
  · by_cases hj : v - C.nNodes < D.nNodes
    · let j : Fin D.nNodes := ⟨v - C.nNodes, hj⟩
      have he : v = C.nNodes + j.val := by dsimp [j]; omega
      rw [he, natNodeArgs_parallel_right, natNodeArgs_constFalseVector]
      rfl
    · have hbad : ¬ v < C.nNodes + D.nNodes := by omega
      simp [natNodeArgs, hbad]

open EccStarProgramMachine in
theorem natNodeArgs_composeZero_left {a b c : ℕ} (h : a ≤ b)
    (C : SharedBinaryEncoderCircuit b c) (j : Fin (zeroExtendCircuit h).nNodes) :
    natNodeArgs ((zeroExtendCircuit h).compose C) j.val = [] := by
  let zero := zeroExtendCircuit h
  let w : Fin (zero.compose C).nNodes :=
    Fin.cast (compose_nNodes zero C).symm (leftNode (right := C.nNodes) j)
  change natNodeArgs (zero.compose C) w.val = []
  rw [natNodeArgs_val]
  have hw : (zero.compose C).node w = composeLeftNode zero C j := by
    change composeNode zero C (leftNode j) = _
    exact composeNode_left zero C j
  have hzero := natNodeArgs_zeroExtendCircuit h j.val
  rw [natNodeArgs_val] at hzero
  change (nodeArgList zero j).map Fin.val = [] at hzero
  unfold nodeArgList at hzero ⊢
  rw [hw]
  cases hn : zero.node j <;> simp_all [composeLeftNode]

abbrev EccNodeArguments := Option ℕ × List ℕ
abbrev eccNodeArgumentsEncoding := encPair (encOption encNat) (encList encNat)
abbrev eccZeroComposeInputEncoding := encPair (encPair encNat encNat) encNat

/-- Query the right block only after bypassing the terminal nodes of the input extension. -/
def eccZeroComposeArgs (lookup : (ℕ × ℕ) × ℕ → EccNodeArguments)
    (p : (ℕ × ℕ) × ℕ) : List ℕ :=
  let offset := eccZeroNodeCount p.1
  if p.2 < offset then []
  else eccZeroRightArgs (p.1, lookup (p.1, p.2 - offset))

theorem computableInPolyTime_eccZeroComposeArgs
    {lookup : (ℕ × ℕ) × ℕ → EccNodeArguments}
    (hlookup : ComputableInPolyTime lookup eccZeroComposeInputEncoding eccNodeArgumentsEncoding) :
    ComputableInPolyTime (eccZeroComposeArgs lookup) eccZeroComposeInputEncoding (encList encNat) := by
  let H := encPair encNat encNat
  have hh := ComputableInPolyTime.fst H encNat
  have hv := ComputableInPolyTime.snd H encNat
  have hcount := computableInPolyTime_eccZeroNodeCount.comp hh
  have hin := hh.prod (ComputableInPolyTime.binary_sub' hv hcount)
  have hright := computableInPolyTime_eccZeroRightArgs.comp (hh.prod (hlookup.comp hin))
  have h := (ComputableInPolyTime.binary_lt' hv hcount).ite (ComputableInPolyTime.const []) hright
  exact h.of_enc_eq (g := eccZeroComposeArgs lookup) fun p => by
    simp [eccZeroComposeArgs, Function.comp_apply]

open EccStarProgramMachine in
theorem eccZeroComposeArgs_eq {a b c : ℕ} (h : a ≤ b) (C : SharedBinaryEncoderCircuit b c)
    (lookup : (ℕ × ℕ) × ℕ → EccNodeArguments)
    (hl : ∀ j : Fin C.nNodes, lookup ((a, b), j.val) =
      ((match C.node j with | .var k => some k.val | _ => none), natNodeArgs C j.val))
    {v : ℕ} (hv : v < ((zeroExtendCircuit h).compose C).nNodes) :
    eccZeroComposeArgs lookup ((a, b), v) = natNodeArgs ((zeroExtendCircuit h).compose C) v := by
  let Z := zeroExtendCircuit h
  have hz : Z.nNodes = eccZeroNodeCount (a, b) := zeroExtendCircuit_nNodes_exact h
  by_cases hlt : v < Z.nNodes
  · have h₀ := natNodeArgs_composeZero_left h C ⟨v, hlt⟩
    have hlt' : v < eccZeroNodeCount (a, b) := hz ▸ hlt
    change natNodeArgs (Z.compose C) v = [] at h₀
    simp only [eccZeroComposeArgs, ite_eq_left hlt']
    exact h₀.symm
  · have ht : v < Z.nNodes + C.nNodes := by simpa using hv
    let j : Fin C.nNodes := ⟨v - Z.nNodes, by omega⟩
    have hj : Z.nNodes + j.val = v := by dsimp [j]; omega
    have hge : ¬ v < eccZeroNodeCount (a, b) := hz ▸ hlt
    have hargs := natNodeArgs_composeZero_right h C j
    dsimp only at hargs
    change natNodeArgs (Z.compose C) (Z.nNodes + j.val) = _ at hargs
    rw [hj] at hargs
    have hv' : v - eccZeroNodeCount (a, b) = j.val := by rw [← hz]
    simpa only [eccZeroComposeArgs, Prod.fst, Prod.snd, ite_eq_right hge, hv', hl] using hargs.symm

end PCP.BGHSV05
