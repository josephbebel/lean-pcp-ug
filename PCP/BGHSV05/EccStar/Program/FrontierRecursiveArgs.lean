import PCP.BGHSV05.EccStar.Program.FrontierSpielmanArgs

/-! Native binary lookup in the fixed base of the recursive encoder. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman EccStarProgramMachine

/-- Keep the opcode alongside the variable and internal references. Tags 0 through 4
match the layer writer, 5 denotes an input, and 6 denotes a true constant. -/
abbrev EccNodeDescriptor := ℕ × EccNodeArguments

abbrev eccNodeDescriptorEncoding := encPair encNat eccNodeArgumentsEncoding

def eccNodeTag : SharedNode a b → ℕ
  | .const b => if b then 6 else 0
  | .wire _ => 1
  | .not _ => 2
  | .and _ _ => 3
  | .xor _ _ => 4
  | .var _ => 5

/-- Compile a fixed table into the machine. Large indices stay binary and return
the fallback after the fixed number of tests. -/
theorem computableInPolyTime_fixedListGetD {α : Type} (enc : α ↪ List Bool)
    (xs : List α) (fallback : α) :
    ComputableInPolyTime (fun i : ℕ => xs.getD i fallback) encNat enc := by
  induction xs with
  | nil => exact (ComputableInPolyTime.const fallback).of_enc_eq fun _ => rfl
  | cons a xs ih =>
    have hidx := (ComputableInDegree.id' (enc := encNat)).computableInPolyTime
    have hsub := ComputableInPolyTime.binary_sub' hidx (ComputableInPolyTime.const 1)
    have hzero := ComputableInPolyTime.binary_lt' hidx (ComputableInPolyTime.const 1)
    have h := hzero.ite (ComputableInPolyTime.const a) (ih.comp hsub)
    refine h.of_enc_eq (g := fun i : ℕ => (a :: xs).getD i fallback) fun i => ?_
    cases i <;> rfl

def eccFixedNodeTable {a b : ℕ} (C : SharedBinaryEncoderCircuit a b) :
    List EccNodeArguments :=
  List.ofFn fun j : Fin C.nNodes =>
    ((match C.node j with | .var k => some k.val | _ => none), natNodeArgs C j.val)

theorem eccRecursiveNodeArgs_zero (D : StrongRecursiveData) (v : ℕ) :
    eccRecursiveNodeArgs D (0, v) = (eccFixedNodeTable D.base).getD v (none, []) := by
  have he : recursiveCircuit D.encoderData 0 = D.base := rfl
  simp only [eccRecursiveNodeArgs, he]
  by_cases hv : v < D.base.nNodes
  · rw [dite_eq_left hv, List.getD_eq_getElem _ _ (by simpa [eccFixedNodeTable] using hv)]
    simp only [eccFixedNodeTable, List.getElem_ofFn]
    have hn : (recursiveCircuit D.encoderData 0).node ⟨v, hv⟩ = D.base.node ⟨v, hv⟩ := rfl
    rw [hn]
    cases D.base.node ⟨v, hv⟩ <;> rfl
  · rw [dite_eq_right hv, List.getD_eq_getElem?_getD, List.getElem?_eq_none]
    · rfl
    · simpa [eccFixedNodeTable] using (Nat.le_of_not_gt hv)

theorem computableInPolyTime_eccRecursiveNodeArgs_zero (D : StrongRecursiveData) :
    ComputableInPolyTime (fun v : ℕ => eccRecursiveNodeArgs D (0, v)) encNat
      eccNodeArgumentsEncoding := by
  exact (computableInPolyTime_fixedListGetD eccNodeArgumentsEncoding
    (eccFixedNodeTable D.base) (none, [])).of_enc_eq fun v =>
      congrArg eccNodeArgumentsEncoding (eccRecursiveNodeArgs_zero D v)

def shiftNodeArguments (p : ℕ × EccNodeArguments) : EccNodeArguments :=
  (p.2.1, p.2.2.map (p.1 + ·))

abbrev shiftedNodeArgumentsEncoding := encPair encNat eccNodeArgumentsEncoding

/-- Parallel composition preserves the variable's input address and offsets only
the internal node addresses. -/
theorem computableInPolyTime_shiftNodeArguments :
    ComputableInPolyTime shiftNodeArguments shiftedNodeArgumentsEncoding eccNodeArgumentsEncoding := by
  have hoff := ComputableInPolyTime.fst encNat eccNodeArgumentsEncoding
  have hr := ComputableInPolyTime.snd encNat eccNodeArgumentsEncoding
  have ha := ComputableInPolyTime.mapWith ComputableInPolyTime.binary_add hoff hr.snd'
  exact hr.fst'.prod ha

abbrev NodeRedirectInput (σ : Type) := (σ × ℕ) × EccNodeArguments
abbrev nodeRedirectInputEncoding {σ : Type} (enc : σ ↪ List Bool) :=
  encPair (encPair enc encNat) eccNodeArgumentsEncoding

def redirectNodeArguments {σ : Type} (output : σ × ℕ → ℕ) (p : NodeRedirectInput σ) :
    EccNodeArguments :=
  (none, match p.2.1 with
    | none => p.2.2.map (p.1.2 + ·)
    | some i => [output (p.1.1, i)])

theorem computableInPolyTime_nodeRedirectVariable {σ : Type} {enc : σ ↪ List Bool}
    {output : σ × ℕ → ℕ}
    (houtput : ComputableInPolyTime output (encPair enc encNat) encNat) :
    ComputableInPolyTime (fun p : NodeRedirectInput σ => [output (p.1.1, p.2.1.getD 0)])
      (nodeRedirectInputEncoding enc) (encList encNat) := by
  let H := encPair enc encNat
  have hctx := (ComputableInO.fst H eccNodeArgumentsEncoding).fst'
  have hopt := (ComputableInO.snd H eccNodeArgumentsEncoding).fst'
  have h := hctx.prod (hopt.optionGetD 0)
  have h' : ComputableInO (fun p : NodeRedirectInput σ => (p.1.1, p.2.1.getD 0))
      (nodeRedirectInputEncoding enc) H
      (fun p => (nodeRedirectInputEncoding enc p).length)
      (fun p => (nodeRedirectInputEncoding enc p).length) := by
    refine h.mono 2 (fun p => ?_) (fun p => ?_)
    all_goals simp only [nodeRedirectInputEncoding, H]; omega
  have hf : ComputableInDegree (fun n : ℕ => [n]) encNat (encList encNat) 1 1 :=
    .of_frame fun _ => by simp [encList_cons, encList_nil]
  exact hf.computableInPolyTime.comp (houtput.comp (h'.computableInPolyTime .self .self))

/-- Serial composition turns a right-block variable into a wire to a left-block output.
All other references are shifted by the left node count. -/
theorem computableInPolyTime_redirectNodeArguments {σ : Type} {enc : σ ↪ List Bool}
    {output : σ × ℕ → ℕ}
    (houtput : ComputableInPolyTime output (encPair enc encNat) encNat) :
    ComputableInPolyTime (redirectNodeArguments output) (nodeRedirectInputEncoding enc)
      eccNodeArgumentsEncoding := by
  let H := encPair enc encNat
  let E := nodeRedirectInputEncoding enc
  have hoff := (ComputableInPolyTime.fst H eccNodeArgumentsEncoding).snd'
  have hr := ComputableInPolyTime.snd H eccNodeArgumentsEncoding
  have ha := ComputableInPolyTime.mapWith ComputableInPolyTime.binary_add hoff hr.snd'
  have hv := computableInPolyTime_nodeRedirectVariable houtput
  have hs := hr.fst'.optionIsSome.ite hv ha
  have hn : ComputableInPolyTime (fun _ : NodeRedirectInput σ => (none : Option ℕ))
      E (encOption encNat) := ComputableInPolyTime.const none
  refine (hn.prod hs).of_enc_eq (g := redirectNodeArguments output)
    (encD := eccNodeArgumentsEncoding) fun p => ?_
  rcases p with ⟨s, var, args⟩
  cases var <;> rfl

def circuitNodeArgumentsAt {a b : ℕ} (C : SharedBinaryEncoderCircuit a b) (i : Fin C.nNodes) :
    EccNodeArguments :=
  ((match C.node i with | .var k => some k.val | _ => none), natNodeArgs C i.val)

def circuitNodeDescriptorAt (C : SharedBinaryEncoderCircuit a b) (i : Fin C.nNodes) :
    EccNodeDescriptor :=
  (eccNodeTag (C.node i), circuitNodeArgumentsAt C i)

def eccFixedDescriptorTable (C : SharedBinaryEncoderCircuit a b) : List EccNodeDescriptor :=
  List.ofFn (circuitNodeDescriptorAt C)

def circuitNodeDescriptor (C : SharedBinaryEncoderCircuit a b) (v : ℕ) : EccNodeDescriptor :=
  if h : v < C.nNodes then circuitNodeDescriptorAt C ⟨v, h⟩ else (0, none, [])

theorem circuitNodeDescriptor_eq_getD (C : SharedBinaryEncoderCircuit a b) (v : ℕ) :
    circuitNodeDescriptor C v = (eccFixedDescriptorTable C).getD v (0, none, []) := by
  by_cases hv : v < C.nNodes
  · rw [circuitNodeDescriptor, dite_eq_left hv,
      List.getD_eq_getElem _ _ (by simpa [eccFixedDescriptorTable] using hv)]
    simp [eccFixedDescriptorTable]
  · rw [circuitNodeDescriptor, dite_eq_right hv, List.getD_eq_getElem?_getD, List.getElem?_eq_none]
    · rfl
    · simpa [eccFixedDescriptorTable] using Nat.le_of_not_gt hv

theorem computableInPolyTime_eccFixedDescriptorTable (C : SharedBinaryEncoderCircuit a b) :
    ComputableInPolyTime (fun i : ℕ => (eccFixedDescriptorTable C).getD i (0, none, []))
      encNat eccNodeDescriptorEncoding :=
  computableInPolyTime_fixedListGetD eccNodeDescriptorEncoding (eccFixedDescriptorTable C) _

def shiftNodeDescriptor (p : ℕ × EccNodeDescriptor) : EccNodeDescriptor :=
  (p.2.1, shiftNodeArguments (p.1, p.2.2))

theorem computableInPolyTime_shiftNodeDescriptor :
    ComputableInPolyTime shiftNodeDescriptor (encPair encNat eccNodeDescriptorEncoding)
      eccNodeDescriptorEncoding := by
  have hcount := ComputableInPolyTime.fst encNat eccNodeDescriptorEncoding
  have hnode := ComputableInPolyTime.snd encNat eccNodeDescriptorEncoding
  exact hnode.fst'.prod (computableInPolyTime_shiftNodeArguments.comp (hcount.prod hnode.snd'))

abbrev nodeDescriptorRedirectEncoding (enc : σ ↪ List Bool) :=
  encPair (encPair enc encNat) eccNodeDescriptorEncoding

def redirectNodeDescriptor (output : σ × ℕ → ℕ) (p : (σ × ℕ) × EccNodeDescriptor) :
    EccNodeDescriptor :=
  (if p.2.2.1.isSome then 1 else p.2.1, redirectNodeArguments output (p.1, p.2.2))

theorem computableInPolyTime_redirectNodeDescriptor {enc : σ ↪ List Bool}
    {output : σ × ℕ → ℕ}
    (houtput : ComputableInPolyTime output (encPair enc encNat) encNat) :
    ComputableInPolyTime (redirectNodeDescriptor output) (nodeDescriptorRedirectEncoding enc)
      eccNodeDescriptorEncoding := by
  have hctx := ComputableInPolyTime.fst (encPair enc encNat) eccNodeDescriptorEncoding
  have hnode := ComputableInPolyTime.snd (encPair enc encNat) eccNodeDescriptorEncoding
  have htag := hnode.snd'.fst'.optionIsSome.ite (ComputableInPolyTime.const 1) hnode.fst'
  exact htag.prod ((computableInPolyTime_redirectNodeArguments houtput).comp (hctx.prod hnode.snd'))

open SharedBinaryEncoderCircuit in
theorem circuitNodeArgumentsAt_compose_right {a b c : ℕ}
    (C : SharedBinaryEncoderCircuit a b) (D : SharedBinaryEncoderCircuit b c) (j : Fin D.nNodes) :
    circuitNodeArgumentsAt (C.compose D)
      (Fin.cast (compose_nNodes C D).symm (rightNode (left := C.nNodes) j)) =
      redirectNodeArguments (fun p : Unit × ℕ =>
        if h : p.2 < b then (C.outputs ⟨p.2, h⟩).val else 0)
        (((), C.nNodes), circuitNodeArgumentsAt D j) := by
  let w : Fin (C.compose D).nNodes :=
    Fin.cast (compose_nNodes C D).symm (rightNode (left := C.nNodes) j)
  change circuitNodeArgumentsAt (C.compose D) w = _
  have hw : (C.compose D).node w = composeRightNode C D j := by
    change composeNode C D (rightNode j) = _
    exact composeNode_right C D j
  unfold circuitNodeArgumentsAt
  rw [natNodeArgs_val (C.compose D) w, natNodeArgs_val D j]
  simp only [nodeArgList, hw]
  cases hn : D.node j with
  | var i => simp [hn, composeRightNode, redirectNodeArguments, i.isLt]
  | const b => simp [hn, composeRightNode, redirectNodeArguments]
  | wire i => simp [hn, composeRightNode, redirectNodeArguments]
  | not i => simp [hn, composeRightNode, redirectNodeArguments]
  | and i j => simp [hn, composeRightNode, redirectNodeArguments]
  | xor i j => simp [hn, composeRightNode, redirectNodeArguments]

open SharedBinaryEncoderCircuit in
theorem circuitNodeArgumentsAt_parallel_right {a b c : ℕ}
    (C : SharedBinaryEncoderCircuit a b) (D : SharedBinaryEncoderCircuit a c) (j : Fin D.nNodes) :
    circuitNodeArgumentsAt (C.parallel D) (rightNode (left := C.nNodes) j) =
      shiftNodeArguments (C.nNodes, circuitNodeArgumentsAt D j) := by
  let w : Fin (C.parallel D).nNodes := rightNode (left := C.nNodes) j
  change circuitNodeArgumentsAt (C.parallel D) w = _
  have hw : (C.parallel D).node w = parallelRightNode C D j := parallelNode_right C D j
  unfold circuitNodeArgumentsAt shiftNodeArguments
  rw [natNodeArgs_val (C.parallel D) w, natNodeArgs_val D j]
  simp only [nodeArgList, hw]
  cases hn : D.node j <;> simp [hn, parallelRightNode]

open SharedBinaryEncoderCircuit in
theorem circuitNodeDescriptorAt_compose_right
    (C : SharedBinaryEncoderCircuit a b) (D : SharedBinaryEncoderCircuit b c) (j : Fin D.nNodes) :
    circuitNodeDescriptorAt (C.compose D)
      (Fin.cast (compose_nNodes C D).symm (rightNode (left := C.nNodes) j)) =
      redirectNodeDescriptor (fun p : Unit × ℕ =>
        if h : p.2 < b then (C.outputs ⟨p.2, h⟩).val else 0)
        (((), C.nNodes), circuitNodeDescriptorAt D j) := by
  apply Prod.ext
  · unfold circuitNodeDescriptorAt redirectNodeDescriptor
    change eccNodeTag (composeNode C D (rightNode j)) = _
    rw [composeNode_right]
    cases h : D.node j <;> simp [h, composeRightNode, circuitNodeArgumentsAt, eccNodeTag]
  · exact circuitNodeArgumentsAt_compose_right C D j

open SharedBinaryEncoderCircuit in
theorem circuitNodeDescriptorAt_parallel_right
    (C : SharedBinaryEncoderCircuit a b) (D : SharedBinaryEncoderCircuit a c) (j : Fin D.nNodes) :
    circuitNodeDescriptorAt (C.parallel D) (rightNode (left := C.nNodes) j) =
      shiftNodeDescriptor (C.nNodes, circuitNodeDescriptorAt D j) := by
  apply Prod.ext
  · unfold circuitNodeDescriptorAt shiftNodeDescriptor
    change eccNodeTag (parallelNode C D (rightNode j)) = eccNodeTag (D.node j)
    rw [parallelNode_right]
    cases h : D.node j <;> simp [h, parallelRightNode, eccNodeTag]
  · exact circuitNodeArgumentsAt_parallel_right C D j

end PCP.BGHSV05
