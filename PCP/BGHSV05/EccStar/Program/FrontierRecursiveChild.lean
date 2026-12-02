import PCP.BGHSV05.EccStar.Program.FrontierRecursiveOutput

/-! The one recursive descent of a node query and its address remapping. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman Codes.Spielman.SharedBinaryEncoderCircuit
  EccStarProgramMachine

theorem circuitNodeArgumentsAt_compose_left {a b c : ℕ}
    (C : SharedBinaryEncoderCircuit a b) (D : SharedBinaryEncoderCircuit b c) (j : Fin C.nNodes) :
    circuitNodeArgumentsAt (C.compose D)
      (Fin.cast (compose_nNodes C D).symm (leftNode (right := D.nNodes) j)) =
      circuitNodeArgumentsAt C j := by
  let w : Fin (C.compose D).nNodes :=
    Fin.cast (compose_nNodes C D).symm (leftNode (right := D.nNodes) j)
  change circuitNodeArgumentsAt (C.compose D) w = _
  have hw : (C.compose D).node w = composeLeftNode C D j := by
    change composeNode C D (leftNode j) = _
    exact composeNode_left C D j
  unfold circuitNodeArgumentsAt
  rw [natNodeArgs_val (C.compose D) w, natNodeArgs_val C j]
  simp only [nodeArgList, hw]
  cases hn : C.node j <;> simp [composeLeftNode, hn]

abbrev RecursiveChildLayout := ℕ × ℕ × ℕ
abbrev recursiveChildLayoutEncoding : RecursiveChildLayout ↪ List Bool :=
  encPair encNat (encPair encNat encNat)
abbrev recursiveChildResultEncoding :=
  encPair recursiveChildLayoutEncoding eccNodeArgumentsEncoding

/-- The layout fields are the child input width, parent input width, and the first
check's node count. The child block follows the first check and two wire blocks. -/
def recursiveChildOffset (l : RecursiveChildLayout) : ℕ :=
  l.2.1 + l.2.2 + 2 * (l.2.1 + l.1)

/-- A child variable first becomes a wire to the input-selector block. Existing
child arguments are offset onto the child block itself. -/
def liftRecursiveChildArgs (p : RecursiveChildLayout × EccNodeArguments) : EccNodeArguments :=
  redirectNodeArguments (fun o : RecursiveChildLayout × ℕ =>
    o.1.2.1 + o.1.2.2 + (o.1.2.1 + o.1.1) + o.1.2.1 + o.2)
    ((p.1, recursiveChildOffset p.1), p.2)

theorem computableInPolyTime_recursiveChildOffset :
    ComputableInPolyTime recursiveChildOffset recursiveChildLayoutEncoding encNat := by
  open ComputableInPolyTime in
  have hm := fst encNat (encPair encNat encNat)
  have hp := (snd encNat (encPair encNat encNat)).fst'
  have ha := (snd encNat (encPair encNat encNat)).snd'
  open ComputableInPolyTime in
  exact binary_add' (binary_add' hp ha)
    (binary_mul.comp ((const 2).prod (binary_add' hp hm)))

theorem computableInPolyTime_liftRecursiveChildArgs :
    ComputableInPolyTime liftRecursiveChildArgs recursiveChildResultEncoding
      eccNodeArgumentsEncoding := by
  let H := recursiveChildLayoutEncoding
  let R := eccNodeArgumentsEncoding
  have hh := ComputableInPolyTime.fst H R
  have hr := ComputableInPolyTime.snd H R
  have hoff := computableInPolyTime_recursiveChildOffset.comp hh
  have hd := ComputableInPolyTime.fst H encNat
  have hi := ComputableInPolyTime.snd H encNat
  have hm := hd.fst'
  have hp := hd.snd'.fst'
  have ha := hd.snd'.snd'
  open ComputableInPolyTime in
  have hout := binary_add' (binary_add' (binary_add' (binary_add' hp ha) (binary_add' hp hm)) hp) hi
  exact (computableInPolyTime_redirectNodeArguments hout).comp ((hh.prod hoff).prod hr)

theorem recursiveStep_childNodeDescriptor_exact {m m' block : ℕ}
    (A : SharedBinaryEncoderCircuit m' m)
    (L : SharedBinaryEncoderCircuit m block)
    (C : SharedBinaryEncoderCircuit block m') (j : Fin L.nNodes)
    (hj : recursiveChildOffset (m, m', A.nNodes) + j.val < (recursiveStep A L C).nNodes) :
    circuitNodeDescriptorAt (recursiveStep A L C)
      ⟨recursiveChildOffset (m, m', A.nNodes) + j.val, hj⟩ =
      redirectNodeDescriptor (fun i : ℕ × ℕ => i.1 + i.2)
        ((m' + A.nNodes + (m' + m) + m', recursiveChildOffset (m, m', A.nNodes)),
          circuitNodeDescriptorAt L j) := by
  let xA : SharedBinaryEncoderCircuit m' (m' + m) := parallel (wireCircuit id) A
  let bridge : SharedBinaryEncoderCircuit (m' + m) m := wireCircuit (Fin.natAdd m')
  let lower := bridge.compose L
  let xLower := (wireCircuit (Fin.castAdd m)).parallel lower
  let final : SharedBinaryEncoderCircuit (m' + block) m' :=
    (wireCircuit (Fin.natAdd m')).compose C
  let keep := (wireCircuit id).parallel final
  let inner := xLower.compose keep
  let w₁ : Fin lower.nNodes :=
    Fin.cast (compose_nNodes bridge L).symm (rightNode (left := bridge.nNodes) j)
  let w₂ : Fin xLower.nNodes := rightNode (left := (m' + m)) w₁
  let w₃ : Fin inner.nNodes :=
    Fin.cast (compose_nNodes xLower keep).symm (leftNode (right := keep.nNodes) w₂)
  let w₄ : Fin (xA.compose inner).nNodes :=
    Fin.cast (compose_nNodes xA inner).symm (rightNode (left := xA.nNodes) w₃)
  have he : w₄.val = recursiveChildOffset (m, m', A.nNodes) + j.val := by
    change m' + A.nNodes + (m' + m + (m' + m + j.val)) = _
    unfold recursiveChildOffset
    dsimp
    omega
  have hw : (⟨recursiveChildOffset (m, m', A.nNodes) + j.val, hj⟩ :
      Fin (recursiveStep A L C).nNodes) = w₄ := Fin.ext he.symm
  rw [hw]
  change circuitNodeDescriptorAt (xA.compose inner) w₄ = _
  rw [show circuitNodeDescriptorAt (xA.compose inner) w₄ =
      redirectNodeDescriptor (fun p : Unit × ℕ =>
        if h : p.2 < m' + m then (xA.outputs ⟨p.2, h⟩).val else 0)
        (((), xA.nNodes), circuitNodeDescriptorAt inner w₃) from
    circuitNodeDescriptorAt_compose_right xA inner w₃]
  have hleft : circuitNodeDescriptorAt inner w₃ = circuitNodeDescriptorAt xLower w₂ := by
    apply Prod.ext
    · change eccNodeTag (composeNode xLower keep (leftNode w₂)) = eccNodeTag (xLower.node w₂)
      rw [composeNode_left]
      cases h : xLower.node w₂ <;> simp [composeLeftNode, eccNodeTag, h]
    · exact circuitNodeArgumentsAt_compose_left xLower keep w₂
  rw [hleft]
  rw [show circuitNodeDescriptorAt xLower w₂ =
      shiftNodeDescriptor (m' + m, circuitNodeDescriptorAt lower w₁) from
    circuitNodeDescriptorAt_parallel_right (wireCircuit (Fin.castAdd m)) lower w₁]
  rw [show circuitNodeDescriptorAt lower w₁ =
      redirectNodeDescriptor (fun p : Unit × ℕ =>
        if h : p.2 < m then (bridge.outputs ⟨p.2, h⟩).val else 0)
        (((), bridge.nNodes), circuitNodeDescriptorAt L j) from
    circuitNodeDescriptorAt_compose_right bridge L j]
  unfold circuitNodeDescriptorAt circuitNodeArgumentsAt
  cases L.node j <;>
    simp [eccNodeTag, redirectNodeDescriptor, shiftNodeDescriptor, redirectNodeArguments,
      shiftNodeArguments, recursiveChildOffset,
      bridge, wireCircuit, xA, parallel_nNodes] <;> omega

theorem recursiveStep_childNodeArgs_exact {m m' block : ℕ}
    (A : SharedBinaryEncoderCircuit m' m) (L : SharedBinaryEncoderCircuit m block)
    (C : SharedBinaryEncoderCircuit block m') (j : Fin L.nNodes)
    (hj : recursiveChildOffset (m, m', A.nNodes) + j.val < (recursiveStep A L C).nNodes) :
    circuitNodeArgumentsAt (recursiveStep A L C)
      ⟨recursiveChildOffset (m, m', A.nNodes) + j.val, hj⟩ =
      liftRecursiveChildArgs ((m, m', A.nNodes), circuitNodeArgumentsAt L j) :=
  congrArg Prod.snd (recursiveStep_childNodeDescriptor_exact A L C j hj)

end PCP.BGHSV05
