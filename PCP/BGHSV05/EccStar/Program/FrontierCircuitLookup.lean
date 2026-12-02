import PCP.BGHSV05.EccStar.Program.FrontierStrongOutput

/-! Compile exact address dispatch through serial and parallel circuit blocks. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman Codes.Spielman.SharedBinaryEncoderCircuit

def circuitBlockLookup (leftCount : σ → ℕ) (left right : σ × ℕ → α)
    (remap : (σ × ℕ) × α → α) (p : σ × ℕ) : α :=
  if p.2 < leftCount p.1 then left p
  else remap ((p.1, leftCount p.1), right (p.1, p.2 - leftCount p.1))

theorem computableInPolyTime_circuitBlockLookup {σ α : Type}
    {E : σ ↪ List Bool} {R : α ↪ List Bool}
    {leftCount : σ → ℕ} {left right : σ × ℕ → α} {remap : (σ × ℕ) × α → α}
    (hcount : ComputableInPolyTime leftCount E encNat)
    (hl : ComputableInPolyTime left (encPair E encNat) R)
    (hr : ComputableInPolyTime right (encPair E encNat) R)
    (hm : ComputableInPolyTime remap (encPair (encPair E encNat) R) R) :
    ComputableInPolyTime (circuitBlockLookup leftCount left right remap) (encPair E encNat) R := by
  have he := ComputableInPolyTime.fst E encNat
  have hv := ComputableInPolyTime.snd E encNat
  have hc := hcount.comp he
  have hright := hr.comp (he.prod (ComputableInPolyTime.binary_sub' hv hc))
  have hremap := hm.comp ((he.prod hc).prod hright)
  refine ((ComputableInPolyTime.binary_lt' hv hc).ite hl hremap).of_enc_eq
    (g := circuitBlockLookup leftCount left right remap) fun p => ?_
  simp [circuitBlockLookup, Function.comp_apply]

abbrev parallelDescriptorLookup (leftCount : σ → ℕ) (left right : σ × ℕ → EccNodeDescriptor) :=
  circuitBlockLookup leftCount left right (fun p => shiftNodeDescriptor (p.1.2, p.2))

abbrev composeDescriptorLookup (leftCount : σ → ℕ) (left right : σ × ℕ → EccNodeDescriptor)
    (leftOutput : σ × ℕ → ℕ) :=
  circuitBlockLookup leftCount left right (redirectNodeDescriptor leftOutput)

theorem computableInPolyTime_parallelDescriptorLookup {σ : Type} {E : σ ↪ List Bool}
    {leftCount : σ → ℕ} {left right : σ × ℕ → EccNodeDescriptor}
    (hcount : ComputableInPolyTime leftCount E encNat)
    (hl : ComputableInPolyTime left (encPair E encNat) eccNodeDescriptorEncoding)
    (hr : ComputableInPolyTime right (encPair E encNat) eccNodeDescriptorEncoding) :
    ComputableInPolyTime (parallelDescriptorLookup leftCount left right)
      (encPair E encNat) eccNodeDescriptorEncoding := by
  have hctx := ComputableInPolyTime.fst (encPair E encNat) eccNodeDescriptorEncoding
  have hnode := ComputableInPolyTime.snd (encPair E encNat) eccNodeDescriptorEncoding
  exact computableInPolyTime_circuitBlockLookup hcount hl hr
    (computableInPolyTime_shiftNodeDescriptor.comp (hctx.snd'.prod hnode))

theorem computableInPolyTime_composeDescriptorLookup {σ : Type} {E : σ ↪ List Bool}
    {leftCount : σ → ℕ} {left right : σ × ℕ → EccNodeDescriptor} {leftOutput : σ × ℕ → ℕ}
    (hcount : ComputableInPolyTime leftCount E encNat)
    (hl : ComputableInPolyTime left (encPair E encNat) eccNodeDescriptorEncoding)
    (hr : ComputableInPolyTime right (encPair E encNat) eccNodeDescriptorEncoding)
    (ho : ComputableInPolyTime leftOutput (encPair E encNat) encNat) :
    ComputableInPolyTime (composeDescriptorLookup leftCount left right leftOutput)
      (encPair E encNat) eccNodeDescriptorEncoding :=
  computableInPolyTime_circuitBlockLookup hcount hl hr
    (computableInPolyTime_redirectNodeDescriptor ho)

def parallelCircuitLookup {σ : Type} (leftCount : σ → ℕ)
    (left right : σ × ℕ → EccNodeArguments) (p : σ × ℕ) : EccNodeArguments :=
  if p.2 < leftCount p.1 then left p
  else shiftNodeArguments (leftCount p.1, right (p.1, p.2 - leftCount p.1))

def composeCircuitLookup {σ : Type} (leftCount : σ → ℕ)
    (left right : σ × ℕ → EccNodeArguments) (leftOutput : σ × ℕ → ℕ)
    (p : σ × ℕ) : EccNodeArguments :=
  if p.2 < leftCount p.1 then left p
  else redirectNodeArguments leftOutput ((p.1, leftCount p.1), right (p.1, p.2 - leftCount p.1))

theorem computableInPolyTime_parallelCircuitLookup {σ : Type} {E : σ ↪ List Bool}
    {leftCount : σ → ℕ} {left right : σ × ℕ → EccNodeArguments}
    (hcount : ComputableInPolyTime leftCount E encNat)
    (hl : ComputableInPolyTime left (encPair E encNat) eccNodeArgumentsEncoding)
    (hr : ComputableInPolyTime right (encPair E encNat) eccNodeArgumentsEncoding) :
    ComputableInPolyTime (parallelCircuitLookup leftCount left right)
      (encPair E encNat) eccNodeArgumentsEncoding := by
  have he := ComputableInPolyTime.fst E encNat
  have hv := ComputableInPolyTime.snd E encNat
  have hc := hcount.comp he
  have hright := hr.comp (he.prod (ComputableInPolyTime.binary_sub' hv hc))
  have hshift := computableInPolyTime_shiftNodeArguments.comp (hc.prod hright)
  refine ((ComputableInPolyTime.binary_lt' hv hc).ite hl hshift).of_enc_eq
    (g := parallelCircuitLookup leftCount left right) fun p => ?_
  simp [parallelCircuitLookup, Function.comp_apply]

theorem computableInPolyTime_composeCircuitLookup {σ : Type} {E : σ ↪ List Bool}
    {leftCount : σ → ℕ} {left right : σ × ℕ → EccNodeArguments}
    {leftOutput : σ × ℕ → ℕ}
    (hcount : ComputableInPolyTime leftCount E encNat)
    (hl : ComputableInPolyTime left (encPair E encNat) eccNodeArgumentsEncoding)
    (hr : ComputableInPolyTime right (encPair E encNat) eccNodeArgumentsEncoding)
    (ho : ComputableInPolyTime leftOutput (encPair E encNat) encNat) :
    ComputableInPolyTime (composeCircuitLookup leftCount left right leftOutput)
      (encPair E encNat) eccNodeArgumentsEncoding :=
  computableInPolyTime_circuitBlockLookup hcount hl hr (computableInPolyTime_redirectNodeArguments ho)

theorem circuitNodeArguments_eq_at {a b : ℕ} (C : SharedBinaryEncoderCircuit a b)
    (v : Fin C.nNodes) : circuitNodeArguments C v.val = circuitNodeArgumentsAt C v := by
  rw [circuitNodeArguments, dite_eq_left v.isLt]

theorem circuitNodeArguments_eq_default {a b : ℕ} (C : SharedBinaryEncoderCircuit a b)
    {v : ℕ} (h : C.nNodes ≤ v) : circuitNodeArguments C v = (none, []) := by
  rw [circuitNodeArguments, dite_eq_right (Nat.not_lt_of_ge h)]

theorem parallelCircuitLookup_eq {a b c : ℕ}
    (C : SharedBinaryEncoderCircuit a b) (D : SharedBinaryEncoderCircuit a c) (v : ℕ) :
    parallelCircuitLookup (fun _ : Unit => C.nNodes)
      (fun p => circuitNodeArguments C p.2) (fun p => circuitNodeArguments D p.2) ((), v) =
        circuitNodeArguments (C.parallel D) v := by
  by_cases hv : v < C.nNodes
  · let i : Fin C.nNodes := ⟨v, hv⟩
    let w : Fin (C.parallel D).nNodes := leftNode (right := D.nNodes) i
    change parallelCircuitLookup _ _ _ ((), i.val) = circuitNodeArguments (C.parallel D) w.val
    rw [circuitNodeArguments_eq_at, circuitNodeArgumentsAt_parallel_left,
      ← circuitNodeArguments_eq_at]
    simp [parallelCircuitLookup, i, hv]
  · by_cases hj : v - C.nNodes < D.nNodes
    · let j : Fin D.nNodes := ⟨v - C.nNodes, hj⟩
      let w : Fin (C.parallel D).nNodes := rightNode (left := C.nNodes) j
      have hw : w.val = v := Nat.add_sub_of_le (Nat.le_of_not_gt hv)
      rw [← hw, circuitNodeArguments_eq_at, circuitNodeArgumentsAt_parallel_right]
      rw [hw, ← circuitNodeArguments_eq_at]
      simp [parallelCircuitLookup, hv, j]
    · have hbad : (C.parallel D).nNodes ≤ v := by rw [parallel_nNodes]; omega
      rw [circuitNodeArguments_eq_default _ hbad]
      simp [parallelCircuitLookup, hv, circuitNodeArguments_eq_default D (Nat.le_of_not_gt hj),
        shiftNodeArguments]

theorem composeCircuitLookup_eq {a b c : ℕ}
    (C : SharedBinaryEncoderCircuit a b) (D : SharedBinaryEncoderCircuit b c) (v : ℕ) :
    composeCircuitLookup (fun _ : Unit => C.nNodes)
      (fun p => circuitNodeArguments C p.2) (fun p => circuitNodeArguments D p.2)
      (fun p => (circuitOutputTable C).getD p.2 0) ((), v) =
        circuitNodeArguments (C.compose D) v := by
  by_cases hv : v < C.nNodes
  · let i : Fin C.nNodes := ⟨v, hv⟩
    let w : Fin (C.compose D).nNodes :=
      Fin.cast (compose_nNodes C D).symm (leftNode (right := D.nNodes) i)
    change composeCircuitLookup _ _ _ _ ((), i.val) = circuitNodeArguments (C.compose D) w.val
    rw [circuitNodeArguments_eq_at, circuitNodeArgumentsAt_compose_left,
      ← circuitNodeArguments_eq_at]
    simp [composeCircuitLookup, i, hv]
  · by_cases hj : v - C.nNodes < D.nNodes
    · let j : Fin D.nNodes := ⟨v - C.nNodes, hj⟩
      let w : Fin (C.compose D).nNodes :=
        Fin.cast (compose_nNodes C D).symm (rightNode (left := C.nNodes) j)
      have hw : w.val = v := Nat.add_sub_of_le (Nat.le_of_not_gt hv)
      rw [← hw, circuitNodeArguments_eq_at, circuitNodeArgumentsAt_compose_right]
      rw [hw, ← circuitNodeArguments_eq_at]
      simp only [composeCircuitLookup, hv, ite_false]
      change redirectNodeArguments (fun p : Unit × ℕ => (circuitOutputTable C).getD p.2 0)
          (((), C.nNodes), circuitNodeArguments D j.val) = _
      rw [circuitNodeArguments_eq_at]
      unfold circuitNodeArgumentsAt redirectNodeArguments
      cases hn : D.node j with
      | var k => simp [circuitOutputTable, k.isLt]
      | const _ | wire _ | not _ | and _ _ | xor _ _ => rfl
    · have hbad : (C.compose D).nNodes ≤ v := by rw [compose_nNodes]; omega
      rw [circuitNodeArguments_eq_default _ hbad]
      simp [composeCircuitLookup, hv, circuitNodeArguments_eq_default D (Nat.le_of_not_gt hj),
        redirectNodeArguments]

theorem parallelCircuitLookup_refines {σ : Type} {a b c : ℕ}
    (C : SharedBinaryEncoderCircuit a b) (D : SharedBinaryEncoderCircuit a c) (s : σ)
    {leftCount : σ → ℕ} {left right : σ × ℕ → EccNodeArguments} (hc : leftCount s = C.nNodes)
    (hl : ∀ v, left (s, v) = circuitNodeArguments C v)
    (hr : ∀ v, right (s, v) = circuitNodeArguments D v) (v : ℕ) :
    parallelCircuitLookup leftCount left right (s, v) = circuitNodeArguments (C.parallel D) v := by
  rw [← parallelCircuitLookup_eq C D v]
  simp [parallelCircuitLookup, hc, hl, hr]

theorem composeCircuitLookup_refines {σ : Type} {a b c : ℕ}
    (C : SharedBinaryEncoderCircuit a b) (D : SharedBinaryEncoderCircuit b c) (s : σ)
    {leftCount : σ → ℕ} {left right : σ × ℕ → EccNodeArguments} {leftOutput : σ × ℕ → ℕ}
    (hc : leftCount s = C.nNodes)
    (hl : ∀ v, left (s, v) = circuitNodeArguments C v)
    (hr : ∀ v, right (s, v) = circuitNodeArguments D v)
    (ho : ∀ v, leftOutput (s, v) = (circuitOutputTable C).getD v 0) (v : ℕ) :
    composeCircuitLookup leftCount left right leftOutput (s, v) =
      circuitNodeArguments (C.compose D) v := by
  rw [← composeCircuitLookup_eq C D v]
  unfold composeCircuitLookup
  simp only [hc, hl, hr]
  split
  · rfl
  · unfold redirectNodeArguments
    cases (circuitNodeArguments D (v - C.nNodes)).1 <;> simp [ho]

theorem circuitNodeDescriptorAt_parallel_left (C : SharedBinaryEncoderCircuit a b)
    (D : SharedBinaryEncoderCircuit a c) (j : Fin C.nNodes) :
    circuitNodeDescriptorAt (C.parallel D) (leftNode (right := D.nNodes) j) =
      circuitNodeDescriptorAt C j := by
  apply Prod.ext
  · change eccNodeTag (parallelNode C D (leftNode j)) = eccNodeTag (C.node j)
    rw [parallelNode_left]
    cases h : C.node j <;> simp [parallelLeftNode, eccNodeTag, h]
  · exact circuitNodeArgumentsAt_parallel_left C D j

theorem circuitNodeDescriptorAt_compose_left (C : SharedBinaryEncoderCircuit a b)
    (D : SharedBinaryEncoderCircuit b c) (j : Fin C.nNodes) :
    circuitNodeDescriptorAt (C.compose D)
      (Fin.cast (compose_nNodes C D).symm (leftNode (right := D.nNodes) j)) =
      circuitNodeDescriptorAt C j := by
  apply Prod.ext
  · change eccNodeTag (composeNode C D (leftNode j)) = eccNodeTag (C.node j)
    rw [composeNode_left]
    cases h : C.node j <;> simp [composeLeftNode, eccNodeTag, h]
  · exact circuitNodeArgumentsAt_compose_left C D j

theorem circuitNodeDescriptor_eq_at {a b : ℕ} (C : SharedBinaryEncoderCircuit a b)
    (v : Fin C.nNodes) : circuitNodeDescriptor C v.val = circuitNodeDescriptorAt C v := by
  rw [circuitNodeDescriptor, dite_eq_left v.isLt]

theorem circuitNodeDescriptor_eq_default {a b : ℕ} (C : SharedBinaryEncoderCircuit a b)
    {v : ℕ} (h : C.nNodes ≤ v) : circuitNodeDescriptor C v = (0, none, []) := by
  rw [circuitNodeDescriptor, dite_eq_right (Nat.not_lt_of_ge h)]

theorem parallelDescriptorLookup_eq {a b c : ℕ}
    (C : SharedBinaryEncoderCircuit a b) (D : SharedBinaryEncoderCircuit a c) (v : ℕ) :
    parallelDescriptorLookup (fun _ : Unit => C.nNodes)
      (fun p => circuitNodeDescriptor C p.2) (fun p => circuitNodeDescriptor D p.2) ((), v) =
        circuitNodeDescriptor (C.parallel D) v := by
  by_cases hv : v < C.nNodes
  · let i : Fin C.nNodes := ⟨v, hv⟩
    let w : Fin (C.parallel D).nNodes := leftNode (right := D.nNodes) i
    change parallelDescriptorLookup _ _ _ ((), i.val) = circuitNodeDescriptor (C.parallel D) w.val
    rw [circuitNodeDescriptor_eq_at, circuitNodeDescriptorAt_parallel_left,
      ← circuitNodeDescriptor_eq_at]
    simp [parallelDescriptorLookup, circuitBlockLookup, i, hv]
  · by_cases hj : v - C.nNodes < D.nNodes
    · let j : Fin D.nNodes := ⟨v - C.nNodes, hj⟩
      let w : Fin (C.parallel D).nNodes := rightNode (left := C.nNodes) j
      have hw : w.val = v := Nat.add_sub_of_le (Nat.le_of_not_gt hv)
      rw [← hw, circuitNodeDescriptor_eq_at, circuitNodeDescriptorAt_parallel_right]
      rw [hw, ← circuitNodeDescriptor_eq_at]
      simp [parallelDescriptorLookup, circuitBlockLookup, hv, j]
    · have hbad : (C.parallel D).nNodes ≤ v := by rw [parallel_nNodes]; omega
      rw [circuitNodeDescriptor_eq_default _ hbad]
      simp [parallelDescriptorLookup, circuitBlockLookup, hv, circuitNodeDescriptor_eq_default D (Nat.le_of_not_gt hj),
        shiftNodeDescriptor, shiftNodeArguments]

theorem composeDescriptorLookup_eq {a b c : ℕ}
    (C : SharedBinaryEncoderCircuit a b) (D : SharedBinaryEncoderCircuit b c) (v : ℕ) :
    composeDescriptorLookup (fun _ : Unit => C.nNodes)
      (fun p => circuitNodeDescriptor C p.2) (fun p => circuitNodeDescriptor D p.2)
      (fun p => (circuitOutputTable C).getD p.2 0) ((), v) =
        circuitNodeDescriptor (C.compose D) v := by
  by_cases hv : v < C.nNodes
  · let i : Fin C.nNodes := ⟨v, hv⟩
    let w : Fin (C.compose D).nNodes :=
      Fin.cast (compose_nNodes C D).symm (leftNode (right := D.nNodes) i)
    change composeDescriptorLookup _ _ _ _ ((), i.val) = circuitNodeDescriptor (C.compose D) w.val
    rw [circuitNodeDescriptor_eq_at, circuitNodeDescriptorAt_compose_left,
      ← circuitNodeDescriptor_eq_at]
    simp [composeDescriptorLookup, circuitBlockLookup, i, hv]
  · by_cases hj : v - C.nNodes < D.nNodes
    · let j : Fin D.nNodes := ⟨v - C.nNodes, hj⟩
      let w : Fin (C.compose D).nNodes :=
        Fin.cast (compose_nNodes C D).symm (rightNode (left := C.nNodes) j)
      have hw : w.val = v := Nat.add_sub_of_le (Nat.le_of_not_gt hv)
      rw [← hw, circuitNodeDescriptor_eq_at, circuitNodeDescriptorAt_compose_right]
      rw [hw, ← circuitNodeDescriptor_eq_at]
      simp only [composeDescriptorLookup, circuitBlockLookup, hv, ite_false]
      change redirectNodeDescriptor (fun p : Unit × ℕ => (circuitOutputTable C).getD p.2 0)
          (((), C.nNodes), circuitNodeDescriptor D j.val) = _
      rw [circuitNodeDescriptor_eq_at]
      unfold circuitNodeDescriptorAt circuitNodeArgumentsAt redirectNodeDescriptor redirectNodeArguments
      cases hn : D.node j with
      | var k => simp [circuitOutputTable, k.isLt]
      | const _ | wire _ | not _ | and _ _ | xor _ _ => rfl
    · have hbad : (C.compose D).nNodes ≤ v := by rw [compose_nNodes]; omega
      rw [circuitNodeDescriptor_eq_default _ hbad]
      simp [composeDescriptorLookup, circuitBlockLookup, hv, circuitNodeDescriptor_eq_default D (Nat.le_of_not_gt hj),
        redirectNodeDescriptor, redirectNodeArguments]

theorem parallelDescriptorLookup_refines {σ : Type} {a b c : ℕ}
    (C : SharedBinaryEncoderCircuit a b) (D : SharedBinaryEncoderCircuit a c) (s : σ)
    {leftCount : σ → ℕ} {left right : σ × ℕ → EccNodeDescriptor} (hc : leftCount s = C.nNodes)
    (hl : ∀ v, left (s, v) = circuitNodeDescriptor C v)
    (hr : ∀ v, right (s, v) = circuitNodeDescriptor D v) (v : ℕ) :
    parallelDescriptorLookup leftCount left right (s, v) = circuitNodeDescriptor (C.parallel D) v := by
  rw [← parallelDescriptorLookup_eq C D v]
  simp [parallelDescriptorLookup, circuitBlockLookup, hc, hl, hr]

theorem composeDescriptorLookup_refines {σ : Type} {a b c : ℕ}
    (C : SharedBinaryEncoderCircuit a b) (D : SharedBinaryEncoderCircuit b c) (s : σ)
    {leftCount : σ → ℕ} {left right : σ × ℕ → EccNodeDescriptor} {leftOutput : σ × ℕ → ℕ}
    (hc : leftCount s = C.nNodes)
    (hl : ∀ v, left (s, v) = circuitNodeDescriptor C v)
    (hr : ∀ v, right (s, v) = circuitNodeDescriptor D v)
    (ho : ∀ v, leftOutput (s, v) = (circuitOutputTable C).getD v 0) (v : ℕ) :
    composeDescriptorLookup leftCount left right leftOutput (s, v) =
      circuitNodeDescriptor (C.compose D) v := by
  rw [← composeDescriptorLookup_eq C D v]
  unfold composeDescriptorLookup circuitBlockLookup
  simp only [hc, hl, hr]
  split
  · rfl
  · unfold redirectNodeDescriptor redirectNodeArguments
    cases (circuitNodeDescriptor D (v - C.nNodes)).2.1 <;> simp [ho]

def wireArgs {σ : Type} (count : σ → ℕ) (p : σ × ℕ) : EccNodeArguments :=
  if p.2 < count p.1 then (some p.2, []) else (none, [])

theorem computableInPolyTime_wireArgs {σ : Type} {E : σ ↪ List Bool} {count : σ → ℕ}
    (hc : ComputableInPolyTime count E encNat) :
    ComputableInPolyTime (wireArgs count) (encPair E encNat) eccNodeArgumentsEncoding := by
  have hN := hc.comp (ComputableInPolyTime.fst E encNat)
  have hv := ComputableInPolyTime.snd E encNat
  have hs : ComputableInDegree some encNat (encOption encNat) 1 1 := ComputableInDegree.optionSome
  have h := (hs.computableInPolyTime.comp hv).prod
    (ComputableInPolyTime.const (encOut := encList encNat) [])
  exact ((ComputableInPolyTime.binary_lt' hv hN).ite h (ComputableInPolyTime.const (none, [])))
    |>.of_enc_eq (g := wireArgs count) fun p => by simp [wireArgs, Function.comp_apply]

theorem wireArgs_eq {σ : Type} {a b : ℕ} (f : Fin b → Fin a) (count : σ → ℕ)
    (s : σ) (h : count s = a) (v : ℕ) :
    wireArgs count (s, v) = circuitNodeArguments (wireCircuit f) v := by
  by_cases hv : v < a
  · let j : Fin (wireCircuit f).nNodes := ⟨v, hv⟩
    rw [show v = j.val from rfl, circuitNodeArguments_eq_at]
    unfold circuitNodeArgumentsAt
    rw [natNodeArgs_wire]
    simp [wireArgs, h, j, hv, wireCircuit]
  · have hbad : (wireCircuit f).nNodes ≤ v := Nat.le_of_not_gt hv
    simp [wireArgs, h, hv, circuitNodeArguments_eq_default _ hbad]

theorem circuitOutputTable_getD_default {a b : ℕ} (C : SharedBinaryEncoderCircuit a b)
    {i : ℕ} (hi : b ≤ i) : (circuitOutputTable C).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
  · rfl
  · simpa [circuitOutputTable] using hi

theorem circuitOutputTable_getD_compose {a b c : ℕ} (C : SharedBinaryEncoderCircuit a b)
    (D : SharedBinaryEncoderCircuit b c) (i : ℕ) :
    (circuitOutputTable (C.compose D)).getD i 0 =
      if i < c then C.nNodes + (circuitOutputTable D).getD i 0 else 0 := by
  by_cases hi : i < c
  · let j : Fin c := ⟨i, hi⟩
    rw [show i = j.val from rfl, circuitOutputTable_getD, ite_eq_left j.isLt,
      circuitOutputTable_getD]
    rfl
  · rw [ite_eq_right hi, circuitOutputTable_getD_default _ (Nat.le_of_not_gt hi)]

theorem circuitOutputTable_getD_parallel {a b c : ℕ} (C : SharedBinaryEncoderCircuit a b)
    (D : SharedBinaryEncoderCircuit a c) (i : ℕ) :
    (circuitOutputTable (C.parallel D)).getD i 0 =
      if i < b then (circuitOutputTable C).getD i 0
      else if i < b + c then C.nNodes + (circuitOutputTable D).getD (i - b) 0
      else 0 := by
  by_cases hi : i < b
  · let j : Fin b := ⟨i, hi⟩
    let w : Fin (b + c) := Fin.castAdd c j
    rw [ite_eq_left hi, show i = w.val from rfl, circuitOutputTable_getD]
    change ((Fin.append (fun j => leftNode (right := D.nNodes) (C.outputs j))
      (fun j => rightNode (left := C.nNodes) (D.outputs j))) (Fin.castAdd c j)).val =
        (circuitOutputTable C).getD j.val 0
    rw [Fin.append_left, circuitOutputTable_getD]
    rfl
  · rw [ite_eq_right hi]
    by_cases he : i < b + c
    · let j : Fin c := ⟨i - b, by omega⟩
      let w : Fin (b + c) := Fin.natAdd b j
      have hw : w.val = i := Nat.add_sub_of_le (Nat.le_of_not_gt hi)
      rw [ite_eq_left he, ← hw, circuitOutputTable_getD]
      change ((Fin.append (fun j => leftNode (right := D.nNodes) (C.outputs j))
        (fun j => rightNode (left := C.nNodes) (D.outputs j))) (Fin.natAdd b j)).val = _
      rw [Fin.append_right, rightNode_val, hw]
      change _ = C.nNodes + (circuitOutputTable D).getD j.val 0
      rw [circuitOutputTable_getD]
    · rw [ite_eq_right he, circuitOutputTable_getD_default _ (Nat.le_of_not_gt he)]

theorem circuitOutputTable_getD_wire {a b : ℕ} (f : Fin b → Fin a) (i : ℕ) :
    (circuitOutputTable (wireCircuit f)).getD i 0 =
      if h : i < b then (f ⟨i, h⟩).val else 0 := by
  by_cases hi : i < b
  · let j : Fin b := ⟨i, hi⟩
    rw [show i = j.val from rfl, circuitOutputTable_getD, dite_eq_left j.isLt]
    rfl
  · rw [dite_eq_right hi, circuitOutputTable_getD_default _ (Nat.le_of_not_gt hi)]

end PCP.BGHSV05
