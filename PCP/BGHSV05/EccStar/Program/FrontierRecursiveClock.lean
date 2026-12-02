import PCP.BGHSV05.EccStar.Program.FrontierRecursiveChild

/-! A binary node-query address supplies the clock for recursive descent. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman Codes.Spielman.SharedBinaryEncoderCircuit

theorem circuitNodeArgumentsAt_parallel_left {a b c : ℕ}
    (C : SharedBinaryEncoderCircuit a b) (D : SharedBinaryEncoderCircuit a c) (j : Fin C.nNodes) :
    circuitNodeArgumentsAt (C.parallel D) (leftNode (right := D.nNodes) j) =
      circuitNodeArgumentsAt C j := by
  let w : Fin (C.parallel D).nNodes := leftNode (right := D.nNodes) j
  change circuitNodeArgumentsAt (C.parallel D) w = _
  have hw : (C.parallel D).node w = parallelLeftNode C D j := parallelNode_left C D j
  unfold circuitNodeArgumentsAt
  rw [EccStarProgramMachine.natNodeArgs_val (C.parallel D) w,
    EccStarProgramMachine.natNodeArgs_val C j]
  simp only [nodeArgList, hw]
  cases hn : C.node j <;> simp [parallelLeftNode, hn]

def circuitNodeArguments {a b : ℕ} (C : SharedBinaryEncoderCircuit a b) (v : ℕ) :
    EccNodeArguments :=
  if h : v < C.nNodes then circuitNodeArgumentsAt C ⟨v, h⟩ else (none, [])

theorem circuitNodeArguments_castOutputs {a b c : ℕ} (he : b = c)
    (C : SharedBinaryEncoderCircuit a b) (v : ℕ) :
    circuitNodeArguments (castOutputs he C) v = circuitNodeArguments C v := by
  cases he
  rfl

theorem eccRecursiveNodeArgs_eq_circuitNodeArguments (D : StrongRecursiveData) (k v : ℕ) :
    eccRecursiveNodeArgs D (k, v) = circuitNodeArguments (recursiveCircuit D.encoderData k) v := by
  unfold eccRecursiveNodeArgs circuitNodeArguments
  split <;> rename_i h
  · rw [dite_eq_left h]
    unfold circuitNodeArgumentsAt
    cases (recursiveCircuit D.encoderData k).node ⟨v, h⟩ <;> rfl
  · rw [dite_eq_right h]

theorem recursiveStep_wireDescriptor {m m' block : ℕ}
    (A : SharedBinaryEncoderCircuit m' m) (L : SharedBinaryEncoderCircuit m block)
    (C : SharedBinaryEncoderCircuit block m') {v : ℕ} (hv : v < m') :
    circuitNodeArguments (recursiveStep A L C) v = (some v, []) := by
  let V : SharedBinaryEncoderCircuit m' m' := wireCircuit id
  let xA := V.parallel A
  let lower : SharedBinaryEncoderCircuit (m' + m) block :=
    (wireCircuit (Fin.natAdd m')).compose L
  let xLower := (wireCircuit (Fin.castAdd m)).parallel lower
  let final : SharedBinaryEncoderCircuit (m' + block) m' :=
    (wireCircuit (Fin.natAdd m')).compose C
  let keep := (wireCircuit id).parallel final
  let inner := xLower.compose keep
  let j : Fin V.nNodes := ⟨v, hv⟩
  let w₁ : Fin xA.nNodes := leftNode (right := A.nNodes) j
  let w₂ : Fin (xA.compose inner).nNodes :=
    Fin.cast (compose_nNodes xA inner).symm (leftNode (right := inner.nNodes) w₁)
  have he : w₂.val = v := rfl
  change circuitNodeArguments (xA.compose inner) v = _
  rw [← he, circuitNodeArguments, dite_eq_left w₂.isLt]
  change circuitNodeArgumentsAt (xA.compose inner) w₂ = (some v, [])
  rw [show circuitNodeArgumentsAt (xA.compose inner) w₂ = circuitNodeArgumentsAt xA w₁ from
    circuitNodeArgumentsAt_compose_left xA inner w₁]
  rw [show circuitNodeArgumentsAt xA w₁ = circuitNodeArgumentsAt V j from
    circuitNodeArgumentsAt_parallel_left V A j]
  simp [circuitNodeArgumentsAt, V, wireCircuit, EccStarProgramMachine.natNodeArgs, nodeArgList, j, hv]

theorem eccRecursiveNodeArgs_of_largeLevel (D : StrongRecursiveData) {k v : ℕ}
    (hk : 0 < k) (hv : v.size ≤ k) :
    eccRecursiveNodeArgs D (k, v) = (some v, []) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hv' : v < 2 ^ (k + 1) := Nat.size_le.mp hv
  have hm : 2 ^ (k + 1) ≤ messageLength D.n₀ (k + 1) :=
    Nat.le_mul_of_pos_left _ D.n₀_pos
  rw [eccRecursiveNodeArgs_eq_circuitNodeArguments, recursiveCircuit, circuitNodeArguments_castOutputs]
  exact recursiveStep_wireDescriptor _ _ _ (hv'.trans_le hm)

noncomputable def eccRecursiveNodeDescriptor (D : StrongRecursiveData) (q : ℕ × ℕ) :
    EccNodeDescriptor :=
  circuitNodeDescriptor (recursiveCircuit D.encoderData q.1) q.2

theorem circuitNodeDescriptor_castOutputs {a b c : ℕ} (he : b = c)
    (C : SharedBinaryEncoderCircuit a b) (v : ℕ) :
    circuitNodeDescriptor (castOutputs he C) v = circuitNodeDescriptor C v := by
  cases he
  rfl

theorem eccRecursiveNodeDescriptor_snd (D : StrongRecursiveData) (k v : ℕ) :
    (eccRecursiveNodeDescriptor D (k, v)).2 = eccRecursiveNodeArgs D (k, v) := by
  rw [eccRecursiveNodeArgs_eq_circuitNodeArguments]
  unfold eccRecursiveNodeDescriptor circuitNodeDescriptor circuitNodeArguments
  split <;> rfl

theorem eccRecursiveNodeDescriptor_of_largeLevel (D : StrongRecursiveData) {k v : ℕ}
    (hk : 0 < k) (hv : v.size ≤ k) :
    eccRecursiveNodeDescriptor D (k, v) = (5, some v, []) := by
  have ha := eccRecursiveNodeArgs_of_largeLevel D hk hv
  rw [eccRecursiveNodeArgs_eq_circuitNodeArguments] at ha
  unfold eccRecursiveNodeDescriptor circuitNodeDescriptor
  unfold circuitNodeArguments at ha
  split <;> rename_i h
  · rw [dite_eq_left h] at ha
    apply Prod.ext
    · simp only [circuitNodeDescriptorAt]
      have hvar := congrArg Prod.fst ha
      simp only [circuitNodeArgumentsAt] at hvar
      cases hn : (recursiveCircuit D.encoderData k).node ⟨v, h⟩ <;>
        simp [hn, eccNodeTag] at hvar ⊢
    · exact ha
  · rw [dite_eq_right h] at ha
    cases ha

def eccRecursiveQueryFastPath (p : ℕ × ℕ) : Prop := 0 < p.1 ∧ p.2.size ≤ p.1

instance (p : ℕ × ℕ) : Decidable (eccRecursiveQueryFastPath p) :=
  inferInstanceAs (Decidable (0 < p.1 ∧ p.2.size ≤ p.1))

theorem eccRecursiveQueryBounded_clock {p : ℕ × ℕ} (h : ¬ eccRecursiveQueryFastPath p) :
    p.1 ≤ (encNat p.2).length := by
  rw [length_encNat_eq_size]
  unfold eccRecursiveQueryFastPath at h
  omega

/-- Dispatch the binary level query to a bounded descent whenever the address is
outside the parent input wires. Large levels do not expand the circuit. -/
theorem computableInPolyTime_eccRecursiveNodeArgs_of_bounded (D : StrongRecursiveData)
    {bounded : ℕ × ℕ → EccNodeArguments}
    (hb : ComputableInPolyTime bounded (encPair encNat encNat) eccNodeArgumentsEncoding)
    (he : ∀ p, ¬ eccRecursiveQueryFastPath p → bounded p = eccRecursiveNodeArgs D p) :
    ComputableInPolyTime (eccRecursiveNodeArgs D) (encPair encNat encNat)
      eccNodeArgumentsEncoding := by
  let E := encPair encNat encNat
  have fk := ComputableInPolyTime.fst encNat encNat
  have fv := ComputableInPolyTime.snd encNat encNat
  have hpos := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) fk
  have hsize := computableInPolyTime_eccCoreAddressSize.comp fv
  have hshort := ComputableInPolyTime.binary_lt' fk hsize
  have hempty : ComputableInPolyTime (fun _ : ℕ × ℕ => ([] : List ℕ)) E (encList encNat) :=
    ComputableInPolyTime.const []
  have hs := (ComputableInDegree.optionSome (enc₁ := encNat) (enc := encOption encNat)).computableInPolyTime
  have hd := hs.comp fv
  have hfast : ComputableInPolyTime (fun p : ℕ × ℕ => (some p.2, [])) E
      eccNodeArgumentsEncoding := hd.prod hempty
  have hm := hpos.ite (hshort.ite hb hfast) hb
  refine hm.of_enc_eq (g := eccRecursiveNodeArgs D) (encD := eccNodeArgumentsEncoding) fun p => ?_
  by_cases hp : 0 < p.1
  · by_cases hs : p.1 < p.2.size
    · rw [he p (by unfold eccRecursiveQueryFastPath; omega)]
      simp [hp, hs, Function.comp_apply]
    · rw [eccRecursiveNodeArgs_of_largeLevel D hp (by omega)]
      simp [hp, hs, Function.comp_apply]
  · rw [he p (by unfold eccRecursiveQueryFastPath; omega)]
    simp [hp]

end PCP.BGHSV05
