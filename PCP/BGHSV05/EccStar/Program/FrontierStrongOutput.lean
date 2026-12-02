import PCP.BGHSV05.EccStar.Program.FrontierStrongMetadata

/-! Random access to the check and padding outputs of the strong reduction layers. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman Codes.Spielman.SharedBinaryEncoderCircuit

theorem parallelFixedOutput_outputAddress_uniform
    {inputs checks right : ℕ} (C : Fin right → SharedBinaryEncoderCircuit inputs checks)
    (N : ℕ) (hN : ∀ v, (C v).nNodes = N) (v : Fin right) (q : Fin checks) :
    ((parallelFixedOutput C).outputs (parallelFixedOutputIndex v q)).val =
      inputs + v.val * N + ((C v).outputs q).val := by
  induction right with
  | zero => exact Fin.elim0 v
  | succ right ih =>
    rw [parallelFixedOutput, castOutputs_outputAddress]
    let X := parallelFixedOutput (fun w => C w.castSucc)
    let Y := C (Fin.last right)
    refine Fin.lastCases ?_ (fun w => ?_) v
    · have hidx : Fin.cast (Nat.mul_succ checks right)
        (parallelFixedOutputIndex (Fin.last right) q) = Fin.natAdd (checks * right) q :=
        Fin.ext rfl
      rw [hidx]
      change ((Fin.append (fun u => leftNode (right := Y.nNodes) (X.outputs u))
        (fun u => rightNode (left := X.nNodes) (Y.outputs u))) (Fin.natAdd (checks * right) q)).val = _
      rw [Fin.append_right, rightNode_val]
      have hX : X.nNodes = inputs + right * N :=
        parallelFixedOutput_nNodes_uniform _ _ (fun i => hN i.castSucc)
      rw [hX]
      rfl
    · have hidx : Fin.cast (Nat.mul_succ checks right)
        (parallelFixedOutputIndex w.castSucc q) =
          Fin.castAdd checks (parallelFixedOutputIndex w q) := Fin.ext rfl
      rw [hidx]
      change ((Fin.append (fun u => leftNode (right := Y.nNodes) (X.outputs u))
        (fun u => rightNode (left := X.nNodes) (Y.outputs u)))
          (Fin.castAdd checks (parallelFixedOutputIndex w q))).val = _
      rw [Fin.append_left, leftNode_val]
      exact ih (fun u => C u.castSucc) (fun u => hN u.castSucc) w

theorem tannerCheckCircuit_outputAddress {edges vertices degree checks : ℕ}
    (G : OrderedTannerGraph (Fin edges) (Fin vertices) degree)
    (C : SharedBinaryEncoderCircuit degree checks) (v : Fin vertices) (q : Fin checks) :
    ((tannerCheckCircuit G C).outputs (parallelFixedOutputIndex v q)).val =
      2 * edges + v.val * (edges + C.nNodes) + (C.outputs q).val := by
  have hn (v : Fin vertices) : (tannerNeighborhoodCircuit G C v).nNodes = edges + C.nNodes := rfl
  rw [tannerCheckCircuit, parallelFixedOutput_outputAddress_uniform _ _ hn]
  change edges + v.val * (edges + C.nNodes) + (edges + (C.outputs q).val) = _
  omega

def circuitOutputTable {a b : ℕ} (C : SharedBinaryEncoderCircuit a b) : List ℕ :=
  List.ofFn fun i : Fin b => (C.outputs i).val

theorem circuitOutputTable_getD {a b : ℕ} (C : SharedBinaryEncoderCircuit a b) (i : Fin b) :
    (circuitOutputTable C).getD i.val 0 = (C.outputs i).val := by
  rw [List.getD_eq_getElem _ _ (by simp [circuitOutputTable])]
  simp [circuitOutputTable]

abbrev PaddedLayerOutputInput := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev paddedLayerOutputInputEncoding : PaddedLayerOutputInput ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat)))

def paddedLayerOutputAddress (checks localNodes : ℕ) (localOutputs : List ℕ)
    (p : PaddedLayerOutputInput) : ℕ :=
  let (m, k, edges, vertices, i) := p
  let zeroNodes := eccZeroNodeCount (m, edges)
  if i < checks * vertices then
    zeroNodes + 2 * edges + (i / checks) * (edges + localNodes) + localOutputs.getD (i % checks) 0
  else if i < k then
    zeroNodes + (edges + vertices * (edges + localNodes)) + 2 * m +
      (i - checks * vertices) * (m + 1)
  else 0

theorem paddedGraphTannerCheckCircuit_outputAddress
    {edges vertices degree checks m k : ℕ}
    (G : OrderedTannerGraph (Fin edges) (Fin vertices) degree)
    (C : SharedBinaryEncoderCircuit degree checks)
    (hIn : m ≤ edges) (hOut : checks * vertices ≤ k) (i : Fin k) :
    ((paddedGraphTannerCheckCircuit G hIn hOut C).outputs i).val =
      paddedLayerOutputAddress checks C.nNodes (circuitOutputTable C)
        (m, k, edges, vertices, i.val) := by
  let Z := zeroExtendCircuit hIn
  let T := tannerCheckCircuit G C
  let U := Z.compose T
  let F := constFalseVector m (k - checks * vertices)
  rw [paddedGraphTannerCheckCircuit, castOutputs_outputAddress]
  change ((U.parallel F).outputs (Fin.cast (Nat.add_sub_of_le hOut).symm i)).val = _
  by_cases hi : i.val < checks * vertices
  · let j : Fin (checks * vertices) := ⟨i.val, hi⟩
    have he : Fin.cast (Nat.add_sub_of_le hOut).symm i =
        Fin.castAdd (k - checks * vertices) j := Fin.ext rfl
    rw [he]
    change ((Fin.append (fun u => leftNode (right := F.nNodes) (U.outputs u))
      (fun u => rightNode (left := U.nNodes) (F.outputs u))) (Fin.castAdd _ j)).val = _
    rw [Fin.append_left, leftNode_val]
    have hchecks : 0 < checks := by
      by_contra h
      have hz : checks = 0 := by omega
      simp [hz] at hi
    let v : Fin vertices := ⟨i.val / checks,
      (Nat.div_lt_iff_lt_mul hchecks).mpr (by simpa [Nat.mul_comm] using hi)⟩
    let q : Fin checks := ⟨i.val % checks, Nat.mod_lt _ hchecks⟩
    have hj : j = parallelFixedOutputIndex v q := by
      apply Fin.ext
      change i.val = checks * (i.val / checks) + i.val % checks
      exact (Nat.div_add_mod _ _).symm
    have hU : (U.outputs j).val = Z.nNodes + (T.outputs j).val := rfl
    rw [hU, hj, tannerCheckCircuit_outputAddress, zeroExtendCircuit_nNodes_exact]
    simp only [paddedLayerOutputAddress, ite_eq_left hi]
    change _ = _ + (circuitOutputTable C).getD q.val 0
    rw [circuitOutputTable_getD]
    dsimp [v]
    omega
  · let j : Fin (k - checks * vertices) := ⟨i.val - checks * vertices, by have := i.isLt; omega⟩
    have he : Fin.cast (Nat.add_sub_of_le hOut).symm i =
        Fin.natAdd (checks * vertices) j := Fin.ext (by dsimp [j]; omega)
    rw [he]
    change ((Fin.append (fun u => leftNode (right := F.nNodes) (U.outputs u))
      (fun u => rightNode (left := U.nNodes) (F.outputs u))) (Fin.natAdd _ j)).val = _
    rw [Fin.append_right, rightNode_val, constFalseVector_outputAddress]
    have hU : U.nNodes = Z.nNodes + T.nNodes := compose_nNodes _ _
    rw [hU, zeroExtendCircuit_nNodes_exact, tannerCheckCircuit_nNodes_uniform]
    simp only [paddedLayerOutputAddress, ite_eq_right hi, ite_eq_left i.isLt]
    dsimp [j]
    omega

theorem computableInPolyTime_paddedLayerOutputAddress (checks localNodes : ℕ)
    (localOutputs : List ℕ) :
    ComputableInPolyTime (paddedLayerOutputAddress checks localNodes localOutputs)
      paddedLayerOutputInputEncoding encNat := by
  let U := encPair encNat (encPair encNat encNat)
  let V := encPair encNat U
  open ComputableInPolyTime in
  have hM := fst encNat V
  have hrest := ComputableInPolyTime.snd encNat V
  have hK := hrest.fst'
  have hE := hrest.snd'.fst'
  have hV := hrest.snd'.snd'.fst'
  have hi := hrest.snd'.snd'.snd'
  have hz := computableInPolyTime_eccZeroNodeCount.comp (hM.prod hE)
  open ComputableInPolyTime in
  have hcount := binary_mul.comp ((const checks).prod hV)
  open ComputableInPolyTime in
  have hblock := binary_add' hE (const localNodes)
  open ComputableInPolyTime in
  have hleft := binary_add'
    (binary_add' (binary_add' hz (binary_mul.comp ((const 2).prod hE)))
      (binary_mul.comp ((binary_div' hi (const checks)).prod hblock)))
    ((computableInPolyTime_fixedListGetD encNat localOutputs 0).comp (binary_mod' hi (const checks)))
  open ComputableInPolyTime in
  have hright := binary_add'
    (binary_add' (binary_add' hz (binary_add' hE (binary_mul.comp (hV.prod hblock))))
      (binary_mul.comp ((const 2).prod hM)))
    (binary_mul.comp ((binary_sub' hi hcount).prod (binary_add' hM (const 1))))
  open ComputableInPolyTime in
  have h := (binary_lt' hi hcount).ite hleft ((binary_lt' hi hK).ite hright (const 0))
  exact h.of_enc_eq (g := paddedLayerOutputAddress checks localNodes localOutputs) fun p => by
    rcases p with ⟨m, k, edges, vertices, i⟩
    simp [paddedLayerOutputAddress, Function.comp_apply]

noncomputable def strongLayerOutputAddress (F : StrongPaddedLayerSupply) (p : EccZeroAddress) : ℕ :=
  let m := firstStrongLayerLevel p.1
  paddedLayerOutputAddress F.q F.circuit.nNodes (circuitOutputTable F.circuit)
    (p.1, p.2.1, strongExpanderEdgeCount m, strongExpanderVertexCount m, p.2.2)

theorem computableInPolyTime_strongLayerOutputAddress (F : StrongPaddedLayerSupply) :
    ComputableInPolyTime (strongLayerOutputAddress F) eccZeroAddressEncoding encNat := by
  have hM := ComputableInPolyTime.fst encNat (encPair encNat encNat)
  have hki := ComputableInPolyTime.snd encNat (encPair encNat encNat)
  have hm := computableInPolyTime_firstStrongLayerLevel.comp hM
  have hE := computableInPolyTime_strongExpanderEdgeCount.comp hm
  have hV := computableInPolyTime_strongExpanderVertexCount.comp hm
  exact (computableInPolyTime_paddedLayerOutputAddress F.q F.circuit.nNodes
    (circuitOutputTable F.circuit)).comp (hM.prod (hki.fst'.prod (hE.prod (hV.prod hki.snd'))))

theorem explicitStrongPaddedLayer_outputAddress (F : StrongPaddedLayerSupply)
    {M K : ℕ} (hM : F.threshold ≤ M) (hK : 2 * K = M) (i : Fin K) :
    strongLayerOutputAddress F (M, K, i.val) =
      (((explicitStrongPaddedLayer F hM hK).encoderCircuit).outputs i).val := by
  let L := explicitStrongPaddedLayer F hM hK
  change _ = ((paddedGraphTannerCheckCircuit L.tannerGraph L.message_le L.check_le F.circuit).outputs i).val
  rw [paddedGraphTannerCheckCircuit_outputAddress]
  unfold strongLayerOutputAddress
  rw [firstStrongLayerLevel_eq F hM hK]
  have he : Fintype.card L.graph.E = strongExpanderEdgeCount (strongPaddedLayerIndex F hM hK) :=
    strongPaddedLayerGraph_edgeCard F _ (strongPaddedLayerIndex_spec F hM hK).1
  rw [he]
  rfl

noncomputable def strongRecursiveOutputInput (F : StrongPaddedLayerSupply) (p : ℕ × ℕ) :
    RecursiveOutputLayout × ℕ :=
  let D := strongRecursiveDataOfSupply F
  let k := p.1 - 1
  ((messageLength D.n₀ k, messageLength D.n₀ p.1, blockLength D.n₀ k,
    eccReductionANodeCount D k, eccRecursiveNodeCount D k), p.2)

noncomputable def strongRecursiveFinalOutput (F : StrongPaddedLayerSupply)
    (p : RecursiveOutputLayout × ℕ) : ℕ :=
  strongLayerOutputAddress F (p.1.2.2.1, p.1.2.1, p.2)

noncomputable def strongRecursiveOutputAddress (F : StrongPaddedLayerSupply) (p : ℕ × ℕ) : ℕ :=
  if p.1 = 0 then (circuitOutputTable (strongRecursiveDataOfSupply F).base).getD p.2 0
  else recursiveOutputAddress (strongRecursiveFinalOutput F) (strongRecursiveOutputInput F p)

theorem computableInPolyTime_strongRecursiveOutputInput (F : StrongPaddedLayerSupply) :
    ComputableInPolyTime (strongRecursiveOutputInput F)
      (encPair encUnary encNat) recursiveOutputInputEncoding := by
  let D := strongRecursiveDataOfSupply F
  have hk := ComputableInPolyTime.fst encUnary encNat
  have hi := ComputableInPolyTime.snd encUnary encNat
  have hp := (ComputableInO.unaryPred'.computableInPolyTime .self .self).comp hk
  have hm := computableInPolyTime_messageLength_unary D.n₀
  have hl := hm.comp hp
  have hb := ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 4).prod hl)
  have ha := computableInPolyTime_eccReductionANodeCount_supply F
  have hc := computableInPolyTime_eccReductionCNodeCount_supply F
  have hn := (computableInPolyTime_eccRecursiveNodeCount D ha hc).comp hp
  have h := (hl.prod ((hm.comp hk).prod (hb.prod ((ha.comp hp).prod hn)))).prod hi
  exact h.of_enc_eq (g := strongRecursiveOutputInput F) fun p => by
    simp [strongRecursiveOutputInput, spielman_blockLength_eq_four_message, Function.comp_apply, D]

theorem computableInPolyTime_strongRecursiveFinalOutput (F : StrongPaddedLayerSupply) :
    ComputableInPolyTime (strongRecursiveFinalOutput F) recursiveOutputInputEncoding encNat := by
  have h := ComputableInPolyTime.fst recursiveOutputLayoutEncoding encNat
  have hi := ComputableInPolyTime.snd recursiveOutputLayoutEncoding encNat
  exact (computableInPolyTime_strongLayerOutputAddress F).comp
    (h.snd'.snd'.fst'.prod (h.snd'.fst'.prod hi))

theorem computableInPolyTime_strongRecursiveOutputAddress (F : StrongPaddedLayerSupply) :
    ComputableInPolyTime (strongRecursiveOutputAddress F) (encPair encUnary encNat) encNat := by
  let D := strongRecursiveDataOfSupply F
  have hbase := (computableInPolyTime_fixedListGetD encNat (circuitOutputTable D.base) 0).comp
    (ComputableInPolyTime.snd encUnary encNat)
  have hsucc := (computableInPolyTime_recursiveOutputAddress
    (computableInPolyTime_strongRecursiveFinalOutput F)).comp
    (computableInPolyTime_strongRecursiveOutputInput F)
  have hn := ComputableInPolyTime.unary_le' (ComputableInPolyTime.fst encUnary encNat)
    (ComputableInPolyTime.const 0)
  refine (hn.ite hbase hsucc).of_enc_eq (g := strongRecursiveOutputAddress F) fun p => ?_
  simp [strongRecursiveOutputAddress, D, Function.comp_apply]

theorem strongRecursiveOutputAddress_eq (F : StrongPaddedLayerSupply) (k i : ℕ) :
    let D := strongRecursiveDataOfSupply F
    strongRecursiveOutputAddress F (k, i) =
      (circuitOutputTable (recursiveCircuit D.encoderData k)).getD i 0 := by
  intro D
  cases k with
  | zero => rfl
  | succ k =>
    let m := messageLength D.n₀ k
    let m' := messageLength D.n₀ (k + 1)
    let block := blockLength D.n₀ k
    let A := (D.encoderData.reductionA k).circuit
    let L := recursiveCircuit D.encoderData k
    let C := (D.encoderData.reductionC k).circuit
    have hm : F.threshold ≤ block := by
      unfold block
      rw [blockLength_eq_messageLength_succ_succ]
      exact strongSupply_threshold_le_message F (k + 2)
    have hk : 2 * m' = block := by
      unfold m' block
      rw [blockLength_eq_messageLength_succ_succ]
      exact (messageLength_succ D.n₀ (k + 1)).symm
    have hC : C = (explicitStrongPaddedLayer F hm hk).encoderCircuit := rfl
    have hb : blockLength D.n₀ (k + 1) = (m' + block) + m' := blockLength_succ D.n₀ k
    have hW (p : RecursiveOutputLayout × ℕ)
        (hp : p.1 = (m, m', block, A.nNodes, L.nNodes)) :
        strongRecursiveFinalOutput F p =
          if h : p.2 < m' then (C.outputs ⟨p.2, h⟩).val else 0 := by
      rcases p with ⟨p, i⟩
      change p = _ at hp
      subst p
      by_cases hi : i < m'
      · rw [dite_eq_left hi, hC]
        exact explicitStrongPaddedLayer_outputAddress F hm hk ⟨i, hi⟩
      · rw [dite_eq_right hi]
        have hn : ¬ i < F.q * strongExpanderVertexCount (firstStrongLayerLevel block) := by
          have hfit := (strongPaddedLayerIndex_spec F hm hk).2.2
          rw [← firstStrongLayerLevel_eq F hm hk] at hfit
          exact fun h => hi (h.trans_le hfit)
        simp [strongRecursiveFinalOutput, strongLayerOutputAddress, paddedLayerOutputAddress, hi, hn]
    by_cases hi : i < blockLength D.n₀ (k + 1)
    · let j : Fin (blockLength D.n₀ (k + 1)) := ⟨i, hi⟩
      have hj : i = j.val := rfl
      rw [hj, circuitOutputTable_getD, recursiveCircuit, castOutputs_outputAddress]
      have h := recursiveStep_outputAddress_exact A L C (Fin.cast hb j)
      have he : strongRecursiveOutputAddress F (k + 1, j.val) =
          recursiveOutputAddress (strongRecursiveFinalOutput F) ((m, m', block, A.nNodes, L.nNodes), j.val) := by
        simp only [strongRecursiveOutputAddress, Nat.succ_ne_zero, ite_false]
        rfl
      rw [he]
      change _ = ((recursiveStep A L C).outputs (Fin.cast hb j)).val
      rw [← h]
      change recursiveOutputAddress (strongRecursiveFinalOutput F)
          ((m, m', block, A.nNodes, L.nNodes), j.val) =
        recursiveOutputAddress (fun p => if h : p.2 < m' then (C.outputs ⟨p.2, h⟩).val else 0)
          ((m, m', block, A.nNodes, L.nNodes), j.val)
      simp only [recursiveOutputAddress]
      by_cases h₁ : j.val < m' + block
      · simp only [ite_eq_left h₁]
      · by_cases h₂ : j.val < m' + block + m'
        · simp only [ite_eq_right h₁, ite_eq_left h₂]
          exact congrArg (_ + ·) (hW ((m, m', block, A.nNodes, L.nNodes),
            j.val - (m' + block)) rfl)
        · simp only [ite_eq_right h₁, ite_eq_right h₂]
    · have hleft : ¬ i < m' + block := by omega
      simp only [strongRecursiveOutputAddress, Nat.succ_ne_zero, ite_false]
      change recursiveOutputAddress (strongRecursiveFinalOutput F)
        ((m, m', block, A.nNodes, L.nNodes), i) = _
      simp only [recursiveOutputAddress, ite_eq_right hleft, ← hb, ite_eq_right hi]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
      · rfl
      · simpa [circuitOutputTable] using Nat.le_of_not_gt hi

end PCP.BGHSV05
