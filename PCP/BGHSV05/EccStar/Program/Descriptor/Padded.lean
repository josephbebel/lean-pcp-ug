import PCP.BGHSV05.EccStar.Program.Descriptor.Tanner

/-! Native gate descriptors for zero padding and the padded Tanner encoder. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman Codes.Spielman.SharedBinaryEncoderCircuit EccStarProgramMachine

def falseVectorDescriptor (p : EccZeroAddress) : EccNodeDescriptor :=
  let (m, copies, v) := p
  if v < m then (5, some v, [])
  else if v < m + copies * (m + 1) then
    let i := (v - m) % (m + 1)
    if i < m then (5, some i, []) else (0, none, [])
  else (0, none, [])

theorem computableInPolyTime_falseVectorDescriptor :
    ComputableInPolyTime falseVectorDescriptor eccZeroAddressEncoding eccNodeDescriptorEncoding := by
  let E := eccZeroAddressEncoding
  let H := encPair encNat encNat
  open ComputableInPolyTime in
  have hm := fst encNat H
  have hc := (ComputableInPolyTime.snd encNat H).fst'
  have hv := (ComputableInPolyTime.snd encNat H).snd'
  open ComputableInPolyTime in
  have hstride := binary_add' hm (const 1)
  open ComputableInPolyTime in
  have hn := binary_add' hm (binary_mul.comp (hc.prod hstride))
  have hr := ComputableInPolyTime.binary_mod' (ComputableInPolyTime.binary_sub' hv hm) hstride
  have hsome : ComputableInDegree (fun n : ℕ => some n) encNat (encOption encNat) 1 1 :=
    ComputableInDegree.optionSome
  have hnil := ComputableInPolyTime.const (encIn := E) (encOut := encList encNat) ([] : List ℕ)
  have hnone := ComputableInPolyTime.const (encIn := E) (encOut := eccNodeDescriptorEncoding)
    ((0, none, []) : EccNodeDescriptor)
  open ComputableInPolyTime in
  have h := (binary_lt' hv hm).ite ((const (encOut := encNat) 5).prod ((hsome.computableInPolyTime.comp hv).prod hnil))
    ((binary_lt' hv hn).ite
      ((binary_lt' hr hm).ite ((const (encOut := encNat) 5).prod ((hsome.computableInPolyTime.comp hr).prod hnil)) hnone) hnone)
  exact h.of_enc_eq (g := falseVectorDescriptor) fun p => by
    rcases p with ⟨m, c, v⟩
    simp [falseVectorDescriptor, Function.comp_apply]

theorem constFalseSharedCircuit_descriptor (m v : ℕ) :
    circuitNodeDescriptor (constFalseSharedCircuit m) v =
      if v < m then (5, some v, []) else (0, none, []) := by
  by_cases hv : v < m
  · let j : Fin m := ⟨v, hv⟩
    let q : Fin (constFalseSharedCircuit m).nNodes := j.castSucc
    have hh := circuitNodeDescriptor_eq_at (constFalseSharedCircuit m) q
    change circuitNodeDescriptor (constFalseSharedCircuit m) v = _ at hh
    rw [hh]
    have hnode : (constFalseSharedCircuit m).node q = SharedNode.var j := by
      change Fin.lastCases (motive := fun _ => SharedNode m (m + 1)) (SharedNode.const false)
        (fun i : Fin m => SharedNode.var i) j.castSucc = _
      simp only [Fin.lastCases_castSucc]
      rfl
    unfold circuitNodeDescriptorAt circuitNodeArgumentsAt
    rw [natNodeArgs_val _ q]
    simp [nodeArgList, eccNodeTag, hnode, j, hv]
  · by_cases he : v = m
    · subst v
      let q : Fin (constFalseSharedCircuit m).nNodes := Fin.last m
      have hh := circuitNodeDescriptor_eq_at (constFalseSharedCircuit m) q
      change circuitNodeDescriptor (constFalseSharedCircuit m) m = _ at hh
      rw [hh]
      have hnode : (constFalseSharedCircuit m).node q = SharedNode.const false := by
        change Fin.lastCases (motive := fun _ => SharedNode m (m + 1)) (SharedNode.const false)
          (fun i : Fin m => SharedNode.var i) (Fin.last m) = _
        simp only [Fin.lastCases_last]
        rfl
      unfold circuitNodeDescriptorAt circuitNodeArgumentsAt
      rw [natNodeArgs_val _ q]
      simp [nodeArgList, eccNodeTag, hnode]
    · have hb : (constFalseSharedCircuit m).nNodes ≤ v := by
        change m + 1 ≤ v
        omega
      rw [circuitNodeDescriptor_eq_default _ hb, ite_eq_right hv]

theorem falseVectorDescriptor_eq (m copies v : ℕ) :
    falseVectorDescriptor (m, copies, v) = circuitNodeDescriptor (constFalseVector m copies) v := by
  induction copies generalizing v with
  | zero =>
    rw [constFalseVector, ← wireDescriptor_eq (Fin.elim0 : Fin 0 → Fin m) (fun _ : Unit => m) () rfl]
    by_cases hv : v < m <;> simp [wireDescriptor, wireArgs, falseVectorDescriptor, hv]
  | succ copies ih =>
    rw [constFalseVector, ← parallelDescriptorLookup_eq, constFalseVector_nNodes_exact]
    by_cases hv : v < m + copies * (m + 1)
    · simp only [parallelDescriptorLookup, circuitBlockLookup, ite_eq_left hv, ← ih]
      by_cases hm : v < m
      · simp [falseVectorDescriptor, hm]
      · have hs : v < m + (copies + 1) * (m + 1) := by
          rw [Nat.add_mul]
          omega
        simp [falseVectorDescriptor, hm, hv, hs]
    · have hm : ¬ v < m := by omega
      simp only [parallelDescriptorLookup, circuitBlockLookup, ite_eq_right hv, constFalseSharedCircuit_descriptor]
      let j := v - (m + copies * (m + 1))
      have hj : v = m + copies * (m + 1) + j := by dsimp [j]; omega
      have hmod : (v - m) % (m + 1) = j % (m + 1) := by
        have h : v - m = copies * (m + 1) + j := by omega
        rw [h, Nat.add_comm, Nat.add_mul_mod_self_right]
      by_cases hsmall : j < m
      · have hlim : v < m + (copies + 1) * (m + 1) := by rw [Nat.add_mul]; omega
        have hre : (v - m) % (m + 1) = j := hmod.trans (Nat.mod_eq_of_lt (by omega))
        simp [falseVectorDescriptor, hm, hlim, hre, j, hsmall, shiftNodeDescriptor, shiftNodeArguments]
      · by_cases hlast : j = m
        · have he : (v - m) % (m + 1) = m := by rw [hmod, hlast, Nat.mod_eq_of_lt (by omega)]
          have hj' : ¬ v - (m + copies * (m + 1)) < m := hsmall
          simp [falseVectorDescriptor, hm, he, hj', shiftNodeDescriptor, shiftNodeArguments]
        · have hb : ¬ v < m + (copies + 1) * (m + 1) := by rw [Nat.add_mul]; omega
          have hj' : ¬ v - (m + copies * (m + 1)) < m := hsmall
          simp [falseVectorDescriptor, hm, hb, hj', shiftNodeDescriptor, shiftNodeArguments]

def zeroExtensionDescriptor (p : EccZeroAddress) : EccNodeDescriptor :=
  let (m, edges, v) := p
  if v < m then (5, some v, [])
  else falseVectorDescriptor (m, edges - m, v - m)

theorem computableInPolyTime_zeroExtensionDescriptor :
    ComputableInPolyTime zeroExtensionDescriptor eccZeroAddressEncoding eccNodeDescriptorEncoding := by
  let E := eccZeroAddressEncoding
  have hm := ComputableInPolyTime.fst encNat (encPair encNat encNat)
  have hrest := ComputableInPolyTime.snd encNat (encPair encNat encNat)
  have he := hrest.fst'
  have hv := hrest.snd'
  have hvar : ComputableInDegree (fun n : ℕ => some n) encNat (encOption encNat) 1 1 :=
    ComputableInDegree.optionSome
  have hy := (ComputableInPolyTime.const (encOut := encNat) 5).prod
    ((hvar.computableInPolyTime.comp hv).prod
      (ComputableInPolyTime.const (encIn := E) (encOut := encList encNat) []))
  open ComputableInPolyTime in
  have hp := computableInPolyTime_falseVectorDescriptor.comp
    (hm.prod ((binary_sub' he hm).prod (binary_sub' hv hm)))
  refine ((ComputableInPolyTime.binary_lt' hv hm).ite hy hp).of_enc_eq
    (g := zeroExtensionDescriptor) fun p => ?_
  rcases p with ⟨m, edges, v⟩
  simp [zeroExtensionDescriptor, Function.comp_apply]

theorem zeroExtensionDescriptor_eq {m edges : ℕ} (h : m ≤ edges) (v : ℕ) :
    zeroExtensionDescriptor (m, edges, v) = circuitNodeDescriptor (zeroExtendCircuit h) v := by
  rw [zeroExtendCircuit, circuitNodeDescriptor_castOutputs, ← parallelDescriptorLookup_eq]
  by_cases hv : v < m
  · simp only [parallelDescriptorLookup, circuitBlockLookup, wireCircuit_nNodes, hv, ite_true, zeroExtensionDescriptor]
    simpa [wireDescriptor, wireArgs, hv] using wireDescriptor_eq (fun i : Fin m => i) (fun _ : Unit => m) () rfl v
  · simp only [parallelDescriptorLookup, circuitBlockLookup, wireCircuit_nNodes, hv, ite_false, zeroExtensionDescriptor,
      ← falseVectorDescriptor_eq]
    simp only [falseVectorDescriptor]
    split_ifs <;> rfl

def paddedLayerDescriptor {degree checks : ℕ} (C : SharedBinaryEncoderCircuit degree checks)
    (neighbor : TannerNodeLookup PaddedLayerLayout) (p : PaddedLayerLayout × ℕ) :
    EccNodeDescriptor :=
  let zeroCount := fun g : PaddedLayerLayout => eccZeroNodeCount (g.1, g.2.2.1)
  let tannerCount := fun g : PaddedLayerLayout =>
    g.2.2.1 + g.2.2.2 * (g.2.2.1 + C.nNodes)
  let core := composeDescriptorLookup zeroCount
    (fun r => zeroExtensionDescriptor (r.1.1, r.1.2.2.1, r.2))
    (tannerDescriptor C (fun g => g.2.2.1) (fun g => g.2.2.2) neighbor)
    (fun r => eccZeroOutputAddress (r.1.1, r.1.2.2.1, r.2))
  parallelDescriptorLookup (fun g => zeroCount g + tannerCount g) core
    (fun r => falseVectorDescriptor (r.1.1, r.1.2.1 - checks * r.1.2.2.2, r.2)) p

theorem computableInPolyTime_paddedLayerDescriptor {degree checks : ℕ}
    (C : SharedBinaryEncoderCircuit degree checks) {neighbor : TannerNodeLookup PaddedLayerLayout}
    (hn : ComputableInPolyTime neighbor paddedLayerNeighborEncoding encNat) :
    ComputableInPolyTime (paddedLayerDescriptor C neighbor) paddedLayerArgsEncoding
      eccNodeDescriptorEncoding := by
  let H := encPair encNat (encPair encNat encNat)
  let E := paddedLayerLayoutEncoding
  have hm := ComputableInPolyTime.fst encNat H
  have hr := ComputableInPolyTime.snd encNat H
  have hk := hr.fst'
  have he := hr.snd'.fst'
  have hV := hr.snd'.snd'
  have hG := ComputableInPolyTime.fst E encNat
  have hi := ComputableInPolyTime.snd E encNat
  have hzero := computableInPolyTime_eccZeroNodeCount.comp (hm.prod he)
  open ComputableInPolyTime in
  have hcore := binary_add' hzero
    (binary_add' he (binary_mul.comp (hV.prod (binary_add' he (const C.nNodes)))))
  have hinput := (hm.comp hG).prod ((he.comp hG).prod hi)
  have hZ := computableInPolyTime_zeroExtensionDescriptor.comp hinput
  have hZout := computableInPolyTime_eccZeroOutputAddress.comp hinput
  have hT := computableInPolyTime_tannerDescriptor C he hV hn
  have hC := computableInPolyTime_composeDescriptorLookup hzero hZ hT hZout
  open ComputableInPolyTime in
  have hpad := binary_sub' hk (binary_mul.comp ((const checks).prod hV))
  have hF := computableInPolyTime_falseVectorDescriptor.comp ((hm.comp hG).prod ((hpad.comp hG).prod hi))
  exact computableInPolyTime_parallelDescriptorLookup hcore hC hF

theorem paddedLayerDescriptor_eq {edges vertices degree checks m k : ℕ}
    (G : OrderedTannerGraph (Fin edges) (Fin vertices) degree)
    (C : SharedBinaryEncoderCircuit degree checks)
    (hIn : m ≤ edges) (hOut : checks * vertices ≤ k)
    (neighbor : TannerNodeLookup PaddedLayerLayout)
    (hn : ∀ (v : Fin vertices) j, neighbor (((m, k, edges, vertices), v.val), j) =
      if h : j < degree then (G.neighborhood v ⟨j, h⟩).val else 0) (i : ℕ) :
    paddedLayerDescriptor C neighbor ((m, k, edges, vertices), i) =
      circuitNodeDescriptor (paddedGraphTannerCheckCircuit G hIn hOut C) i := by
  let Z := zeroExtendCircuit hIn
  let T := tannerCheckCircuit G C
  let F := constFalseVector m (k - checks * vertices)
  let s : PaddedLayerLayout := (m, k, edges, vertices)
  rw [paddedGraphTannerCheckCircuit, circuitNodeDescriptor_castOutputs]
  unfold paddedLayerDescriptor
  apply parallelDescriptorLookup_refines (Z.compose T) F s _ _ _ i
  · change eccZeroNodeCount (m, edges) + (edges + vertices * (edges + C.nNodes)) = (Z.compose T).nNodes
    rw [compose_nNodes]
    unfold Z T
    rw [zeroExtendCircuit_nNodes_exact, tannerCheckCircuit_nNodes_uniform]
  · intro j
    apply composeDescriptorLookup_refines Z T s
      (zeroExtendCircuit_nNodes_exact hIn).symm (zeroExtensionDescriptor_eq hIn) _ _ j
    · exact tannerDescriptor_eq G C _ _ neighbor s rfl rfl hn
    · intro v
      by_cases hv : v < edges
      · let u : Fin edges := ⟨v, hv⟩
        change eccZeroOutputAddress (m, edges, u.val) = (circuitOutputTable Z).getD u.val 0
        rw [circuitOutputTable_getD, eccZeroOutputAddress_eq hIn]
      · have hm : ¬ v < m := by omega
        rw [circuitOutputTable_getD_default _ (Nat.le_of_not_gt hv)]
        simp [eccZeroOutputAddress, s, hv, hm]
  · exact falseVectorDescriptor_eq m (k - checks * vertices)

noncomputable def strongLayerDescriptor (F : StrongPaddedLayerSupply)
    (neighbor : TannerNodeLookup ℕ) (p : EccZeroAddress) : EccNodeDescriptor :=
  let m := firstStrongLayerLevel p.1
  paddedLayerDescriptor F.circuit (fun r => neighbor ((firstStrongLayerLevel r.1.1.1, r.1.2), r.2))
    ((p.1, p.2.1, strongExpanderEdgeCount m, strongExpanderVertexCount m), p.2.2)

theorem computableInPolyTime_strongLayerDescriptor (F : StrongPaddedLayerSupply)
    {neighbor : TannerNodeLookup ℕ}
    (hn : ComputableInPolyTime neighbor strongTannerNeighborEncoding encNat) :
    ComputableInPolyTime (strongLayerDescriptor F neighbor) eccZeroAddressEncoding
      eccNodeDescriptorEncoding := by
  let H := encPair paddedLayerLayoutEncoding encNat
  have hg := ComputableInPolyTime.fst H encNat
  have hm := computableInPolyTime_firstStrongLayerLevel.comp hg.fst'.fst'
  have hn' := hn.comp ((hm.prod hg.snd').prod (ComputableInPolyTime.snd H encNat))
  have hargs := computableInPolyTime_paddedLayerDescriptor F.circuit hn'
  have hA := ComputableInPolyTime.fst encNat (encPair encNat encNat)
  have hki := ComputableInPolyTime.snd encNat (encPair encNat encNat)
  have hidx := computableInPolyTime_firstStrongLayerLevel.comp hA
  have he := computableInPolyTime_strongExpanderEdgeCount.comp hidx
  have hV := computableInPolyTime_strongExpanderVertexCount.comp hidx
  exact hargs.comp ((hA.prod (hki.fst'.prod (he.prod hV))).prod hki.snd')

theorem strongLayerDescriptor_refines (F : StrongPaddedLayerSupply)
    (neighbor : TannerNodeLookup ℕ) {M K : ℕ} (hM : F.threshold ≤ M) (hK : 2 * K = M)
    (hn : ∀ (v : Fin (explicitStrongPaddedLayer F hM hK).n) j,
      neighbor ((strongPaddedLayerIndex F hM hK, v.val), j) =
        if h : j < strongFiberDegree then
          ((explicitStrongPaddedLayer F hM hK).tannerGraph.neighborhood v ⟨j, h⟩).val
        else 0) (i : ℕ) :
    strongLayerDescriptor F neighbor (M, K, i) =
      circuitNodeDescriptor (explicitStrongPaddedLayer F hM hK).encoderCircuit i := by
  let m := strongPaddedLayerIndex F hM hK
  let L := explicitStrongPaddedLayer F hM hK
  have hidx : firstStrongLayerLevel M = m := firstStrongLayerLevel_eq F hM hK
  have he : Fintype.card L.graph.E = strongExpanderEdgeCount m :=
    strongPaddedLayerGraph_edgeCard F m (strongPaddedLayerIndex_spec F hM hK).1
  have hV : L.n = strongExpanderVertexCount m := rfl
  unfold strongLayerDescriptor
  change paddedLayerDescriptor F.circuit _ ((M, K,
    strongExpanderEdgeCount (firstStrongLayerLevel M),
    strongExpanderVertexCount (firstStrongLayerLevel M)), i) = circuitNodeDescriptor L.encoderCircuit i
  rw [hidx, ← he, ← hV, StrongPaddedLayer.encoderCircuit]
  apply paddedLayerDescriptor_eq L.tannerGraph F.circuit L.message_le L.check_le _ _ i
  intro v j
  change neighbor ((firstStrongLayerLevel M, v.val), j) = _
  rw [hidx]
  exact hn v j

end PCP.BGHSV05
