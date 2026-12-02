import PCP.BGHSV05.EccStar.Program.Descriptor.GateRecord

/-! The native renderer agrees with the circuit sweep on every live layer. -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM Codes.Spielman EccStarProgramMachine

def circuitPendingGate (C : SharedBinaryEncoderCircuit inputs outputs) (d v : ℕ) : PendingGate :=
  (v, natDepthRelax C d v, circuitNodeDescriptor C v)

def pendingGateFromDepth {σ : Type} (lookup : σ × ℕ → EccNodeDescriptor)
    (p : σ × DepthReduceRecord) : PendingGate :=
  (p.2.1, p.2.2, lookup (p.1, p.2.1))

theorem computableInPolyTime_pendingGateFromDepth {σ : Type} {enc : σ ↪ List Bool}
    {lookup : σ × ℕ → EccNodeDescriptor}
    (hlookup : ComputableInPolyTime lookup (encPair enc encNat) eccNodeDescriptorEncoding) :
    ComputableInPolyTime (pendingGateFromDepth lookup)
      (encPair enc depthRouteResultEncoding) pendingGateEncoding := by
  have hc := ComputableInPolyTime.fst enc depthRouteResultEncoding
  have hr := ComputableInPolyTime.snd enc depthRouteResultEncoding
  have hg := hlookup.comp (hc.prod hr.fst')
  exact hr.fst'.prod (hr.snd'.prod hg)

def pendingGatesFromDepth {σ : Type} (lookup : σ × ℕ → EccNodeDescriptor)
    (p : σ × List DepthReduceRecord) : List PendingGate :=
  p.2.map (fun e => pendingGateFromDepth lookup (p.1, e))

abbrev pendingDepthEncoding (enc : σ ↪ List Bool) :=
  encPair enc (encList depthRouteResultEncoding)

theorem computableInTimeAndSpace_pendingGatesFromDepth {σ : Type} {enc : σ ↪ List Bool}
    {lookup : σ × ℕ → EccNodeDescriptor}
    (hlookup : ComputableInPolyTime lookup (encPair enc encNat) eccNodeDescriptorEncoding) :
    ∃ c d : ℕ, ComputableInTimeAndSpace (pendingGatesFromDepth lookup)
      (pendingDepthEncoding enc) (encList pendingGateEncoding)
      (fun p => c * ((pendingDepthEncoding enc p).length +
        (p.2.length + 1) * (depthRoundRequestWidth enc p + 1) ^ d + 1))
      (fun p => c * ((depthRoundRequestWidth enc p + 1) ^ d + 1)) := by
  have hsingle : ComputableInDegree (fun g : PendingGate => [g]) pendingGateEncoding
      (encList pendingGateEncoding) 1 1 := .of_frame fun _ => by simp [encList_cons, encList_nil]
  have he := hsingle.computableInPolyTime.comp (computableInPolyTime_pendingGateFromDepth hlookup)
  exact ComputableInTimeAndSpace.streamFold_pair_list (encIn := pendingDepthEncoding enc)
    Prod.fst Prod.snd (fun _ => rfl) (ComputableInPolyTime.fst enc depthRouteResultEncoding) he
    (g := pendingGatesFromDepth lookup)
    (fun ⟨s, rows⟩ => by
      induction rows with
      | nil => rfl
      | cons r rows ih =>
        change encList pendingGateEncoding
            ([pendingGateFromDepth lookup (s, r)] ++ pendingGatesFromDepth lookup (s, rows)) = _
        rw [encList_append, ih]
        rfl)
    (lMax := depthRoundRequestWidth enc)
    (fun p j _ => by
      have hs : streamState p.1 (Prod.fst : σ × DepthReduceRecord → σ) p.2 j = p.1 := by
        unfold streamState
        induction p.2.take j with
        | nil => rfl
        | cons _ _ ih => exact ih
      rw [hs]
      exact Nat.le_add_right _ _)
    (fun _ _ hj => (le_listMax (f := fun e => (depthRouteResultEncoding e).length)
      (List.getElem_mem hj)).trans (Nat.le_add_left _ _))

theorem pendingGatesFromDepth_eq (C : SharedBinaryEncoderCircuit inputs outputs) (d : ℕ)
    (addresses : List ℕ) :
    (addresses.map (fun v => (v, natDepthRelax C d v))).map
      (fun e => pendingGateFromDepth (fun p : Unit × ℕ => circuitNodeDescriptor C p.2) ((), e)) =
      addresses.map (circuitPendingGate C d) := by
  rw [List.map_map]
  rfl

theorem circuitNodeDescriptor_args (C : SharedBinaryEncoderCircuit inputs outputs) (v : ℕ) :
    (circuitNodeDescriptor C v).2.2 = natNodeArgs C v := by
  unfold circuitNodeDescriptor natNodeArgs
  split <;> rename_i h
  · exact natNodeArgs_val C ⟨v, h⟩
  · rfl

theorem pendingGateLane_mem (C : SharedBinaryEncoderCircuit inputs outputs) {d v : ℕ}
    (hd : circuitDepth C ≤ d) (hp : 0 < d) (hv : v ∈ natSweepList C d)
    (second : Bool) (layer : ℕ) :
    pendingGateLane second layer (circuitPendingGate C d v) ∈ natSweepList C d := by
  unfold pendingGateLane
  split
  · exact hv
  · change ((circuitNodeDescriptor C v).2.2[second.toNat]?).getD v ∈ _
    rw [circuitNodeDescriptor_args]
    cases he : (natNodeArgs C v)[second.toNat]? with
    | none => exact hv
    | some a =>
      exact natSweepList_args_closed C hd hp hv (List.mem_of_getElem? he)

theorem gateLayer_zipIdx_order (gs : List α) (start : ℕ) :
    (gs.zipIdx start).Pairwise (fun a b => a.2 < b.2) := by
  induction gs generalizing start with
  | nil => exact List.Pairwise.nil
  | cons g gs ih =>
    rw [List.zipIdx_cons, List.pairwise_cons]
    exact ⟨fun _ hb => List.le_snd_of_mem_zipIdx hb, ih (start + 1)⟩

def circuitGateLayerRecords (C : SharedBinaryEncoderCircuit inputs outputs) (d layer : ℕ)
    (addresses : List ℕ) : List LiveProgramRecord :=
  let width := (encNat (2 * C.nNodes + 3 * addresses.length + 3)).length
  produceGateReplyRows width layer (natSweepList C d)
    ((addresses.map (circuitPendingGate C d)).zipIdx 0)

theorem circuitGateLayerRecords_eq (C : SharedBinaryEncoderCircuit inputs outputs) {d : ℕ}
    (hd : circuitDepth C ≤ d) (hp : 0 < d) (layer : ℕ) (addresses : List ℕ)
    (ha : ∀ v ∈ addresses, v ∈ natSweepList C d) :
    circuitGateLayerRecords C d layer addresses =
      (addresses.map fun v => liveProgramGateRecord (natSweepGate C d layer v)) ++ [none] := by
  let live := natSweepList C d
  let gs := (addresses.map (circuitPendingGate C d)).zipIdx 0
  let width := (encNat (2 * C.nNodes + 3 * addresses.length + 3)).length
  have hn : live.Nodup := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    exact nodup_natSweepList C j
  have hc : ∀ second g, g ∈ gs → pendingGateLane second layer g.1 ∈ live := by
    intro second g hg
    have hmem : g.1 ∈ addresses.map (circuitPendingGate C d) := List.fst_mem_of_mem_zipIdx hg
    obtain ⟨v, hv, he⟩ := List.mem_map.mp hmem
    rw [← he]
    exact pendingGateLane_mem C hd hp (ha v hv) second layer
  change produceGateReplyRows width layer live gs = _
  rw [produceGateReplyRows_eq width layer live gs hn hc]
  · let emit (g : PendingGate) :=
      descriptorGateRecord (layer, g.2.1, live.idxOf g.1, resolveGate live.idxOf g.2.2)
    change gs.map (emit ∘ Prod.fst) ++ [none] = _
    rw [← List.map_map]
    simp only [gs, gateRequests_zipIdx_addresses, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro v _
    exact descriptorGateRecord_eq C d layer v
  · intro e he
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
    have hm : r.1.1 ∈ live := by
      rcases List.mem_append.mp hr with h | h
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
        exact List.fst_mem_of_mem_zipIdx hg
      · obtain ⟨g, hg, h⟩ := List.mem_flatMap.mp h
        simp only [gateReplyRequests, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · exact hc false g hg
        · exact hc true g hg
    have hb := natSweepList_mem_lt C d hm
    apply length_encNat_mono
    unfold depthFetchKey
    split <;> omega
  · exact gateLayer_zipIdx_order _ _
  · intro g hg
    have h := (List.mem_zipIdx' (show (g.1, g.2) ∈ gs from hg)).1
    simp only [List.length_map] at h
    exact length_encNat_mono (by omega)

theorem natSweepList_contains_outputs (C : SharedBinaryEncoderCircuit inputs outputs)
    (d v : ℕ) (hv : v ∈ natOutputList C) : v ∈ natSweepList C d := by
  induction d with
  | zero => exact hv
  | succ d ih =>
    unfold natSweepList at ih ⊢
    rw [Function.iterate_succ_apply']
    simp only [natSweepRound, Finset.mem_sort, List.mem_toFinset, List.mem_append]
    exact Or.inl ih

def circuitGateProgramRecords (C : SharedBinaryEncoderCircuit inputs outputs) (d : ℕ) :
    List LiveProgramRecord :=
  let depth := natSweepDepth C d
  (List.range depth).flatMap (fun k => circuitGateLayerRecords C d k (natSweepList C d)) ++
    circuitGateLayerRecords C d depth (natOutputList C)

theorem circuitGateProgramRecords_eq (C : SharedBinaryEncoderCircuit inputs outputs) {d : ℕ}
    (hd : circuitDepth C ≤ d) (hp : 0 < d) :
    circuitGateProgramRecords C d = liveProgramRecords (natLayeredProgram C d) := by
  unfold circuitGateProgramRecords liveProgramRecords natLayeredProgram
  simp only [List.map_append, List.map_map, List.flatten_append, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil, Function.comp_def]
  rw [circuitGateLayerRecords_eq C hd hp _ _ (natSweepList_contains_outputs C d)]
  apply congrArg₂ List.append _ _
  · change List.flatMap _ _ = List.flatMap _ _
    apply List.flatMap_congr
    intro k _
    exact circuitGateLayerRecords_eq C hd hp _ _ (fun _ h => h)
  · rfl

def gateLayerFromDepth (nodeCount layer : ℕ) (lookup : σ × ℕ → EccNodeDescriptor)
    (p : σ × List DepthReduceRecord) : List LiveProgramRecord :=
  let width := (encNat (2 * nodeCount + 3 * p.2.length + 3)).length
  produceGateReplyRows width layer (p.2.map Prod.fst) ((pendingGatesFromDepth lookup p).zipIdx 0)

theorem gateLayerFromDepth_eq (C : SharedBinaryEncoderCircuit inputs outputs) (d layer : ℕ)
    (lookup : σ × ℕ → EccNodeDescriptor) (s : σ)
    (hl : ∀ v, lookup (s, v) = circuitNodeDescriptor C v) :
    gateLayerFromDepth C.nNodes layer lookup
      (s, (natSweepList C d).map (fun v => (v, natDepthRelax C d v))) =
        circuitGateLayerRecords C d layer (natSweepList C d) := by
  have hg : pendingGatesFromDepth lookup
      (s, (natSweepList C d).map (fun v => (v, natDepthRelax C d v))) =
        (natSweepList C d).map (circuitPendingGate C d) := by
    simp only [pendingGatesFromDepth, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro v _
    simp [pendingGateFromDepth, circuitPendingGate, hl]
  simp [gateLayerFromDepth, circuitGateLayerRecords, hg, List.map_map, Function.comp_def]

open Codes.Spielman.VariableLength in
theorem gateLayerFromFrontierDepth_eq (D : StrongRecursiveData) (scale width k layer : ℕ)
    (hclock : circuitDepth (spielmanSystematicCircuit D scale) ≤ k + 1)
    (hw : (encNat (spielmanSystematicCircuit D scale).nNodes).length ≤ width) :
    let C := spielmanSystematicCircuit D scale
    let table := (frontierDepthAfterSweep (eccSparseNodeArgs D)
      (((scale, width), natOutputList C), k + 1)).2.2
    gateLayerFromDepth C.nNodes layer (eccSystematicDescriptor D.n₀ (eccRecursiveNodeDescriptor D))
      (scale, table) =
      (natSweepList C (k + 1)).map (fun v => liveProgramGateRecord (natSweepGate C (k + 1) layer v)) ++
        [none] := by
  dsimp only
  rw [frontierDepthAfterSweep_circuit D scale width k hclock hw, gateLayerFromDepth_eq]
  · exact circuitGateLayerRecords_eq _ hclock (Nat.succ_pos _) _ _ (fun _ h => h)
  · exact eccSystematicDescriptor_eq D scale

def outputDepthRows (width : ℕ) (table : List DepthReduceRecord) (addresses : List ℕ) :
    List DepthReduceRecord :=
  addresses.zip ((depthRouteReturned (depthValueRequests width table addresses)).map Prod.snd)

theorem outputDepthRows_eq (C : SharedBinaryEncoderCircuit inputs outputs) (d width : ℕ)
    (hw : ∀ e ∈ (depthValueRequests width
      ((natSweepList C d).map (fun v => (v, natDepthRelax C d v))) (natOutputList C)).2.map Prod.fst,
      (encNat (depthFetchKey e)).length ≤ width)
    (hi : ∀ i < (natOutputList C).length, (encNat i).length ≤ width) :
    outputDepthRows width ((natSweepList C d).map (fun v => (v, natDepthRelax C d v)))
      (natOutputList C) = (natOutputList C).map (fun v => (v, natDepthRelax C d v)) := by
  unfold outputDepthRows
  rw [depthValueRequests_returned_eq width _ _ _ (natSweepList_contains_outputs C d) hw hi]
  have he := congrArg (List.map (natDepthRelax C d))
    (gateRequests_zipIdx_addresses (natOutputList C) 0)
  simp only [List.map_map, Function.comp_def] at he ⊢
  rw [he]
  generalize natOutputList C = addresses
  induction addresses with
  | nil => rfl
  | cons a as ih => simp [ih]

def gateLayerFromSelectedDepth (nodeCount layer : ℕ) (lookup : σ × ℕ → EccNodeDescriptor)
    (s : σ) (table selected : List DepthReduceRecord) : List LiveProgramRecord :=
  let width := (encNat (2 * nodeCount + 3 * selected.length + 3)).length
  produceGateReplyRows width layer (table.map Prod.fst)
    ((pendingGatesFromDepth lookup (s, selected)).zipIdx 0)

theorem gateLayerFromSelectedDepth_eq (C : SharedBinaryEncoderCircuit inputs outputs)
    (d layer : ℕ) (lookup : σ × ℕ → EccNodeDescriptor) (s : σ) (addresses : List ℕ)
    (hl : ∀ v, lookup (s, v) = circuitNodeDescriptor C v) :
    gateLayerFromSelectedDepth C.nNodes layer lookup s
      ((natSweepList C d).map (fun v => (v, natDepthRelax C d v)))
      (addresses.map (fun v => (v, natDepthRelax C d v))) =
        circuitGateLayerRecords C d layer addresses := by
  have hg : pendingGatesFromDepth lookup (s, addresses.map (fun v => (v, natDepthRelax C d v))) =
      addresses.map (circuitPendingGate C d) := by
    simp only [pendingGatesFromDepth, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro v _
    simp [pendingGateFromDepth, circuitPendingGate, hl]
  simp [gateLayerFromSelectedDepth, circuitGateLayerRecords, hg, List.map_map, Function.comp_def]

theorem outputDepthRows_width (C : SharedBinaryEncoderCircuit inputs outputs) (d : ℕ) :
    let width := (encNat (2 * C.nNodes + (natOutputList C).length + 1)).length
    outputDepthRows width ((natSweepList C d).map (fun v => (v, natDepthRelax C d v)))
      (natOutputList C) = (natOutputList C).map (fun v => (v, natDepthRelax C d v)) := by
  dsimp only
  apply outputDepthRows_eq
  · intro e he
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
    have hm : r.1.1 ∈ natSweepList C d := by
      rcases List.mem_append.mp hr with hs | hs
      · obtain ⟨row, hrow, heq⟩ := List.mem_map.mp hs
        change row ∈ (natSweepList C d).map (fun v => (v, natDepthRelax C d v)) at hrow
        obtain ⟨v, hv, hval⟩ := List.mem_map.mp hrow
        rw [← heq, ← hval]
        exact hv
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hs
        exact natSweepList_contains_outputs C d _ (List.fst_mem_of_mem_zipIdx hg)
    have hb := natSweepList_mem_lt C d hm
    apply length_encNat_mono
    unfold depthFetchKey
    split <;> omega
  · intro i hi
    exact length_encNat_mono (by omega)

open Codes.Spielman.VariableLength in
theorem outputGateLayerFromFrontierDepth_eq (D : StrongRecursiveData) (scale width k layer : ℕ)
    (hclock : circuitDepth (spielmanSystematicCircuit D scale) ≤ k + 1)
    (hw : (encNat (spielmanSystematicCircuit D scale).nNodes).length ≤ width) :
    let C := spielmanSystematicCircuit D scale
    let table := (frontierDepthAfterSweep (eccSparseNodeArgs D)
      (((scale, width), natOutputList C), k + 1)).2.2
    let out := outputDepthRows (encNat (2 * C.nNodes + (natOutputList C).length + 1)).length
      table (natOutputList C)
    gateLayerFromSelectedDepth C.nNodes layer
      (eccSystematicDescriptor D.n₀ (eccRecursiveNodeDescriptor D)) scale table out =
        (natOutputList C).map (fun v => liveProgramGateRecord (natSweepGate C (k + 1) layer v)) ++
          [none] := by
  dsimp only
  rw [frontierDepthAfterSweep_circuit D scale width k hclock hw, outputDepthRows_width]
  rw [gateLayerFromSelectedDepth_eq _ _ _ _ _ _ (eccSystematicDescriptor_eq D scale)]
  exact circuitGateLayerRecords_eq _ hclock (Nat.succ_pos _) _ _
    (natSweepList_contains_outputs _ _)

abbrev GateDepthLayerInput (σ : Type) :=
  ℕ × ℕ × (List DepthReduceRecord × (σ × List DepthReduceRecord))

abbrev gateDepthLayerEncoding (enc : σ ↪ List Bool) :=
  encPair encNat (encPair encNat
    (encPair (encList depthRouteResultEncoding) (pendingDepthEncoding enc)))

def prepareGateDepthLayer (lookup : σ × ℕ → EccNodeDescriptor) (p : GateDepthLayerInput σ) :
    GateLayerInput :=
  (p.1, p.2.1, p.2.2.1.map Prod.fst, pendingGatesFromDepth lookup p.2.2.2)

def gateDepthLayerRecords (lookup : σ × ℕ → EccNodeDescriptor) (p : GateDepthLayerInput σ) :
    List LiveProgramRecord :=
  let q := prepareGateDepthLayer lookup p
  produceGateReplyRows q.2.1 q.1 q.2.2.1 (q.2.2.2.zipIdx 0)

def prepareGateDepthLayerBudget (enc : σ ↪ List Bool) (d : ℕ) (p : GateDepthLayerInput σ) : ℕ :=
  (gateDepthLayerEncoding enc p).length + depthRoundRequestBudget enc d p.2.2.2

theorem computableInO_pendingGatesFromDepth {σ : Type} {enc : σ ↪ List Bool}
    {lookup : σ × ℕ → EccNodeDescriptor}
    (hlookup : ComputableInPolyTime lookup (encPair enc encNat) eccNodeDescriptorEncoding) :
    ∃ d : ℕ, ComputableInO (pendingGatesFromDepth lookup) (pendingDepthEncoding enc)
      (encList pendingGateEncoding) (depthRoundRequestBudget enc d) (depthRoundRequestBudget enc d) := by
  obtain ⟨c, d, h⟩ := computableInTimeAndSpace_pendingGatesFromDepth hlookup
  refine ⟨d, ComputableInO.of_bounds h c
    (fun _ => Nat.mul_le_mul_left _ (Nat.le_succ _)) ?_ ?_⟩
  · intro p
    apply Nat.mul_le_mul_left
    have hm := Nat.le_mul_of_pos_left ((depthRoundRequestWidth enc p + 1) ^ d) (Nat.succ_pos p.2.length)
    simp only [Nat.succ_eq_add_one] at hm
    unfold depthRoundRequestBudget
    omega
  · exact fun p => (h.length_le p).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

theorem computableInO_prepareGateDepthLayer {σ : Type} {enc : σ ↪ List Bool}
    {lookup : σ × ℕ → EccNodeDescriptor}
    (hlookup : ComputableInPolyTime lookup (encPair enc encNat) eccNodeDescriptorEncoding) :
    ∃ d : ℕ, ComputableInO (prepareGateDepthLayer lookup) (gateDepthLayerEncoding enc)
      gateLayerInputEncoding (prepareGateDepthLayerBudget enc d) (prepareGateDepthLayerBudget enc d) := by
  obtain ⟨d, hg⟩ := computableInO_pendingGatesFromDepth hlookup
  let R := encPair encNat (encPair (encList depthRouteResultEncoding) (pendingDepthEncoding enc))
  have hl := ComputableInO.fst encNat R
  have hr := ComputableInO.snd encNat R
  have ht := (computableInO_mapRecords_linear (ComputableInO.fst encNat encNat)).comp_linear hr.snd'.fst'
  have hgs := hg.comp' hr.snd'.snd'
  refine ⟨d, (hl.prod (hr.fst'.prod (ht.prod hgs))).mono 5 (fun _ => ?_) (fun _ => ?_)⟩
  all_goals simp only [prepareGateDepthLayerBudget, gateDepthLayerEncoding, R]; omega

theorem gateDepthLayerRecords_eq_selected (nodeCount layer : ℕ) (lookup : σ × ℕ → EccNodeDescriptor)
    (s : σ) (table selected : List DepthReduceRecord) :
    gateDepthLayerRecords lookup (layer, (encNat (2 * nodeCount + 3 * selected.length + 3)).length,
      table, s, selected) = gateLayerFromSelectedDepth nodeCount layer lookup s table selected := rfl

def gateDepthLayerBudget (enc : σ ↪ List Bool) (lookup : σ × ℕ → EccNodeDescriptor)
    (a b c d e f g h i j : ℕ) (p : GateDepthLayerInput σ) : ℕ :=
  let q := prepareGateDepthLayer lookup p
  prepareGateDepthLayerBudget enc a p + indexGateLayerBudget b c q +
    indexedGateLayerBudget d e f g h i j (indexGateLayer q)

theorem computableInO_gateDepthLayerRecords {σ : Type} {enc : σ ↪ List Bool}
    {lookup : σ × ℕ → EccNodeDescriptor}
    (hlookup : ComputableInPolyTime lookup (encPair enc encNat) eccNodeDescriptorEncoding) :
    ∃ a b c d e f g h i j : ℕ,
      let B := gateDepthLayerBudget enc lookup a b c d e f g h i j
      ComputableInO (gateDepthLayerRecords lookup) (gateDepthLayerEncoding enc)
        (encList liveProgramRecordEncoding) B B := by
  obtain ⟨a, hp⟩ := computableInO_prepareGateDepthLayer hlookup
  obtain ⟨b, c, d, e, f, g, h, i, j, hr⟩ := computableInO_produceGateReplyRows
  refine ⟨a, b, c, d, e, f, g, h, i, j, (hr.comp' hp).mono 1 (fun _ => ?_) (fun _ => ?_)⟩
  all_goals simp only [gateDepthLayerBudget]; omega

def gateProgramFromDepth (nodeCount : ℕ) (lookup : σ × ℕ → EccNodeDescriptor) (s : σ)
    (table : List DepthReduceRecord) (outputs : List ℕ) : List LiveProgramRecord :=
  let outputWidth := (encNat (2 * nodeCount + outputs.length + 1)).length
  let out := outputDepthRows outputWidth table outputs
  let depth := (out.map Prod.snd).foldr max 0
  let liveWidth := (encNat (2 * nodeCount + 3 * table.length + 3)).length
  let lastWidth := (encNat (2 * nodeCount + 3 * out.length + 3)).length
  (List.range depth).flatMap (fun layer =>
    gateDepthLayerRecords lookup (layer, liveWidth, table, s, table)) ++
      gateDepthLayerRecords lookup (depth, lastWidth, table, s, out)

abbrev GateProgramLoopState (σ : Type) :=
  ℕ × ℕ × List DepthReduceRecord × σ × List LiveProgramRecord

def gateProgramLoopStep (lookup : σ × ℕ → EccNodeDescriptor)
    (p : GateProgramLoopState σ) : GateProgramLoopState σ :=
  let (layer, width, table, s, records) := p
  (layer + 1, width, table, s, records ++ gateDepthLayerRecords lookup (layer, width, table, s, table))

abbrev gateProgramLoopEncoding (enc : σ ↪ List Bool) := encPair encNat (encPair encNat
  (encPair (encList depthRouteResultEncoding) (encPair enc (encList liveProgramRecordEncoding))))

def gateProgramLoopLayer (p : GateProgramLoopState σ) : GateDepthLayerInput σ :=
  (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.1)

theorem computableInO_gateProgramLoopStep {σ : Type} {enc : σ ↪ List Bool}
    {lookup : σ × ℕ → EccNodeDescriptor} {B : GateDepthLayerInput σ → ℕ}
    (hgate : ComputableInO (gateDepthLayerRecords lookup) (gateDepthLayerEncoding enc)
      (encList liveProgramRecordEncoding) B B) :
    ComputableInO (gateProgramLoopStep lookup) (gateProgramLoopEncoding enc)
      (gateProgramLoopEncoding enc)
      (fun p => (gateProgramLoopEncoding enc p).length + B (gateProgramLoopLayer p))
      (fun p => (gateProgramLoopEncoding enc p).length + B (gateProgramLoopLayer p)) := by
  let E := gateProgramLoopEncoding enc
  let R := encPair encNat (encPair (encList depthRouteResultEncoding)
    (encPair enc (encList liveProgramRecordEncoding)))
  have hl := ComputableInO.fst encNat R
  have hr := ComputableInO.snd encNat R
  have hw := hr.fst'
  have ht := hr.snd'.fst'
  have hc := hr.snd'.snd'.fst'
  have hs := hr.snd'.snd'.snd'
  have ho := hgate.comp' (hl.prod (hw.prod (ht.prod (hc.prod ht))))
  have hn := ComputableInDegree.natAdd.inO_one.comp_linear
    (hl.prod (ComputableInO.const (encMid := encNat) 1))
  have h := hn.prod (hw.prod (ht.prod (hc.prod (hs.listAppend' ho))))
  refine h.mono 12 (fun _ => ?_) (fun _ => ?_)
  all_goals simp only [gateProgramLoopEncoding, gateProgramLoopLayer, R]; omega

def gateProgramLoop (lookup : σ × ℕ → EccNodeDescriptor) :
    GateProgramLoopState σ × ℕ → GateProgramLoopState σ :=
  clockedLoop (gateProgramLoopStep lookup)

theorem computableInTimeAndSpace_gateProgramLoop {σ : Type} {enc : σ ↪ List Bool}
    {lookup : σ × ℕ → EccNodeDescriptor} {B : GateDepthLayerInput σ → ℕ}
    (hgate : ComputableInO (gateDepthLayerRecords lookup) (gateDepthLayerEncoding enc)
      (encList liveProgramRecordEncoding) B B) :
    ∃ c : ℕ,
      let cost := clockedLoopBudget (gateProgramLoopEncoding enc) (gateProgramLoopStep lookup)
        (fun p => (gateProgramLoopEncoding enc p).length + B (gateProgramLoopLayer p))
      ComputableInTimeAndSpace (gateProgramLoop lookup)
        (clockedLoopEncoding (gateProgramLoopEncoding enc)) (gateProgramLoopEncoding enc)
        (fun p => c * cost p) (fun p => c * cost p) :=
  computableInTimeAndSpace_clockedLoop (computableInO_gateProgramLoopStep hgate)

theorem gateProgramLoopStep_iterate (lookup : σ × ℕ → EccNodeDescriptor)
    (start width : ℕ) (table : List DepthReduceRecord) (s : σ) (records : List LiveProgramRecord)
    (count : ℕ) :
    (gateProgramLoopStep lookup)^[count] (start, width, table, s, records) =
      (start + count, width, table, s, records ++ (List.range count).flatMap (fun i =>
        gateDepthLayerRecords lookup (start + i, width, table, s, table))) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [Function.iterate_succ_apply', ih, gateProgramLoopStep, List.range_succ,
      List.flatMap_append]
    simp [List.append_assoc, Nat.add_assoc]

theorem gateProgramFromDepth_loop (nodeCount : ℕ) (lookup : σ × ℕ → EccNodeDescriptor)
    (s : σ) (table : List DepthReduceRecord) (outputs : List ℕ) :
    let out := outputDepthRows (encNat (2 * nodeCount + outputs.length + 1)).length table outputs
    let depth := (out.map Prod.snd).foldr max 0
    let liveWidth := (encNat (2 * nodeCount + 3 * table.length + 3)).length
    let lastWidth := (encNat (2 * nodeCount + 3 * out.length + 3)).length
    let state := gateProgramLoop lookup ((0, liveWidth, table, s, []), depth)
    gateProgramFromDepth nodeCount lookup s table outputs =
      state.2.2.2.2 ++ gateDepthLayerRecords lookup (depth, lastWidth, table, s, out) := by
  simp only [gateProgramLoop, clockedLoop]
  rw [gateProgramLoopStep_iterate]
  simp [gateProgramFromDepth]

theorem gateProgramFromDepth_eq (C : SharedBinaryEncoderCircuit inputs outputs)
    (d : ℕ) (lookup : σ × ℕ → EccNodeDescriptor) (s : σ)
    (hl : ∀ v, lookup (s, v) = circuitNodeDescriptor C v) :
    gateProgramFromDepth C.nNodes lookup s
      ((natSweepList C d).map (fun v => (v, natDepthRelax C d v))) (natOutputList C) =
      circuitGateProgramRecords C d := by
  simp only [gateProgramFromDepth, outputDepthRows_width, List.map_map, Function.comp_def,
    List.length_map]
  have hdepth : ((natOutputList C).map (fun v => natDepthRelax C d v)).foldr max 0 =
      natSweepDepth C d := rfl
  rw [hdepth]
  simp only [circuitGateProgramRecords]
  apply congrArg₂ List.append
  · apply List.flatMap_congr
    intro layer _
    simpa only [List.length_map] using
      (gateDepthLayerRecords_eq_selected C.nNodes layer lookup s
        ((natSweepList C d).map (fun v => (v, natDepthRelax C d v)))
        ((natSweepList C d).map (fun v => (v, natDepthRelax C d v)))).trans
        (gateLayerFromSelectedDepth_eq C d layer lookup s (natSweepList C d) hl)
  · simpa only [List.length_map] using
      (gateDepthLayerRecords_eq_selected C.nNodes (natSweepDepth C d) lookup s
        ((natSweepList C d).map (fun v => (v, natDepthRelax C d v)))
        ((natOutputList C).map (fun v => (v, natDepthRelax C d v)))).trans
        (gateLayerFromSelectedDepth_eq C d (natSweepDepth C d) lookup s (natOutputList C) hl)

open Codes.Spielman.VariableLength in
theorem gateProgramFromFrontierDepth_eq (D : StrongRecursiveData) (scale width k : ℕ)
    (hclock : circuitDepth (spielmanSystematicCircuit D scale) ≤ k + 1)
    (hw : (encNat (spielmanSystematicCircuit D scale).nNodes).length ≤ width) :
    let C := spielmanSystematicCircuit D scale
    let table := (frontierDepthAfterSweep (eccSparseNodeArgs D)
      (((scale, width), natOutputList C), k + 1)).2.2
    gateProgramFromDepth C.nNodes (eccSystematicDescriptor D.n₀ (eccRecursiveNodeDescriptor D))
      scale table (natOutputList C) = liveProgramRecords (natLayeredProgram C (k + 1)) := by
  dsimp only
  rw [frontierDepthAfterSweep_circuit D scale width k hclock hw]
  exact (gateProgramFromDepth_eq _ _ _ _ (eccSystematicDescriptor_eq D scale)).trans
    (circuitGateProgramRecords_eq _ hclock (Nat.succ_pos _))

theorem clockedLoopBudget_le {σ : Type} (enc : σ ↪ List Bool) (next : σ → σ)
    (roundCost : σ → ℕ) (p : σ × ℕ) (W R : ℕ)
    (hs : ∀ j ≤ p.2, (enc (next^[j] p.1)).length ≤ W)
    (hr : ∀ j < p.2, roundCost (next^[j] p.1) ≤ R) :
    clockedLoopBudget enc next roundCost p ≤
      (clockedLoopEncoding enc p).length + p.2 * (6 * W + 2 * R + 3) + W + 1 := by
  have hsum : (∑ j ∈ Finset.range p.2, (5 * (enc (next^[j] p.1)).length +
      2 * roundCost (next^[j] p.1) + (enc (next^[j + 1] p.1)).length + 3)) ≤
      ∑ _ ∈ Finset.range p.2, (6 * W + 2 * R + 3) := by
    apply Finset.sum_le_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have h₀ := hs j hj'.le
    have h₁ := hs (j + 1) hj'
    have h₂ := hr j hj'
    omega
  have hmax : (Finset.range (p.2 + 1)).sup (fun j => (enc (next^[j] p.1)).length) ≤ W := by
    apply Finset.sup_le
    intro j hj
    exact hs j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  unfold clockedLoopBudget
  dsimp only
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left hsum _) hmax) 1

theorem circuitGateLayerRecords_length (C : SharedBinaryEncoderCircuit inputs outputs) {d : ℕ}
    (hd : circuitDepth C ≤ d) (hp : 0 < d) (layer : ℕ) (addresses : List ℕ)
    (ha : ∀ v ∈ addresses, v ∈ natSweepList C d) :
    (circuitGateLayerRecords C d layer addresses).length = addresses.length + 1 := by
  rw [circuitGateLayerRecords_eq C hd hp layer addresses ha]
  simp

theorem natSweepGate_recordWidth (C : SharedBinaryEncoderCircuit inputs outputs) (d k v : ℕ) :
    (liveProgramRecordEncoding (liveProgramGateRecord (natSweepGate C d k v))).length ≤
      5 * (encNat (inputs + (natSweepList C d).length + 4)).length + 3 := by
  let cap := inputs + (natSweepList C d).length + 4
  have hpos (w : ℕ) : (encNat (natLivePos C d w)).length ≤ (encNat cap).length := by
    apply length_encNat_mono
    unfold natLivePos cap
    have h := List.idxOf_le_length (a := w) (l := natSweepList C d)
    omega
  have hsmall (n : ℕ) (hn : n ≤ 4) : (encNat n).length ≤ (encNat cap).length :=
    length_encNat_mono (by dsimp [cap]; omega)
  have hvar (i : Fin inputs) : (encNat i.val).length ≤ (encNat cap).length :=
    length_encNat_mono (by have := i.isLt; dsimp [cap]; omega)
  have fields (a b c : ℕ) (ha : (encNat a).length ≤ (encNat cap).length)
      (hb : (encNat b).length ≤ (encNat cap).length)
      (hc : (encNat c).length ≤ (encNat cap).length) :
      (liveProgramRecordEncoding (some (a, b, c))).length ≤
        5 * (encNat cap).length + 3 := by
    simp only [liveProgramRecordEncoding, encOption_some, List.length_cons, length_encPair]
    omega
  unfold natSweepGate
  split
  · exact fields 1 _ 0 (hsmall 1 (by decide)) (hpos v) (hsmall 0 (by decide))
  · split
    · rename_i hv
      cases C.node ⟨v, hv⟩ with
      | var i => exact fields 1 _ 0 (hsmall 1 (by decide)) (hvar i) (hsmall 0 (by decide))
      | const b =>
        exact fields 0 _ 0 (hsmall 0 (by decide)) (hsmall _ (by cases b <;> decide))
          (hsmall 0 (by decide))
      | wire w => exact fields 1 _ 0 (hsmall 1 (by decide)) (hpos w) (hsmall 0 (by decide))
      | not w => exact fields 2 _ 0 (hsmall 2 (by decide)) (hpos w) (hsmall 0 (by decide))
      | and l r => exact fields 3 _ _ (hsmall 3 (by decide)) (hpos l) (hpos r)
      | xor l r => exact fields 4 _ _ (hsmall 4 (by decide)) (hpos l) (hpos r)
    · exact fields 0 0 0 (hsmall 0 (by decide)) (hsmall 0 (by decide)) (hsmall 0 (by decide))

theorem circuitGatePrefix_length_width (C : SharedBinaryEncoderCircuit inputs outputs) {d : ℕ}
    (hd : circuitDepth C ≤ d) (hp : 0 < d) (count : ℕ) :
    let live := natSweepList C d
    let records := (List.range count).flatMap (fun k => circuitGateLayerRecords C d k live)
    records.length = count * (live.length + 1) ∧
      ∀ r ∈ records, (liveProgramRecordEncoding r).length ≤
        5 * (encNat (inputs + live.length + 4)).length + 3 := by
  dsimp only
  constructor
  · induction count with
    | zero => simp
    | succ count ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, circuitGateLayerRecords_length C hd hp _ _ (fun _ h => h),
        Nat.succ_mul]
  · intro r hr
    obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hr
    rw [circuitGateLayerRecords_eq C hd hp _ _ (fun _ h => h), List.mem_append] at hk
    rcases hk with h | h
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
      exact natSweepGate_recordWidth C d k v
    · simp only [List.mem_singleton] at h
      subst r
      simp only [liveProgramRecordEncoding, encOption_none, List.length_nil]
      omega

theorem gateProgramLoop_records_bound (C : SharedBinaryEncoderCircuit inputs outputs) {d : ℕ}
    (hd : circuitDepth C ≤ d) (hp : 0 < d)
    (lookup : σ × ℕ → EccNodeDescriptor) (s : σ)
    (hl : ∀ v, lookup (s, v) = circuitNodeDescriptor C v) (count : ℕ) :
    let live := natSweepList C d
    let table := live.map (fun v => (v, natDepthRelax C d v))
    let width := (encNat (2 * C.nNodes + 3 * table.length + 3)).length
    let records := (gateProgramLoop lookup ((0, width, table, s, []), count)).2.2.2.2
    (encList liveProgramRecordEncoding records).length ≤
      count * (live.length + 1) * (10 * (encNat (inputs + live.length + 4)).length + 8) := by
  dsimp only
  rw [gateProgramLoop, clockedLoop, gateProgramLoopStep_iterate]
  simp only [List.nil_append, Nat.zero_add]
  have he (k : ℕ) :
      gateDepthLayerRecords lookup
        (k, (encNat (2 * C.nNodes +
          3 * ((natSweepList C d).map (fun v => (v, natDepthRelax C d v))).length + 3)).length,
          (natSweepList C d).map (fun v => (v, natDepthRelax C d v)), s,
          (natSweepList C d).map (fun v => (v, natDepthRelax C d v))) =
        circuitGateLayerRecords C d k (natSweepList C d) :=
    (gateDepthLayerRecords_eq_selected _ _ _ _ _ _).trans
      (gateLayerFromSelectedDepth_eq C d k lookup s (natSweepList C d) hl)
  simp only [he]
  obtain ⟨hlen, hwidth⟩ := circuitGatePrefix_length_width C hd hp count
  have h := length_encList_le liveProgramRecordEncoding _ hwidth
  rw [hlen] at h
  exact h.trans (Nat.mul_le_mul_left _ (by omega))

theorem natDepthRelax_le_rounds (C : SharedBinaryEncoderCircuit inputs outputs) (d v : ℕ) :
    natDepthRelax C d v ≤ d := by
  induction d generalizing v with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    unfold natDepthRelax
    rw [Function.iterate_succ_apply']
    unfold natDepthStep
    split
    · exact Nat.zero_le _
    · apply Nat.succ_le_succ
      have h (xs : List ℕ) : (xs.map (natDepthRelax C d)).foldr max 0 ≤ d := by
        induction xs with
        | nil => exact Nat.zero_le _
        | cons a xs ih' => exact max_le (ih a) ih'
      exact h (natNodeArgs C v)

theorem circuitNodeDescriptor_width (C : SharedBinaryEncoderCircuit inputs outputs) (v : ℕ)
    (W : ℕ) (hn : (encNat C.nNodes).length ≤ W) (hi : (encNat inputs).length ≤ W) :
    (eccNodeDescriptorEncoding (circuitNodeDescriptor C v)).length ≤ 6 * W + 12 := by
  by_cases hv : v < C.nNodes
  · rw [circuitNodeDescriptor, dite_eq_left hv]
    unfold circuitNodeDescriptorAt circuitNodeArgumentsAt
    rw [natNodeArgs_val C ⟨v, hv⟩]
    unfold nodeArgList
    have ha (i : Fin C.nNodes) : (encNat i.val).length ≤ W :=
      (length_encNat_mono i.isLt.le).trans hn
    have hb (i : Fin inputs) : (encNat i.val).length ≤ W :=
      (length_encNat_mono i.isLt.le).trans hi
    have tag (n : ℕ) (h : n ≤ 6) : (encNat n).length ≤ 3 :=
      (length_encNat_mono h).trans (by decide)
    cases he : C.node ⟨v, hv⟩ with
    | var i =>
      have hui := hb i
      simp only [eccNodeDescriptorEncoding, eccNodeArgumentsEncoding, length_encPair,
        eccNodeTag, encOption_some, List.length_cons, List.map_nil, encList_nil, List.length_nil]
      have ht := tag 5 (by decide)
      omega
    | const b =>
      cases b <;> simp only [eccNodeDescriptorEncoding, eccNodeArgumentsEncoding, length_encPair,
        eccNodeTag, encOption_none, List.map_nil, encList_nil, List.length_nil, Bool.false_eq_true,
        ite_false, ite_true] <;> have h₀ := tag 0 (by decide) <;> have h₆ := tag 6 (by decide) <;> omega
    | wire i | not i =>
      have h := ha i
      have h₁ := tag 1 (by decide)
      have h₂ := tag 2 (by decide)
      simp only [eccNodeDescriptorEncoding, eccNodeArgumentsEncoding, length_encPair,
        eccNodeTag, encOption_none, List.map_cons, List.map_nil, encList_cons, encList_nil,
        List.append_nil, length_frame, List.length_nil] <;> omega
    | and i j | xor i j =>
      have h₁ := ha i
      have h₂ := ha j
      have h₃ := tag 3 (by decide)
      have h₄ := tag 4 (by decide)
      simp only [eccNodeDescriptorEncoding, eccNodeArgumentsEncoding, length_encPair,
        eccNodeTag, encOption_none, List.map_cons, List.map_nil, encList_cons, encList_nil,
        List.append_nil, List.length_append, length_frame, List.length_nil] <;> omega
  · rw [circuitNodeDescriptor, dite_eq_right hv]
    have h : (eccNodeDescriptorEncoding (0, none, [])).length ≤ 12 := by decide
    omega

theorem circuitPendingGate_width (C : SharedBinaryEncoderCircuit inputs outputs) (d v : ℕ)
    (hv : v < C.nNodes) (W : ℕ)
    (hn : (encNat C.nNodes).length ≤ W) (hi : (encNat inputs).length ≤ W)
    (hd : (encNat d).length ≤ W) :
    (pendingGateEncoding (circuitPendingGate C d v)).length ≤ 10 * W + 14 := by
  have ha := (length_encNat_mono hv.le).trans hn
  have hb := (length_encNat_mono (natDepthRelax_le_rounds C d v)).trans hd
  have hc := circuitNodeDescriptor_width C v W hn hi
  change (encPair encNat (encPair encNat eccNodeDescriptorEncoding)
    (v, natDepthRelax C d v, circuitNodeDescriptor C v)).length ≤ _
  simp only [length_encPair] at *
  omega

theorem indexedCircuitPendingGate_width (C : SharedBinaryEncoderCircuit inputs outputs)
    (d : ℕ) (addresses : List ℕ) (W : ℕ)
    (ha : ∀ v ∈ addresses, v < C.nNodes)
    (hn : (encNat C.nNodes).length ≤ W) (hi : (encNat inputs).length ≤ W)
    (hd : (encNat d).length ≤ W) (hl : (encNat addresses.length).length ≤ W) :
    ∀ g ∈ (addresses.map (circuitPendingGate C d)).zipIdx 0,
      (indexedPendingGateEncoding g).length ≤ 21 * W + 29 := by
  intro g hg
  obtain ⟨v, hv, he⟩ := List.mem_map.mp (List.fst_mem_of_mem_zipIdx hg)
  have hp := circuitPendingGate_width C d v (ha v hv) W hn hi hd
  have hidx := (List.mem_zipIdx' (show (g.1, g.2) ∈ _ from hg)).1
  simp only [List.length_map] at hidx
  have hw := (length_encNat_mono hidx.le).trans hl
  simp only [indexedPendingGateEncoding, length_encPair]
  rw [← he]
  simp only [pendingGateEncoding, eccNodeDescriptorEncoding, eccNodeArgumentsEncoding,
    length_encPair] at hp
  omega

theorem circuitIndexedGateLayerBudget_le (a b c e f g h : ℕ)
    (C : SharedBinaryEncoderCircuit inputs outputs) {d : ℕ}
    (hd : circuitDepth C ≤ d) (hp : 0 < d) (layer : ℕ) (addresses : List ℕ)
    (ha : ∀ v ∈ addresses, v ∈ natSweepList C d) (W : ℕ)
    (hn : (encNat C.nNodes).length ≤ W) (hi : (encNat inputs).length ≤ W)
    (hd' : (encNat d).length ≤ W) (hl : (encNat layer).length ≤ W)
    (hs : (encNat (natSweepList C d).length).length ≤ W)
    (hw : (encNat (2 * C.nNodes + 3 * addresses.length + 3)).length ≤ W) :
    let live := natSweepList C d
    let width := (encNat (2 * C.nNodes + 3 * addresses.length + 3)).length
    let gs := (addresses.map (circuitPendingGate C d)).zipIdx 0
    indexedGateLayerBudget a b c e f g h (layer, width, live.zipIdx 0, gs) ≤
      200 * ((live.length + addresses.length + 1) * (2352 * W + 3461) ^
        max (max c 1) (max (max (max a 1 + 1) (max b 1))
          (max (max 1 (max e f)) (max (max g 1 + 1) (max h 1))))) := by
  intro live width gs
  have hnodup : live.Nodup := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    exact nodup_natSweepList C j
  have hcover : ∀ second gate, gate ∈ gs → pendingGateLane second layer gate.1 ∈ live := by
    intro second gate hg
    obtain ⟨v, hv, he⟩ := List.mem_map.mp (List.fst_mem_of_mem_zipIdx hg)
    rw [← he]
    exact pendingGateLane_mem C hd hp (ha v hv) second layer
  have hkey : ∀ r ∈ (indexedGateLayerJoin (layer, width, live.zipIdx 0, gs)).2.map Prod.fst,
      (encNat (depthFetchKey r)).length ≤ width := by
    intro r hr
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hr
    have hm : row.1.1 ∈ live := by
      rcases List.mem_append.mp hrow with h | h
      · obtain ⟨entry, hm, rfl⟩ := List.mem_map.mp h
        exact List.fst_mem_of_mem_zipIdx hm
      · obtain ⟨gate, hm, he⟩ := List.mem_flatMap.mp h
        simp only [gateReplyRequests, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact hcover false gate hm
        · exact hcover true gate hm
    have hb := natSweepList_mem_lt C d hm
    apply length_encNat_mono
    unfold depthFetchKey
    split <;> omega
  have hslot : ∀ gate ∈ gs, (encNat (3 * gate.2 + 2)).length ≤ width := by
    intro gate hg
    have hidx := (List.mem_zipIdx' (show (gate.1, gate.2) ∈ gs from hg)).1
    simp only [List.length_map] at hidx
    apply length_encNat_mono
    omega
  have haddress : ∀ v ∈ live, (encNat v).length ≤ width := by
    intro v hv
    have hb := natSweepList_mem_lt C d hv
    apply length_encNat_mono
    omega
  have hcount : (encNat addresses.length).length ≤ W :=
    (length_encNat_mono (by omega : addresses.length ≤ 2 * C.nNodes + 3 * addresses.length + 3)).trans hw
  have hgates := indexedCircuitPendingGate_width C d addresses W
    (fun v hv => natSweepList_mem_lt C d (ha v hv)) hn hi hd' hcount
  have hW : W ≤ 21 * W + 29 := by omega
  have hb := indexedGateLayerBudget_le a b c e f g h width layer live gs (21 * W + 29)
    hnodup hcover hkey hslot (hl.trans hW) (hw.trans hW) (hs.trans hW) haddress hgates
  have hbase : 112 * (21 * W + 29) + 213 = 2352 * W + 3461 := by omega
  rw [hbase] at hb
  simpa only [gs, List.length_zipIdx, List.length_map] using hb

theorem binaryIndexBudget_le {α : Type} (enc : α ↪ List Bool) (e start : ℕ)
    (rows : List α) (W : ℕ) (hn : (encNat (start + rows.length)).length ≤ W)
    (hr : ∀ r ∈ rows, (enc r).length ≤ W) :
    binaryIndexBudget enc e (start, rows) ≤
      3 * ((rows.length + 1) * (2 * W + 1) ^ max e 1) := by
  let B := 2 * W + 1
  let M := B ^ max e 1
  let N := (rows.length + 1) * M
  have hB : 1 ≤ B := Nat.succ_pos _
  have hBM : B ≤ M := Nat.le_self_pow (by omega) _
  have hstart := (length_encNat_mono (Nat.le_add_right start rows.length)).trans hn
  have hrows := length_encList_le enc rows hr
  have henc : (binaryIndexEncoding enc (start, rows)).length ≤ N := by
    rw [length_encPair]
    change 2 * (encNat start).length + 1 + (encList enc rows).length ≤ N
    unfold N
    rw [Nat.add_mul]
    have hm := Nat.mul_le_mul_left rows.length hBM
    change rows.length * (2 * W + 1) ≤ _ at hm
    change 2 * W + 1 ≤ M at hBM
    omega
  have hwidth : binaryIndexWidth enc (start, rows) + 1 ≤ B := by
    have hm : listMax (fun r => (enc r).length) rows ≤ W := listMax_le hr
    change (encNat (start + rows.length)).length + listMax (fun r => (enc r).length) rows + 1 ≤ 2 * W + 1
    omega
  have hstep : (rows.length + 1) * (binaryIndexWidth enc (start, rows) + 1) ^ e ≤ N :=
    Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hwidth _).trans
      (Nat.pow_le_pow_right hB (le_max_left _ _)))
  have hpos : 1 ≤ N := Nat.mul_le_mul (Nat.succ_pos _) (hB.trans hBM)
  change _ ≤ 3 * N
  unfold binaryIndexBudget
  dsimp only
  omega

theorem indexGateLayerBudget_le (a b : ℕ) (p : GateLayerInput) (W : ℕ)
    (hl : (encNat p.1).length ≤ W) (hw : (encNat p.2.1).length ≤ W)
    (hn : (encNat p.2.2.1.length).length ≤ W) (hm : (encNat p.2.2.2.length).length ≤ W)
    (ha : ∀ v ∈ p.2.2.1, (encNat v).length ≤ W)
    (hg : ∀ g ∈ p.2.2.2, (pendingGateEncoding g).length ≤ W) :
    indexGateLayerBudget a b p ≤
      15 * ((p.2.2.1.length + p.2.2.2.length + 1) * (2 * W + 1) ^ max 1 (max a b)) := by
  let D := max 1 (max a b)
  let B := 2 * W + 1
  let M := B ^ D
  let N := (p.2.2.1.length + p.2.2.2.length + 1) * M
  have hB : 1 ≤ B := Nat.succ_pos _
  have hBM : B ≤ M := Nat.le_self_pow (by omega) _
  have hpow (e : ℕ) (he : e ≤ max a b) : B ^ max e 1 ≤ M :=
    Nat.pow_le_pow_right hB (max_le (he.trans (le_max_right _ _)) (le_max_left _ _))
  have hx := binaryIndexBudget_le encNat a 0 p.2.2.1 W (by simpa only [Nat.zero_add] using hn) ha
  have hy := binaryIndexBudget_le pendingGateEncoding b 0 p.2.2.2 W
    (by simpa only [Nat.zero_add] using hm) hg
  have hx' : binaryIndexBudget encNat a (0, p.2.2.1) ≤ 3 * N :=
    hx.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (hpow a (le_max_left _ _))))
  have hy' : binaryIndexBudget pendingGateEncoding b (0, p.2.2.2) ≤ 3 * N :=
    hy.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (hpow b (le_max_right _ _))))
  have hxs := length_encList_le encNat p.2.2.1 ha
  have hys := length_encList_le pendingGateEncoding p.2.2.2 hg
  have hxM := Nat.mul_le_mul_left p.2.2.1.length hBM
  have hyM := Nat.mul_le_mul_left p.2.2.2.length hBM
  change 2 * W + 1 ≤ M at hBM
  change p.2.2.1.length * (2 * W + 1) ≤ _ at hxM
  change p.2.2.2.length * (2 * W + 1) ≤ _ at hyM
  have henc : (gateLayerInputEncoding p).length ≤ 9 * N := by
    simp only [gateLayerInputEncoding, length_encPair]
    rw [show N = p.2.2.1.length * M + p.2.2.2.length * M + M by unfold N; ring]
    omega
  change _ ≤ 15 * N
  unfold indexGateLayerBudget
  omega

theorem circuitGateLayerIndexBudget_le (a b : ℕ)
    (C : SharedBinaryEncoderCircuit inputs outputs) (d layer : ℕ) (addresses : List ℕ)
    (ha : ∀ v ∈ addresses, v ∈ natSweepList C d) (W : ℕ)
    (hn : (encNat C.nNodes).length ≤ W) (hi : (encNat inputs).length ≤ W)
    (hd : (encNat d).length ≤ W) (hl : (encNat layer).length ≤ W)
    (hs : (encNat (natSweepList C d).length).length ≤ W)
    (hw : (encNat (2 * C.nNodes + 3 * addresses.length + 3)).length ≤ W) :
    let live := natSweepList C d
    let width := (encNat (2 * C.nNodes + 3 * addresses.length + 3)).length
    indexGateLayerBudget a b (layer, width, live, addresses.map (circuitPendingGate C d)) ≤
      15 * ((live.length + addresses.length + 1) * (20 * W + 29) ^ max 1 (max a b)) := by
  intro live width
  let gs := addresses.map (circuitPendingGate C d)
  have hW : W ≤ 10 * W + 14 := by omega
  have hbin : (encNat width).length ≤ W :=
    (length_encNat_le_of_lt_two_pow (Nat.lt_two_pow_self (n := width))).trans hw
  have hcount : (encNat gs.length).length ≤ W := by
    simp only [gs, List.length_map]
    exact (length_encNat_mono
      (by omega : addresses.length ≤ 2 * C.nNodes + 3 * addresses.length + 3)).trans hw
  have hg : ∀ g ∈ gs, (pendingGateEncoding g).length ≤ 10 * W + 14 := by
    intro g hg
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hg
    exact circuitPendingGate_width C d v (natSweepList_mem_lt C d (ha v hv)) W hn hi hd
  have hb := indexGateLayerBudget_le a b (layer, width, live, gs) (10 * W + 14)
    (hl.trans hW) (hbin.trans hW) (hs.trans hW) (hcount.trans hW)
    (fun v hv => ((length_encNat_mono (natSweepList_mem_lt C d hv).le).trans hn).trans hW) hg
  have he : 2 * (10 * W + 14) + 1 = 20 * W + 29 := by omega
  rw [he] at hb
  simpa only [gs, List.length_map] using hb

theorem prepareGateDepthLayerBudget_le (enc : σ ↪ List Bool) (d : ℕ)
    (p : GateDepthLayerInput σ) (W : ℕ)
    (hl : (encNat p.1).length ≤ W) (hw : (encNat p.2.1).length ≤ W)
    (hs : (enc p.2.2.2.1).length ≤ W)
    (ht : ∀ r ∈ p.2.2.1, (depthRouteResultEncoding r).length ≤ W)
    (hr : ∀ r ∈ p.2.2.2.2, (depthRouteResultEncoding r).length ≤ W) :
    prepareGateDepthLayerBudget enc d p ≤
      15 * ((p.2.2.1.length + p.2.2.2.2.length + 1) * (2 * W + 1) ^ max d 1) := by
  let L := p.2.2.1.length
  let K := p.2.2.2.2.length
  let B := 2 * W + 1
  let M := B ^ max d 1
  let N := (L + K + 1) * M
  have hB : 1 ≤ B := Nat.succ_pos _
  have hBM : B ≤ M := Nat.le_self_pow (by omega) _
  have ht' := length_encList_le depthRouteResultEncoding p.2.2.1 ht
  have hr' := length_encList_le depthRouteResultEncoding p.2.2.2.2 hr
  change _ ≤ L * (2 * W + 1) at ht'
  change _ ≤ K * (2 * W + 1) at hr'
  have hL := Nat.mul_le_mul_left L hBM
  have hK := Nat.mul_le_mul_left K hBM
  change L * (2 * W + 1) ≤ _ at hL
  change K * (2 * W + 1) ≤ _ at hK
  change 2 * W + 1 ≤ M at hBM
  have hN : N = L * M + K * M + M := by unfold N; ring
  have he : (gateDepthLayerEncoding enc p).length ≤ 10 * N := by
    simp only [gateDepthLayerEncoding, pendingDepthEncoding, length_encPair]
    rw [hN]
    omega
  have hp : (depthRoundRequestEncoding enc p.2.2.2).length ≤ N := by
    simp only [depthRoundRequestEncoding, length_encPair]
    rw [hN]
    omega
  have hwidth : depthRoundRequestWidth enc p.2.2.2 + 1 ≤ B := by
    have hm : listMax (fun e => (depthRouteResultEncoding e).length) p.2.2.2.2 ≤ W := listMax_le hr
    change (enc p.2.2.2.1).length +
      listMax (fun e => (depthRouteResultEncoding e).length) p.2.2.2.2 + 1 ≤ 2 * W + 1
    omega
  have hterm : (K + 1) * (depthRoundRequestWidth enc p.2.2.2 + 1) ^ d ≤ N := by
    unfold N
    exact Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left hwidth _).trans
      (Nat.pow_le_pow_right hB (le_max_left _ _)))
  have hpos : 1 ≤ N := by rw [hN]; omega
  change _ ≤ 15 * N
  unfold prepareGateDepthLayerBudget depthRoundRequestBudget
  change _ + (_ + (K + 1) * _ + 1) ≤ _
  omega

theorem circuitGateDepthLayerBudget_le (enc : σ ↪ List Bool) (lookup : σ × ℕ → EccNodeDescriptor)
    (a b c e f g h i j k : ℕ)
    (C : SharedBinaryEncoderCircuit inputs outputs) {d : ℕ}
    (hd : circuitDepth C ≤ d) (hp : 0 < d) (layer : ℕ)
    (s : σ) (addresses : List ℕ)
    (ha : ∀ v ∈ addresses, v ∈ natSweepList C d)
    (he : ∀ v, lookup (s, v) = circuitNodeDescriptor C v) (W : ℕ)
    (hn : (encNat C.nNodes).length ≤ W) (hi : (encNat inputs).length ≤ W)
    (hdepth : (encNat d).length ≤ W) (hl : (encNat layer).length ≤ W)
    (hs : (enc s).length ≤ W) (hcount : (encNat (natSweepList C d).length).length ≤ W)
    (hw : (encNat (2 * C.nNodes + 3 * addresses.length + 3)).length ≤ W) :
    let live := natSweepList C d
    let rows := fun vs : List ℕ => vs.map (fun v => (v, natDepthRelax C d v))
    let width := (encNat (2 * C.nNodes + 3 * addresses.length + 3)).length
    gateDepthLayerBudget enc lookup a b c e f g h i j k (layer, width, rows live, s, rows addresses) ≤
      230 * ((live.length + addresses.length + 1) * (2352 * W + 3461) ^
        max (max a 1) (max (max 1 (max b c))
          (max (max g 1) (max (max (max e 1 + 1) (max f 1))
            (max (max 1 (max h i)) (max (max j 1 + 1) (max k 1))))))) := by
  intro live rows width
  let p : GateDepthLayerInput σ := (layer, width, rows live, s, rows addresses)
  let q : GateLayerInput := (layer, width, live, addresses.map (circuitPendingGate C d))
  have hq : prepareGateDepthLayer lookup p = q := by
    have hr : pendingGatesFromDepth lookup (s, rows addresses) =
        addresses.map (circuitPendingGate C d) := by
      simp only [rows, pendingGatesFromDepth, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro v _
      simp [pendingGateFromDepth, circuitPendingGate, he]
    simp [p, q, prepareGateDepthLayer, rows, hr, List.map_map, Function.comp_def]
  have hrow (vs : List ℕ) (hv : ∀ v ∈ vs, v ∈ live) :
      ∀ r ∈ rows vs, (depthRouteResultEncoding r).length ≤ 3 * W + 1 := by
    intro r hr
    obtain ⟨v, hv', rfl⟩ := List.mem_map.mp hr
    have h₁ := (length_encNat_mono (natSweepList_mem_lt C d (hv v hv')).le).trans hn
    have h₂ := (length_encNat_mono (natDepthRelax_le_rounds C d v)).trans hdepth
    simp only [depthRouteResultEncoding, length_encPair, Prod.fst, Prod.snd]
    omega
  have hW : W ≤ 3 * W + 1 := by omega
  have hwidth : (encNat width).length ≤ W :=
    (length_encNat_le_of_lt_two_pow (Nat.lt_two_pow_self (n := width))).trans hw
  have hprep := prepareGateDepthLayerBudget_le enc a p (3 * W + 1)
    (hl.trans hW) (hwidth.trans hW) (hs.trans hW) (hrow live (fun _ h => h)) (hrow addresses ha)
  have hindex := circuitGateLayerIndexBudget_le b c C d layer addresses ha W hn hi hdepth hl hcount hw
  have hrender := circuitIndexedGateLayerBudget_le e f g h i j k C hd hp layer addresses ha W
    hn hi hdepth hl hcount hw
  let P := max a 1
  let I := max 1 (max b c)
  let R := max (max g 1) (max (max (max e 1 + 1) (max f 1))
    (max (max 1 (max h i)) (max (max j 1 + 1) (max k 1))))
  let D := max P (max I R)
  let B := 2352 * W + 3461
  let N := live.length + addresses.length + 1
  have hB : 1 ≤ B := by unfold B; omega
  have hpow (base exp : ℕ) (hb : base ≤ B) (hx : exp ≤ D) : base ^ exp ≤ B ^ D :=
    (Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right hB hx)
  have hprep' : prepareGateDepthLayerBudget enc a p ≤ 15 * (N * B ^ D) := by
    apply hprep.trans
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul
    · simp [p, rows, N]
    · exact hpow _ _ (by unfold B; omega) (le_max_left _ _)
  have hindex' : indexGateLayerBudget b c q ≤ 15 * (N * B ^ D) :=
    hindex.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (hpow _ _ (by unfold B; omega) ((le_max_left I R).trans (le_max_right P _)))))
  have hr' : indexedGateLayerBudget e f g h i j k (indexGateLayer q) ≤ 200 * (N * B ^ D) :=
    hrender.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (hpow _ _ le_rfl ((le_max_right I R).trans (le_max_right P _)))))
  change gateDepthLayerBudget enc lookup a b c e f g h i j k p ≤ 230 * (N * B ^ D)
  simp only [gateDepthLayerBudget, hq]
  omega

theorem gateProgramLoop_stateWidth (enc : σ ↪ List Bool)
    (C : SharedBinaryEncoderCircuit inputs outputs) {d : ℕ}
    (hd : circuitDepth C ≤ d) (hp : 0 < d)
    (lookup : σ × ℕ → EccNodeDescriptor) (s : σ)
    (he : ∀ v, lookup (s, v) = circuitNodeDescriptor C v)
    (W : ℕ) (hn : (encNat C.nNodes).length ≤ W) (hi : (encNat inputs).length ≤ W)
    (hdepth : (encNat d).length ≤ W) (hcontext : (enc s).length ≤ W)
    (hl : (encNat (inputs + (natSweepList C d).length + 4)).length ≤ W)
    (hw : (encNat (2 * C.nNodes + 3 * (natSweepList C d).length + 3)).length ≤ W)
    (j : ℕ) (hj : j ≤ d) :
    let live := natSweepList C d
    let table := live.map (fun v => (v, natDepthRelax C d v))
    let width := (encNat (2 * C.nNodes + 3 * live.length + 3)).length
    let state := (gateProgramLoopStep lookup)^[j] (0, width, table, s, [])
    (gateProgramLoopEncoding enc state).length ≤
      10 * W + 4 + 2 * live.length * (6 * W + 3) +
        j * (live.length + 1) * (10 * W + 8) := by
  intro live table width state
  have hrows : ∀ r ∈ table, (depthRouteResultEncoding r).length ≤ 3 * W + 1 := by
    intro r hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    have ha := (length_encNat_mono (natSweepList_mem_lt C d hv).le).trans hn
    have hb := (length_encNat_mono (natDepthRelax_le_rounds C d v)).trans hdepth
    simp only [depthRouteResultEncoding, length_encPair]
    omega
  have ht := length_encList_le depthRouteResultEncoding table hrows
  rw [show table.length = live.length by simp [table]] at ht
  have hwidth : (encNat width).length ≤ W :=
    (length_encNat_le_of_lt_two_pow (Nat.lt_two_pow_self (n := width))).trans hw
  have hidx := (length_encNat_mono hj).trans hdepth
  have hrec : (encList liveProgramRecordEncoding state.2.2.2.2).length ≤
      j * (live.length + 1) * (10 * (encNat (inputs + live.length + 4)).length + 8) := by
    simpa only [state, width, table, live, gateProgramLoop, clockedLoop, List.length_map] using
      gateProgramLoop_records_bound C hd hp lookup s he j
  have hrec' : (encList liveProgramRecordEncoding state.2.2.2.2).length ≤
      j * (live.length + 1) * (10 * W + 8) := by
    have hcap : (encNat (inputs + live.length + 4)).length ≤ W := hl
    exact hrec.trans (Nat.mul_le_mul_left _ (by omega))
  have hstate : state.1 = j ∧ state.2.1 = width ∧ state.2.2.1 = table ∧ state.2.2.2.1 = s := by
    simp only [state, gateProgramLoopStep_iterate, Nat.zero_add, and_self]
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hstate
  simp only [gateProgramLoopEncoding, length_encPair]
  rw [h₀, h₁, h₂, h₃]
  rw [show 2 * live.length * (6 * W + 3) =
    2 * (live.length * (2 * (3 * W + 1) + 1)) by ring]
  omega

theorem natSweepDepth_le_rounds (C : SharedBinaryEncoderCircuit inputs outputs) (d : ℕ) :
    natSweepDepth C d ≤ d := by
  unfold natSweepDepth
  generalize natOutputList C = vs
  induction vs with
  | nil => exact Nat.zero_le _
  | cons v vs ih => exact max_le (natDepthRelax_le_rounds C d v) ih

theorem circuitGateProgramLoopBudget_le (enc : σ ↪ List Bool) (lookup : σ × ℕ → EccNodeDescriptor)
    (a b c e f g h i j k : ℕ) (C : SharedBinaryEncoderCircuit inputs outputs) {d : ℕ}
    (hd : circuitDepth C ≤ d) (hp : 0 < d) (s : σ)
    (he : ∀ v, lookup (s, v) = circuitNodeDescriptor C v)
    (W : ℕ) (hn : (encNat C.nNodes).length ≤ W) (hi : (encNat inputs).length ≤ W)
    (hdepth : (encNat d).length ≤ W) (hs : (enc s).length ≤ W)
    (hcount : (encNat (natSweepList C d).length).length ≤ W)
    (hpos : (encNat (inputs + (natSweepList C d).length + 4)).length ≤ W)
    (hw : (encNat (2 * C.nNodes + 3 * (natSweepList C d).length + 3)).length ≤ W) :
    let live := natSweepList C d
    let table := live.map (fun v => (v, natDepthRelax C d v))
    let width := (encNat (2 * C.nNodes + 3 * live.length + 3)).length
    let p : GateProgramLoopState σ × ℕ := ((0, width, table, s, []), natSweepDepth C d)
    let stateBound := 10 * W + 4 + 2 * live.length * (6 * W + 3) +
      d * (live.length + 1) * (10 * W + 8)
    let layerBound := 230 * ((live.length + live.length + 1) * (2352 * W + 3461) ^
      max (max a 1) (max (max 1 (max b c))
        (max (max g 1) (max (max (max e 1 + 1) (max f 1))
          (max (max 1 (max h i)) (max (max j 1 + 1) (max k 1)))))))
    clockedLoopBudget (gateProgramLoopEncoding enc) (gateProgramLoopStep lookup)
      (fun q => (gateProgramLoopEncoding enc q).length +
        gateDepthLayerBudget enc lookup a b c e f g h i j k (gateProgramLoopLayer q)) p ≤
      (clockedLoopEncoding (gateProgramLoopEncoding enc) p).length +
        p.2 * (6 * stateBound + 2 * (stateBound + layerBound) + 3) + stateBound + 1 := by
  intro live table width p stateBound layerBound
  have hclock : p.2 ≤ d := natSweepDepth_le_rounds C d
  have hstate (r : ℕ) (hr : r ≤ p.2) :
      (gateProgramLoopEncoding enc ((gateProgramLoopStep lookup)^[r] p.1)).length ≤ stateBound := by
    have hb := gateProgramLoop_stateWidth enc C hd hp lookup s he W hn hi hdepth hs hpos hw r (hr.trans hclock)
    exact hb.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hr.trans hclock))) _)
  apply clockedLoopBudget_le _ _ _ p stateBound (stateBound + layerBound) hstate
  intro r hr
  have hidx := (length_encNat_mono (hr.le.trans hclock)).trans hdepth
  have hlayer : gateDepthLayerBudget enc lookup a b c e f g h i j k
      (gateProgramLoopLayer ((gateProgramLoopStep lookup)^[r] p.1)) ≤ layerBound := by
    change gateDepthLayerBudget enc lookup a b c e f g h i j k
      (gateProgramLoopLayer ((gateProgramLoopStep lookup)^[r] (0, width, table, s, []))) ≤ _
    rw [gateProgramLoopStep_iterate]
    simp only [gateProgramLoopLayer, Nat.zero_add]
    exact circuitGateDepthLayerBudget_le enc lookup a b c e f g h i j k C hd hp r s live
      (fun _ h => h) he W hn hi hdepth hidx hs hcount hw
  exact Nat.add_le_add (hstate r hr.le) hlayer

def packedOutputDepthRequest (base : ℕ) (p : ℕ × ℕ) : DepthRouteEntry :=
  depthRoundRequest (p.2 * base + p.1, p.1)

def unpackOutputDepthReply (base : ℕ) (p : ℕ × ℕ) : DepthReduceRecord :=
  (p.1 % base, p.2)

def packedOutputDepthEntries (base : ℕ) (table : List DepthReduceRecord)
    (addresses : List ℕ) : List DepthRouteEntry :=
  table.map depthRoundStored ++ (addresses.zipIdx 0).map (packedOutputDepthRequest base)

def packedOutputDepthRows (base width : ℕ) (table : List DepthReduceRecord)
    (addresses : List ℕ) : List DepthReduceRecord :=
  (depthRouteReturned (width, packedOutputDepthEntries base table addresses)).map
    (unpackOutputDepthReply base)

theorem packedOutputDepthRequest_unpacked (base a i depth : ℕ) (ha : a < base) :
    unpackOutputDepthReply base ((packedOutputDepthRequest base (a, i)).2, depth) =
      (a, depth) := by
  simp [unpackOutputDepthReply, packedOutputDepthRequest, depthRoundRequest, Nat.add_comm,
    Nat.mod_eq_of_lt ha]

theorem computableInPolyTime_packedOutputDepthRequest :
    ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => packedOutputDepthRequest p.1 p.2)
      (encPair encNat depthRouteResultEncoding) depthRouteEntryEncoding := by
  have hb := ComputableInPolyTime.fst encNat depthRouteResultEncoding
  have hr := ComputableInPolyTime.snd encNat depthRouteResultEncoding
  have ha := hr.fst'
  have hkey := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul.comp (hr.snd'.prod hb)) ha
  exact computableInPolyTime_depthRoundRequest.comp (hkey.prod ha)

theorem computableInPolyTime_unpackOutputDepthReply :
    ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) => unpackOutputDepthReply p.1 p.2)
      (encPair encNat depthRouteResultEncoding) depthRouteResultEncoding := by
  have hb := ComputableInPolyTime.fst encNat depthRouteResultEncoding
  have hr := ComputableInPolyTime.snd encNat depthRouteResultEncoding
  exact (ComputableInPolyTime.binary_mod' hr.fst' hb).prod hr.snd'

theorem packedOutputDepthReplies_perm (base width : ℕ) (live addresses : List ℕ) (depth : ℕ → ℕ)
    (ha : ∀ a ∈ addresses, a ∈ live)
    (hw : ∀ e ∈ (packedOutputDepthEntries base (live.map fun a => (a, depth a)) addresses).map Prod.fst,
      (encNat (depthFetchKey e)).length ≤ width) :
    (depthRouteReturnedInput (width, packedOutputDepthEntries base
      (live.map fun a => (a, depth a)) addresses)).2.Perm
        ((addresses.zipIdx 0).map fun e => (e.2 * base + e.1, depth e.1)) := by
  let p := (width, packedOutputDepthEntries base (live.map fun a => (a, depth a)) addresses)
  let expected := (addresses.zipIdx 0).map fun e => (e.2 * base + e.1, depth e.1)
  have hsource : p.2.map Prod.fst =
      live.map (fun a => (a, some (depth a))) ++ addresses.map (fun a => (a, none)) := by
    simp only [p, packedOutputDepthEntries, List.map_append, List.map_map, Function.comp_def,
      depthRoundStored, packedOutputDepthRequest, depthRoundRequest]
    have h := congrArg (List.map (fun a : ℕ => (a, (none : Option ℕ))))
      (gateRequests_zipIdx_addresses addresses 0)
    simp only [List.map_map, Function.comp_def] at h
    rw [h]
  have hv : ∀ a d, (a, some d) ∈ p.2.map Prod.fst → d = depth a := by
    intro a d hm
    rw [hsource, List.mem_append] at hm
    rcases hm with hm | hm
    · obtain ⟨_, _, he⟩ := List.mem_map.mp hm
      cases he
      rfl
    · obtain ⟨_, _, he⟩ := List.mem_map.mp hm
      cases he
  have hc : ∀ a, (a, none) ∈ p.2.map Prod.fst → (a, some (depth a)) ∈ p.2.map Prod.fst := by
    intro a hm
    rw [hsource, List.mem_append] at hm ⊢
    rcases hm with hm | hm
    · obtain ⟨_, _, he⟩ := List.mem_map.mp hm
      cases he
    · obtain ⟨v, hm, he⟩ := List.mem_map.mp hm
      cases he
      exact Or.inl (List.mem_map.mpr ⟨a, ha a hm, rfl⟩)
  have h := depthRouteReturnedInput_perm depth p hw hv hc
  simpa [p, expected, packedOutputDepthEntries, depthRoundStored,
    packedOutputDepthRequest, depthRoundRequest, List.filterMap_append, List.filterMap_map,
    Function.comp_def] using h

theorem packedOutputDepthRows_eq (base width : ℕ) (live addresses : List ℕ) (depth : ℕ → ℕ)
    (ha : ∀ a ∈ addresses, a ∈ live)
    (hb : ∀ a ∈ addresses, a < base)
    (hw : ∀ e ∈ (packedOutputDepthEntries base (live.map fun a => (a, depth a)) addresses).map Prod.fst,
      (encNat (depthFetchKey e)).length ≤ width)
    (hk : ∀ e ∈ addresses.zipIdx 0, (encNat (e.2 * base + e.1)).length ≤ width) :
    packedOutputDepthRows base width (live.map fun a => (a, depth a)) addresses =
      addresses.map (fun a => (a, depth a)) := by
  let p := (width, packedOutputDepthEntries base (live.map fun a => (a, depth a)) addresses)
  let expected := (addresses.zipIdx 0).map fun e => (e.2 * base + e.1, depth e.1)
  have hperm : (depthRouteReturned p).Perm expected :=
    (depthReturnSorted_perm (depthRouteReturnedInput p)).trans
      (packedOutputDepthReplies_perm base width live addresses depth ha hw)
  have horder : expected.Pairwise (fun a b => a.1 < b.1) := by
    rw [show expected = (addresses.zipIdx 0).map _ from rfl, List.pairwise_map]
    apply (gateLayer_zipIdx_order addresses 0).imp_of_mem
    intro x y hx hy hxy
    have hlt := hb x.1 (List.fst_mem_of_mem_zipIdx hx)
    have hmul := Nat.mul_le_mul_right base (Nat.succ_le_of_lt hxy)
    rw [Nat.succ_mul] at hmul
    change x.2 * base + x.1 < y.2 * base + y.1
    omega
  have hsorted : (depthRouteReturned p).Pairwise (fun a b => a.1 ≤ b.1) := by
    apply depthReturnSorted_order
    intro e hm
    have he := (depthReturnSorted_perm (depthRouteReturnedInput p)).mem_iff.mpr hm
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mp he)
    exact hk r hr
  have hnodup : (expected.map Prod.fst).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    exact horder.imp Nat.ne_of_lt
  have hstrict := (hperm.map Prod.fst).nodup_iff.mpr hnodup
  unfold List.Nodup at hstrict
  rw [List.pairwise_map] at hstrict
  have heq := List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => (Nat.lt_asymm h₁ h₂).elim)
    ((hsorted.and hstrict).imp fun h => Nat.lt_of_le_of_ne h.1 h.2) horder hperm
  change (depthRouteReturned p).map (unpackOutputDepthReply base) = _
  rw [heq]
  have hmap : expected.map (unpackOutputDepthReply base) =
      (addresses.zipIdx 0).map (fun e => (e.1, depth e.1)) := by
    simp only [expected, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro e hm
    exact packedOutputDepthRequest_unpacked base e.1 e.2 _ (hb _ (List.fst_mem_of_mem_zipIdx hm))
  rw [hmap]
  simpa only [List.map_map, Function.comp_def] using
    congrArg (List.map (fun a => (a, depth a))) (gateRequests_zipIdx_addresses addresses 0)

def scopedRecordMapBudget (enc : σ ↪ List Bool) (row : α ↪ List Bool) (d : ℕ)
    (p : σ × List α) : ℕ :=
  (encPair enc (encList row) p).length + (p.2.length + 1) *
    ((enc p.1).length + listMax (fun r => (row r).length) p.2 + 1) ^ d + 1

theorem scopedRecordMapBudget_le {α : Type} (enc : σ ↪ List Bool) (row : α ↪ List Bool) (d W : ℕ)
    (p : σ × List α) (hs : (enc p.1).length ≤ W)
    (hr : ∀ r ∈ p.2, (row r).length ≤ W) :
    scopedRecordMapBudget enc row d p ≤
      2 * W + 2 + p.2.length * (2 * W + 1) + (p.2.length + 1) * (2 * W + 1) ^ d := by
  have hm : listMax (fun r => (row r).length) p.2 ≤ W := listMax_le hr
  have hwidth : (enc p.1).length + listMax (fun r => (row r).length) p.2 + 1 ≤ 2 * W + 1 := by
    omega
  have hp := Nat.mul_le_mul_left (p.2.length + 1) (Nat.pow_le_pow_left hwidth d)
  have hl := length_encList_le row p.2 hr
  simp only [scopedRecordMapBudget, length_encPair]
  omega

theorem computableInO_scopedRecordMap {σ α β : Type}
    {enc : σ ↪ List Bool} {row : α ↪ List Bool} {out : β ↪ List Bool}
    {f : σ × α → β} (hf : ComputableInPolyTime f (encPair enc row) out) :
    ∃ d : ℕ, ComputableInO (fun p : σ × List α => p.2.map (fun x => f (p.1, x)))
      (encPair enc (encList row)) (encList out)
      (scopedRecordMapBudget enc row d) (scopedRecordMapBudget enc row d) := by
  let E := encPair enc (encList row)
  let W := fun p : σ × List α => (enc p.1).length + listMax (fun r => (row r).length) p.2
  have hsingle : ComputableInDegree (fun b : β => [b]) out (encList out) 1 1 :=
    .of_frame fun _ => by rw [encList_cons, encList_nil, List.append_nil]
  obtain ⟨c, d, h⟩ := ComputableInTimeAndSpace.streamFold_pair_list (encIn := E)
    Prod.fst Prod.snd (fun _ => rfl) (ComputableInPolyTime.fst enc row)
    (hsingle.computableInPolyTime.comp hf)
    (g := fun p : σ × List α => p.2.map (fun x => f (p.1, x)))
    (fun ⟨s, xs⟩ => by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        rw [List.map_cons, encList_cons, streamEmit, ← ih]
        simp only [Function.comp_apply, encList_cons, encList_nil, List.append_nil])
    (lMax := W)
    (fun p j _ => by
      have h : streamState p.1 (Prod.fst : σ × α → σ) p.2 j = p.1 := by
        unfold streamState
        induction p.2.take j with
        | nil => rfl
        | cons _ _ ih => exact ih
      rw [h]
      exact Nat.le_add_right _ _)
    (fun _ _ hj => (le_listMax (f := fun r => (row r).length) (List.getElem_mem hj)).trans
      (Nat.le_add_left _ _))
  refine ⟨d, ComputableInO.of_bounds h c
    (fun _ => Nat.mul_le_mul_left _ (Nat.le_succ _)) ?_ ?_⟩
  · intro p
    apply Nat.mul_le_mul_left
    have hm := Nat.le_mul_of_pos_left ((W p + 1) ^ d) (Nat.succ_pos p.2.length)
    simp only [Nat.succ_eq_add_one] at hm
    change (W p + 1) ^ d + 1 ≤
      (E p).length + (p.2.length + 1) * (W p + 1) ^ d + 1 + 1
    omega
  · exact fun p => (h.length_le p).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

theorem computableInO_packedOutputDepthRequests :
    ∃ d : ℕ, ComputableInO
      (fun p : ℕ × List (ℕ × ℕ) => p.2.map (packedOutputDepthRequest p.1))
      (encPair encNat (encList depthRouteResultEncoding)) (encList depthRouteEntryEncoding)
      (scopedRecordMapBudget encNat depthRouteResultEncoding d)
      (scopedRecordMapBudget encNat depthRouteResultEncoding d) :=
  computableInO_scopedRecordMap computableInPolyTime_packedOutputDepthRequest

theorem computableInO_unpackOutputDepthReplies :
    ∃ d : ℕ, ComputableInO
      (fun p : ℕ × List (ℕ × ℕ) => p.2.map (unpackOutputDepthReply p.1))
      (encPair encNat (encList depthRouteResultEncoding)) (encList depthRouteResultEncoding)
      (scopedRecordMapBudget encNat depthRouteResultEncoding d)
      (scopedRecordMapBudget encNat depthRouteResultEncoding d) :=
  computableInO_scopedRecordMap computableInPolyTime_unpackOutputDepthReply

abbrev IndexedOutputDepthInput := ℕ × ℕ × List DepthReduceRecord × List (ℕ × ℕ)
abbrev indexedOutputDepthEncoding := encPair encNat (encPair encNat
  (encPair (encList depthRouteResultEncoding) (encList depthRouteResultEncoding)))

def indexedOutputDepthJoin (p : IndexedOutputDepthInput) : ℕ × List DepthRouteEntry :=
  (p.2.1, p.2.2.1.map depthRoundStored ++ p.2.2.2.map (packedOutputDepthRequest p.1))

def indexedOutputDepthJoinBudget (a b : ℕ) (p : IndexedOutputDepthInput) : ℕ :=
  (indexedOutputDepthEncoding p).length +
    recordMapBudget depthRouteResultEncoding a p.2.2.1 +
    scopedRecordMapBudget encNat depthRouteResultEncoding b (p.1, p.2.2.2)

theorem indexedOutputDepthJoinBudget_le (a b W : ℕ) (p : IndexedOutputDepthInput)
    (hb : (encNat p.1).length ≤ W) (hw : (encNat p.2.1).length ≤ W)
    (ht : ∀ r ∈ p.2.2.1, (depthRouteResultEncoding r).length ≤ W)
    (ho : ∀ r ∈ p.2.2.2, (depthRouteResultEncoding r).length ≤ W) :
    indexedOutputDepthJoinBudget a b p ≤
      6 * W + 5 + 2 * (p.2.2.1.length * (2 * W + 1)) + 2 * (p.2.2.2.length * (2 * W + 1)) +
        3 * ((p.2.2.1.length + 1) * (W + 1) ^ max a 1) + (p.2.2.2.length + 1) * (2 * W + 1) ^ b := by
  have hl := length_encList_le depthRouteResultEncoding p.2.2.1 ht
  have hr := length_encList_le depthRouteResultEncoding p.2.2.2 ho
  have hs := recordMapBudget_le depthRouteResultEncoding a p.2.2.1 (Nat.succ_pos W)
    (fun r h => Nat.succ_le_succ (ht r h))
  have hq := scopedRecordMapBudget_le encNat depthRouteResultEncoding b W (p.1, p.2.2.2) hb ho
  change scopedRecordMapBudget encNat depthRouteResultEncoding b (p.1, p.2.2.2) ≤
    2 * W + 2 + p.2.2.2.length * (2 * W + 1) + (p.2.2.2.length + 1) * (2 * W + 1) ^ b at hq
  change recordMapBudget depthRouteResultEncoding a p.2.2.1 ≤
    3 * ((p.2.2.1.length + 1) * (W + 1) ^ max a 1) at hs
  simp only [indexedOutputDepthJoinBudget, indexedOutputDepthEncoding, length_encPair]
  omega

theorem computableInO_indexedOutputDepthJoin :
    ∃ a b : ℕ, ComputableInO indexedOutputDepthJoin indexedOutputDepthEncoding depthRouteSortEncoding
      (indexedOutputDepthJoinBudget a b) (indexedOutputDepthJoinBudget a b) := by
  obtain ⟨a, hs⟩ := computableInO_mapRecords computableInPolyTime_depthRoundStored
  obtain ⟨b, hr⟩ := computableInO_packedOutputDepthRequests
  let R := encPair encNat (encPair (encList depthRouteResultEncoding) (encList depthRouteResultEncoding))
  have hb := ComputableInO.fst encNat R
  have hp := ComputableInO.snd encNat R
  have htable := hs.comp' hp.snd'.fst'
  have hreq := hr.comp' (hb.prod hp.snd'.snd')
  refine ⟨a, b, (hp.fst'.prod (htable.listAppend' hreq)).mono 5 (fun _ => ?_) (fun _ => ?_)⟩
  all_goals simp only [indexedOutputDepthJoinBudget, indexedOutputDepthEncoding, R]; omega

def indexedOutputDepthReplies (p : IndexedOutputDepthInput) : ℕ × List (ℕ × ℕ) :=
  (p.1, depthRouteReturned (indexedOutputDepthJoin p))

def indexedOutputDepthRows (p : IndexedOutputDepthInput) : List DepthReduceRecord :=
  let r := indexedOutputDepthReplies p
  r.2.map (unpackOutputDepthReply r.1)

def indexedOutputDepthBudget (a b c d e f : ℕ) (p : IndexedOutputDepthInput) : ℕ :=
  (indexedOutputDepthEncoding p).length + indexedOutputDepthJoinBudget a b p +
    depthRouteReturnedBudget c d e (indexedOutputDepthJoin p) +
    scopedRecordMapBudget encNat depthRouteResultEncoding f (indexedOutputDepthReplies p)

theorem depthRouteReturnedBudget_le (a b c W : ℕ) (p : ℕ × List DepthRouteEntry)
    (hw : p.1 ≤ W)
    (hr : ∀ r ∈ p.2, (depthRouteEntryEncoding r).length ≤ W)
    (hk : ∀ r ∈ p.2, (encNat (depthFetchKey r.1)).length ≤ W)
    (hout : ∀ r ∈ (depthRouteReturnedInput p).2, (depthRouteResultEncoding r).length ≤ W)
    (hkey : ∀ r ∈ (depthRouteReturnedInput p).2, (encNat r.1).length ≤ W) :
    depthRouteReturnedBudget a b c p ≤
      35 * ((p.2.length + 1) * (4 * W + 5) ^ max (max a 1 + 1) (max b 1)) +
        10 * (((depthRouteReturnedInput p).2.length + 1) * (4 * W + 5) ^ (max c 1 + 1)) := by
  have hfetch := depthRouteFetchBudget_le a b p W hw hr hk
  have hsort := binaryKeyRadixBudget_le depthRouteResultEncoding Prod.fst c
    (depthRouteReturnedInput p) W hw hout hkey
  exact Nat.add_le_add hfetch hsort

theorem computableInO_indexedOutputDepthRows :
    ∃ a b c d e f : ℕ, ComputableInO indexedOutputDepthRows indexedOutputDepthEncoding
      (encList depthRouteResultEncoding) (indexedOutputDepthBudget a b c d e f)
      (indexedOutputDepthBudget a b c d e f) := by
  obtain ⟨a, b, hj⟩ := computableInO_indexedOutputDepthJoin
  obtain ⟨c, d, e, hf⟩ := computableInO_depthRouteReturned
  obtain ⟨f, hu⟩ := computableInO_unpackOutputDepthReplies
  let R := encPair encNat (encPair (encList depthRouteResultEncoding) (encList depthRouteResultEncoding))
  have hi := (ComputableInO.fst encNat R).prod (hf.comp' hj)
  refine ⟨a, b, c, d, e, f, (hu.comp' hi).mono 1 (fun _ => ?_) (fun _ => ?_)⟩
  all_goals simp only [indexedOutputDepthBudget, indexedOutputDepthReplies, indexedOutputDepthEncoding, R]; omega

theorem indexedOutputDepthRows_eq (base width : ℕ) (table : List DepthReduceRecord)
    (addresses : List ℕ) :
    indexedOutputDepthRows (base, width, table, addresses.zipIdx 0) =
      packedOutputDepthRows base width table addresses := rfl

def packedOutputDepthWidth (base count : ℕ) : ℕ :=
  (encNat ((count + 3) * base + 1)).length

theorem packedOutputDepthSourceWidth_circuit (C : SharedBinaryEncoderCircuit inputs outputs) (d : ℕ) :
    let base := C.nNodes + 1
    let width := packedOutputDepthWidth base (natOutputList C).length
    ∀ e ∈ (packedOutputDepthEntries base
      ((natSweepList C d).map fun v => (v, natDepthRelax C d v)) (natOutputList C)).map Prod.fst,
      (encNat (depthFetchKey e)).length ≤ width := by
  intro base width e he
  ·
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
    have hm : r.1.1 ∈ natSweepList C d := by
      rcases List.mem_append.mp hr with h | h
      · obtain ⟨entry, hm, he⟩ := List.mem_map.mp h
        obtain ⟨v, hv, hv'⟩ := List.mem_map.mp hm
        rw [← he, ← hv']
        exact hv
      · obtain ⟨g, hm, rfl⟩ := List.mem_map.mp h
        exact natSweepList_contains_outputs C d _ (List.fst_mem_of_mem_zipIdx hm)
    have ha := natSweepList_mem_lt C d hm
    have hmul := Nat.mul_le_mul_right base (show 2 ≤ (natOutputList C).length + 3 by omega)
    apply length_encNat_mono
    unfold depthFetchKey base at *
    split <;> omega

theorem packedOutputDepthDestinationWidth_circuit (C : SharedBinaryEncoderCircuit inputs outputs) (d : ℕ) :
    let base := C.nNodes + 1
    let width := packedOutputDepthWidth base (natOutputList C).length
    ∀ e ∈ (natOutputList C).zipIdx 0, (encNat (e.2 * base + e.1)).length ≤ width := by
  intro base width e he
  ·
    have hidx := (List.mem_zipIdx' (show (e.1, e.2) ∈ _ from he)).1
    have haddr := (natSweepList_mem_lt C d
      (natSweepList_contains_outputs C d e.1 (List.fst_mem_of_mem_zipIdx he))).trans (Nat.lt_succ_self _)
    have hm := Nat.mul_le_mul_right base (show e.2 + 1 ≤ (natOutputList C).length + 3 by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm
    exact length_encNat_mono (by omega)

theorem packedOutputDepthRows_circuit (C : SharedBinaryEncoderCircuit inputs outputs) (d : ℕ) :
    let base := C.nNodes + 1
    let width := packedOutputDepthWidth base (natOutputList C).length
    packedOutputDepthRows base width
      ((natSweepList C d).map (fun v => (v, natDepthRelax C d v))) (natOutputList C) =
      (natOutputList C).map (fun v => (v, natDepthRelax C d v)) := by
  intro base width
  apply packedOutputDepthRows_eq base width _ _ _ (natSweepList_contains_outputs C d)
  · exact fun v hv => (natSweepList_mem_lt C d
      (natSweepList_contains_outputs C d v hv)).trans (Nat.lt_succ_self _)
  · exact packedOutputDepthSourceWidth_circuit C d
  · exact packedOutputDepthDestinationWidth_circuit C d

theorem packedOutputDepthReplies_circuit_width (C : SharedBinaryEncoderCircuit inputs outputs)
    (d W : ℕ) (hd : (encNat d).length ≤ W)
    (hw : packedOutputDepthWidth (C.nNodes + 1) (natOutputList C).length ≤ W) :
    let base := C.nNodes + 1
    let width := packedOutputDepthWidth base (natOutputList C).length
    let rows := (depthRouteReturnedInput (width, packedOutputDepthEntries base
      ((natSweepList C d).map fun v => (v, natDepthRelax C d v)) (natOutputList C))).2
    rows.length = outputs ∧ ∀ r ∈ rows,
      (encNat r.1).length ≤ W ∧ (depthRouteResultEncoding r).length ≤ 3 * W + 1 := by
  intro base width rows
  have hp := packedOutputDepthReplies_perm base width (natSweepList C d) (natOutputList C)
    (natDepthRelax C d) (natSweepList_contains_outputs C d) (packedOutputDepthSourceWidth_circuit C d)
  constructor
  · have hlen := hp.length_eq
    change rows.length = _ at hlen
    simpa only [List.length_map, List.length_zipIdx, natOutputList, List.length_ofFn] using hlen
  · intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hr)
    have hk := (packedOutputDepthDestinationWidth_circuit C d e he).trans hw
    have hv := (length_encNat_mono (natDepthRelax_le_rounds C d e.1)).trans hd
    refine ⟨hk, ?_⟩
    simp only [depthRouteResultEncoding, length_encPair]
    change (encNat (e.2 * base + e.1)).length ≤ W at hk
    omega

theorem packedOutputDepthEntries_circuit_width (C : SharedBinaryEncoderCircuit inputs outputs)
    (d W : ℕ) (hn : (encNat C.nNodes).length ≤ W) (hd : (encNat d).length ≤ W)
    (hw : packedOutputDepthWidth (C.nNodes + 1) (natOutputList C).length ≤ W) :
    let live := natSweepList C d
    let rows := packedOutputDepthEntries (C.nNodes + 1)
      (live.map fun v => (v, natDepthRelax C d v)) (natOutputList C)
    rows.length = live.length + outputs ∧ ∀ r ∈ rows,
      (encNat (depthFetchKey r.1)).length ≤ W ∧ (depthRouteEntryEncoding r).length ≤ 6 * W + 5 := by
  intro live rows
  constructor
  · simp [rows, packedOutputDepthEntries, natOutputList]
  · intro r hr
    refine ⟨(packedOutputDepthSourceWidth_circuit C d r.1 (List.mem_map_of_mem hr)).trans hw, ?_⟩
    change r ∈ (live.map fun v => (v, natDepthRelax C d v)).map depthRoundStored ++
      ((natOutputList C).zipIdx 0).map (packedOutputDepthRequest (C.nNodes + 1)) at hr
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨entry, he, rfl⟩ := List.mem_map.mp h
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
      have ha := (length_encNat_mono (natSweepList_mem_lt C d hv).le).trans hn
      have hb := (length_encNat_mono (natDepthRelax_le_rounds C d v)).trans hd
      simp only [depthRoundStored, depthRouteEntryEncoding, depthFetchEntryEncoding, length_encPair,
        encOption_some, List.length_cons]
      have hz : (encNat 0).length = 0 := rfl
      omega
    · obtain ⟨entry, he, rfl⟩ := List.mem_map.mp h
      have ha := (length_encNat_mono (natSweepList_mem_lt C d
        (natSweepList_contains_outputs C d _ (List.fst_mem_of_mem_zipIdx he))).le).trans hn
      have hb := (packedOutputDepthDestinationWidth_circuit C d entry he).trans hw
      change (encNat (entry.2 * (C.nNodes + 1) + entry.1)).length ≤ W at hb
      simp only [packedOutputDepthRequest, depthRoundRequest, depthRouteEntryEncoding,
        depthFetchEntryEncoding, length_encPair, encOption_none, List.length_nil]
      omega

theorem packedOutputDepthReturnedBudget_circuit_le (C : SharedBinaryEncoderCircuit inputs outputs)
    (d W a b c : ℕ) (hn : (encNat C.nNodes).length ≤ W) (hd : (encNat d).length ≤ W)
    (hw : packedOutputDepthWidth (C.nNodes + 1) (natOutputList C).length ≤ W) :
    let live := natSweepList C d
    let B := 6 * W + 5
    let p := (packedOutputDepthWidth (C.nNodes + 1) (natOutputList C).length,
      packedOutputDepthEntries (C.nNodes + 1) (live.map fun v => (v, natDepthRelax C d v)) (natOutputList C))
    depthRouteReturnedBudget a b c p ≤
      35 * ((live.length + outputs + 1) * (4 * B + 5) ^ max (max a 1 + 1) (max b 1)) +
        10 * ((outputs + 1) * (4 * B + 5) ^ (max c 1 + 1)) := by
  intro live B p
  obtain ⟨hcount, hr⟩ := packedOutputDepthEntries_circuit_width C d W hn hd hw
  obtain ⟨houtcount, hout⟩ := packedOutputDepthReplies_circuit_width C d W hd hw
  have hWB : W ≤ B := by dsimp [B]; omega
  have hRB : 3 * W + 1 ≤ B := by dsimp [B]; omega
  have h := depthRouteReturnedBudget_le a b c B p (hw.trans hWB)
    (fun r hmem => (hr r hmem).2) (fun r hmem => (hr r hmem).1.trans hWB)
    (fun r hmem => (hout r hmem).2.trans hRB) (fun r hmem => (hout r hmem).1.trans hWB)
  change p.2.length = live.length + outputs at hcount
  change (depthRouteReturnedInput p).2.length = outputs at houtcount
  rwa [hcount, houtcount] at h

def packedGateProgramFromDepth (nodeCount : ℕ) (lookup : σ × ℕ → EccNodeDescriptor) (s : σ)
    (table : List DepthReduceRecord) (outputs : List ℕ) : List LiveProgramRecord :=
  let out := packedOutputDepthRows (nodeCount + 1)
    (packedOutputDepthWidth (nodeCount + 1) outputs.length) table outputs
  let depth := (out.map Prod.snd).foldr max 0
  let liveWidth := (encNat (2 * nodeCount + 3 * table.length + 3)).length
  let lastWidth := (encNat (2 * nodeCount + 3 * out.length + 3)).length
  let state := gateProgramLoop lookup ((0, liveWidth, table, s, []), depth)
  state.2.2.2.2 ++ gateDepthLayerRecords lookup (depth, lastWidth, table, s, out)

theorem packedGateProgramFromDepth_eq (C : SharedBinaryEncoderCircuit inputs outputs)
    (d : ℕ) (lookup : σ × ℕ → EccNodeDescriptor) (s : σ)
    (he : ∀ v, lookup (s, v) = circuitNodeDescriptor C v) :
    packedGateProgramFromDepth C.nNodes lookup s
      ((natSweepList C d).map (fun v => (v, natDepthRelax C d v))) (natOutputList C) =
      circuitGateProgramRecords C d := by
  rw [← gateProgramFromDepth_eq C d lookup s he, gateProgramFromDepth_loop]
  simp only [packedGateProgramFromDepth, packedOutputDepthRows_circuit, outputDepthRows_width]

abbrev OutputDepthInput := ℕ × ℕ × List DepthReduceRecord × List ℕ
abbrev outputDepthInputEncoding := encPair encNat (encPair encNat
  (encPair (encList depthRouteResultEncoding) (encList encNat)))

def indexOutputDepth (p : OutputDepthInput) : IndexedOutputDepthInput :=
  (p.1, p.2.1, p.2.2.1, p.2.2.2.zipIdx 0)

def circuitIndexedOutputDepthBound (n m W a b c d e f : ℕ) : ℕ :=
  let B := 3 * W + 1
  let R := 6 * W + 5
  (4 * B + 3 + 2 * (n * (2 * B + 1)) + m * (2 * B + 1)) +
  (6 * B + 5 + 2 * (n * (2 * B + 1)) + 2 * (m * (2 * B + 1)) +
    3 * ((n + 1) * (B + 1) ^ max a 1) + (m + 1) * (2 * B + 1) ^ b) +
  (35 * ((n + m + 1) * (4 * R + 5) ^ max (max c 1 + 1) (max d 1)) +
    10 * ((m + 1) * (4 * R + 5) ^ (max e 1 + 1))) +
  (2 * B + 2 + m * (2 * B + 1) + (m + 1) * (2 * B + 1) ^ f)

theorem indexedOutputDepthBudget_circuit_le (C : SharedBinaryEncoderCircuit inputs outputs)
    (rounds W a b c d e f : ℕ) (hn : (encNat (C.nNodes + 1)).length ≤ W)
    (hd : (encNat rounds).length ≤ W) (ho : (encNat outputs).length ≤ W)
    (hw : packedOutputDepthWidth (C.nNodes + 1) (natOutputList C).length ≤ W) :
    let base := C.nNodes + 1
    let width := packedOutputDepthWidth base (natOutputList C).length
    let live := natSweepList C rounds
    let table := live.map fun v => (v, natDepthRelax C rounds v)
    indexedOutputDepthBudget a b c d e f (indexOutputDepth (base, width, table, natOutputList C)) ≤
      circuitIndexedOutputDepthBound live.length outputs W a b c d e f := by
  intro base width live table
  let B := 3 * W + 1
  let is := (natOutputList C).zipIdx 0
  let p : IndexedOutputDepthInput := (base, width, table, is)
  let q := indexedOutputDepthJoin p
  let rs := indexedOutputDepthReplies p
  have hWB : W ≤ B := by dsimp [B]; omega
  have hn' : (encNat C.nNodes).length ≤ W :=
    (length_encNat_mono (Nat.le_succ _)).trans hn
  have hwn : (encNat width).length ≤ B :=
    ((length_encNat_le_of_lt_two_pow (Nat.lt_two_pow_self (n := width))).trans hw).trans hWB
  have htab : ∀ r ∈ table, (depthRouteResultEncoding r).length ≤ B := by
    intro r hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    have hv' := (length_encNat_mono (natSweepList_mem_lt C rounds hv).le).trans hn'
    have hd' := (length_encNat_mono (natDepthRelax_le_rounds C rounds v)).trans hd
    change (depthRouteResultEncoding (v, natDepthRelax C rounds v)).length ≤ 3 * W + 1
    simp only [depthRouteResultEncoding, length_encPair]
    omega
  have hos : (natOutputList C).length = outputs := by simp [natOutputList]
  have his : ∀ r ∈ is, (depthRouteResultEncoding r).length ≤ B := by
    intro r hr
    have hmem := natSweepList_contains_outputs C rounds _ (List.fst_mem_of_mem_zipIdx hr)
    have hv := (length_encNat_mono (natSweepList_mem_lt C rounds hmem).le).trans hn'
    have hi := (List.mem_zipIdx' hr).1.le
    rw [hos] at hi
    have hi' := (length_encNat_mono hi).trans ho
    simp only [B, depthRouteResultEncoding, length_encPair]
    omega
  have hin := indexedOutputDepthJoinBudget_le a b B p (hn.trans hWB) hwn htab his
  have hret := packedOutputDepthReturnedBudget_circuit_le C rounds W c d e hn' hd hw
  obtain ⟨hcount, hrows⟩ := packedOutputDepthReplies_circuit_width C rounds W hd hw
  have hlen : rs.2.length = outputs := (depthReturnSorted_perm (depthRouteReturnedInput q)).length_eq.trans hcount
  have hdecode := scopedRecordMapBudget_le encNat depthRouteResultEncoding f B rs (hn.trans hWB)
    (fun r hr => (hrows r ((depthReturnSorted_perm (depthRouteReturnedInput q)).mem_iff.mp hr)).2)
  have ht := length_encList_le depthRouteResultEncoding table htab
  have hi := length_encList_le depthRouteResultEncoding is his
  have htl : table.length = live.length := List.length_map _
  have hil : is.length = outputs := List.length_zipIdx.trans hos
  have hbits : (indexedOutputDepthEncoding p).length ≤
      4 * B + 3 + 2 * (live.length * (2 * B + 1)) + outputs * (2 * B + 1) := by
    rw [htl] at ht
    rw [hil] at hi
    change (encNat base).length ≤ W at hn
    simp only [indexedOutputDepthEncoding, p, length_encPair]
    omega
  change indexedOutputDepthBudget a b c d e f p ≤ _
  unfold indexedOutputDepthBudget circuitIndexedOutputDepthBound
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · apply Nat.add_le_add hbits
      change indexedOutputDepthJoinBudget a b p ≤ _ at hin
      simpa only [p, Prod.snd, htl, hil] using hin
    · exact hret
  · rwa [hlen] at hdecode

def indexOutputDepthBudget (g : ℕ) (p : OutputDepthInput) : ℕ :=
  (outputDepthInputEncoding p).length + binaryIndexBudget encNat g (0, p.2.2.2)

theorem indexOutputDepthBudget_le (g W : ℕ) (p : OutputDepthInput)
    (hb : (encNat p.1).length ≤ W) (hw : (encNat p.2.1).length ≤ W)
    (ht : ∀ r ∈ p.2.2.1, (depthRouteResultEncoding r).length ≤ W)
    (ho : ∀ r ∈ p.2.2.2, (encNat r).length ≤ W)
    (hn : (encNat p.2.2.2.length).length ≤ W) :
    indexOutputDepthBudget g p ≤
      4 * W + 3 + 2 * (p.2.2.1.length * (2 * W + 1)) + p.2.2.2.length * (2 * W + 1) +
        3 * ((p.2.2.2.length + 1) * (2 * W + 1) ^ max g 1) := by
  have hi := binaryIndexBudget_le encNat g 0 p.2.2.2 W (by simpa only [Nat.zero_add] using hn) ho
  have ht' := length_encList_le depthRouteResultEncoding p.2.2.1 ht
  have ho' := length_encList_le encNat p.2.2.2 ho
  simp only [indexOutputDepthBudget, outputDepthInputEncoding, length_encPair]
  omega

theorem computableInO_indexOutputDepth :
    ∃ g : ℕ, ComputableInO indexOutputDepth outputDepthInputEncoding indexedOutputDepthEncoding
      (indexOutputDepthBudget g) (indexOutputDepthBudget g) := by
  obtain ⟨g, hi⟩ := computableInO_binaryIndex encNat
  let R := encPair encNat (encPair (encList depthRouteResultEncoding) (encList encNat))
  have hb := ComputableInO.fst encNat R
  have hr := ComputableInO.snd encNat R
  have hzero := ComputableInO.const (encIn := outputDepthInputEncoding) (encMid := encNat) 0
  have hidx := hi.comp' (hzero.prod hr.snd'.snd')
  refine ⟨g, (hb.prod (hr.fst'.prod (hr.snd'.fst'.prod hidx))).mono 6 (fun _ => ?_) (fun _ => ?_)⟩
  all_goals simp only [indexOutputDepthBudget, outputDepthInputEncoding, R]; omega

theorem computableInO_packedOutputDepthRows :
    ∃ a b c d e f g : ℕ,
      let cost := fun p => indexOutputDepthBudget g p + indexedOutputDepthBudget a b c d e f (indexOutputDepth p)
      ComputableInO (fun p : OutputDepthInput => packedOutputDepthRows p.1 p.2.1 p.2.2.1 p.2.2.2)
        outputDepthInputEncoding (encList depthRouteResultEncoding) cost cost := by
  obtain ⟨g, hi⟩ := computableInO_indexOutputDepth
  obtain ⟨a, b, c, d, e, f, hr⟩ := computableInO_indexedOutputDepthRows
  refine ⟨a, b, c, d, e, f, g, (hr.comp' hi).of_enc_eq ?_⟩
  intro p
  exact congrArg (encList depthRouteResultEncoding)
    (indexedOutputDepthRows_eq p.1 p.2.1 p.2.2.1 p.2.2.2).symm

abbrev OutputDepthScanRow := Option DepthReduceRecord
abbrev outputDepthScanRowEncoding := encOption depthRouteResultEncoding
abbrev outputDepthScanEncoding := encPair encNat (encList outputDepthScanRowEncoding)

def outputDepthScanNext (p : ℕ × OutputDepthScanRow) : ℕ :=
  max p.1 (p.2.getD (0, 0)).2

def outputDepthScanEmit (p : ℕ × OutputDepthScanRow) : List ℕ :=
  if p.2.isSome then [] else [p.1]

def outputDepthScan (p : ℕ × List OutputDepthScanRow) : List ℕ :=
  (List.scanl (fun s r => outputDepthScanNext (s, r)) p.1 p.2).zip p.2 |>.flatMap outputDepthScanEmit

theorem outputDepthScan_cons (start : ℕ) (r : OutputDepthScanRow) (rs : List OutputDepthScanRow) :
    outputDepthScan (start, r :: rs) =
      outputDepthScanEmit (start, r) ++ outputDepthScan (outputDepthScanNext (start, r), rs) := by
  simp [outputDepthScan, List.scanl_cons]

theorem outputDepthScan_table (start : ℕ) (rs : List DepthReduceRecord) :
    outputDepthScan (start, rs.map some ++ [none]) =
      [max start ((rs.map Prod.snd).foldr max 0)] := by
  induction rs generalizing start with
  | nil => simp [outputDepthScanEmit, outputDepthScan]
  | cons r rs ih =>
    rw [List.map_cons, List.cons_append, outputDepthScan_cons, ih]
    simp [outputDepthScanEmit, outputDepthScanNext, max_assoc]

theorem computableInPolyTime_outputDepthScanNext :
    ComputableInPolyTime outputDepthScanNext (encPair encNat outputDepthScanRowEncoding) encNat := by
  have hs := ComputableInPolyTime.fst encNat outputDepthScanRowEncoding
  have hr := ComputableInPolyTime.snd encNat outputDepthScanRowEncoding
  have hd := (ComputableInPolyTime.optionGetD depthRouteResultEncoding).comp
    (hr.prod (ComputableInPolyTime.const (0, 0)))
  exact computableInPolyTime_depthReduceMax.comp (hs.prod hd.snd')

theorem computableInPolyTime_outputDepthScanEmit :
    ComputableInPolyTime outputDepthScanEmit (encPair encNat outputDepthScanRowEncoding)
      (encList encNat) := by
  have hs := ComputableInPolyTime.fst encNat outputDepthScanRowEncoding
  have hr := ComputableInPolyTime.snd encNat outputDepthScanRowEncoding
  have hsingle : ComputableInDegree (fun n : ℕ => [n]) encNat (encList encNat) 1 1 :=
    .of_frame fun _ => by simp [encList_cons, encList_nil]
  exact hr.optionIsSome.ite (ComputableInPolyTime.const []) (hsingle.computableInPolyTime.comp hs)

def outputDepthScanWidth (p : ℕ × List OutputDepthScanRow) : ℕ :=
  (encNat p.1).length + listMax (fun r => (outputDepthScanRowEncoding r).length) p.2

theorem outputDepthScanState_width (p : ℕ × List OutputDepthScanRow) (j : ℕ) (hj : j ≤ p.2.length) :
    (encNat (streamState p.1 outputDepthScanNext p.2 j)).length ≤ outputDepthScanWidth p := by
  induction j with
  | zero => exact Nat.le_add_right _ _
  | succ j ih =>
    have hj' : j < p.2.length := hj
    rw [streamState_succ _ _ _ hj']
    change (encNat (max (streamState p.1 outputDepthScanNext p.2 j)
      (p.2[j].getD (0, 0)).2)).length ≤ _
    rcases max_cases (streamState p.1 outputDepthScanNext p.2 j) (p.2[j].getD (0, 0)).2 with h | h
    · rw [h.1]
      exact ih (Nat.le_of_succ_le hj)
    · rw [h.1]
      have hw := le_listMax (f := fun r => (outputDepthScanRowEncoding r).length)
        (List.getElem_mem hj')
      have he : (encNat (p.2[j].getD (0, 0)).2).length ≤ (outputDepthScanRowEncoding p.2[j]).length := by
        cases p.2[j] with
        | none => decide
        | some r =>
          simp only [outputDepthScanRowEncoding, depthRouteResultEncoding, Option.getD_some,
            encOption_some, List.length_cons, length_encPair]
          omega
      exact he.trans (hw.trans (Nat.le_add_left _ _))

theorem computableInTimeAndSpace_outputDepthScan :
    ∃ c d : ℕ, ComputableInTimeAndSpace outputDepthScan outputDepthScanEncoding (encList encNat)
      (fun p => c * ((outputDepthScanEncoding p).length +
        (p.2.length + 1) * (outputDepthScanWidth p + 1) ^ d + 1))
      (fun p => c * ((outputDepthScanWidth p + 1) ^ d + 1)) := by
  apply ComputableInTimeAndSpace.streamFold_pair_list (encIn := outputDepthScanEncoding)
    Prod.fst Prod.snd (fun _ => rfl) computableInPolyTime_outputDepthScanNext
    computableInPolyTime_outputDepthScanEmit (g := outputDepthScan) (lMax := outputDepthScanWidth)
  · rintro ⟨start, rs⟩
    induction rs generalizing start with
    | nil => rfl
    | cons r rs ih => rw [outputDepthScan_cons, encList_append, ih]; rfl
  · exact outputDepthScanState_width
  · intro p _ hj
    exact (le_listMax (f := fun r => (outputDepthScanRowEncoding r).length)
      (List.getElem_mem hj)).trans (Nat.le_add_left _ _)

def prepareOutputDepthScan (rs : List DepthReduceRecord) : ℕ × List OutputDepthScanRow :=
  (0, rs.map some ++ [none])

theorem computableInO_prepareOutputDepthScan :
    ComputableInO prepareOutputDepthScan (encList depthRouteResultEncoding) outputDepthScanEncoding
      (fun rs => (encList depthRouteResultEncoding rs).length)
      (fun rs => (encList depthRouteResultEncoding rs).length) := by
  let E := encList depthRouteResultEncoding
  let R := encList outputDepthScanRowEncoding
  have hm := computableInO_mapRecords_linear
    (ComputableInO.some' (enc := depthRouteResultEncoding))
  have hs := hm.listAppend' (ComputableInO.const (encIn := E) (encMid := R) [none])
  have hz := ComputableInO.const (encIn := E) (encMid := encNat) 0
  exact (hz.prod hs).mono 4 (fun _ => by simp only [E]; omega) (fun _ => by simp only [E]; omega)

def outputDepthClock (rs : List DepthReduceRecord) : ℕ :=
  (rs.map Prod.snd).foldr max 0

def outputDepthClockBudget (d : ℕ) (rs : List DepthReduceRecord) : ℕ :=
  let p := prepareOutputDepthScan rs
  (encList depthRouteResultEncoding rs).length + (outputDepthScanEncoding p).length +
    (p.2.length + 1) * (outputDepthScanWidth p + 1) ^ d + 1

theorem outputDepthClockBudget_le (d W : ℕ) (rs : List DepthReduceRecord)
    (hrows : ∀ r ∈ rs, (depthRouteResultEncoding r).length ≤ W) :
    outputDepthClockBudget d rs ≤ (rs.length + 2) * (4 * W + 4 + (W + 2) ^ d) + 2 := by
  let p := prepareOutputDepthScan rs
  have hlen : p.2.length = rs.length + 1 := by simp [p, prepareOutputDepthScan]
  have hscan : ∀ r ∈ p.2, (outputDepthScanRowEncoding r).length ≤ W + 1 := by
    intro r hr
    change r ∈ rs.map some ++ [none] at hr
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨row, hm, rfl⟩ := List.mem_map.mp h
      have := hrows row hm
      simp only [outputDepthScanRowEncoding, encOption_some, List.length_cons]
      omega
    · rw [List.mem_singleton.mp h]
      simp [outputDepthScanRowEncoding, encOption_none]
  have hwidth : outputDepthScanWidth p + 1 ≤ W + 2 := by
    have hm : listMax (fun r => (outputDepthScanRowEncoding r).length) p.2 ≤ W + 1 := listMax_le hscan
    change (encNat 0).length + listMax (fun r => (outputDepthScanRowEncoding r).length) p.2 + 1 ≤ _
    have hz : (encNat 0).length = 0 := rfl
    omega
  have hr := length_encList_le depthRouteResultEncoding rs hrows
  have hp := length_encList_le outputDepthScanRowEncoding p.2 hscan
  have hc := Nat.mul_le_mul_left (rs.length + 2) (Nat.pow_le_pow_left hwidth d)
  have hr' := hr.trans (Nat.mul_le_mul_right _ (show rs.length ≤ rs.length + 2 by omega))
  have hp' := hp.trans (Nat.mul_le_mul_right _ (show p.2.length ≤ rs.length + 2 by omega))
  change (encList depthRouteResultEncoding rs).length + (outputDepthScanEncoding p).length +
    (p.2.length + 1) * (outputDepthScanWidth p + 1) ^ d + 1 ≤ _
  have henc : (outputDepthScanEncoding p).length = 1 + (encList outputDepthScanRowEncoding p.2).length := by
    simp only [outputDepthScanEncoding, length_encPair]
    rfl
  rw [henc, hlen, show rs.length + 1 + 1 = rs.length + 2 by omega, Nat.mul_add,
    show 4 * W + 4 = (2 * W + 1) + (2 * (W + 1) + 1) by omega, Nat.mul_add]
  omega

theorem computableInO_outputDepthClock :
    ∃ d : ℕ, ComputableInO outputDepthClock (encList depthRouteResultEncoding) encNat
      (outputDepthClockBudget d) (outputDepthClockBudget d) := by
  obtain ⟨c, d, hs⟩ := computableInTimeAndSpace_outputDepthScan
  let T (p : ℕ × List OutputDepthScanRow) :=
    (outputDepthScanEncoding p).length + (p.2.length + 1) * (outputDepthScanWidth p + 1) ^ d + 1
  have h : ComputableInO outputDepthScan outputDepthScanEncoding (encList encNat) T T := by
    refine ComputableInO.of_bounds hs c (fun _ => Nat.mul_le_mul_left _ (Nat.le_succ _)) ?_ ?_
    · intro p
      apply Nat.mul_le_mul_left
      have hm := Nat.le_mul_of_pos_left ((outputDepthScanWidth p + 1) ^ d) (Nat.succ_pos p.2.length)
      simp only [Nat.succ_eq_add_one] at hm
      unfold T
      omega
    · exact fun p => (hs.length_le p).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have hclock := (ComputableInO.headD' (enc := encNat) 0).comp_linear
    (h.comp' computableInO_prepareOutputDepthScan)
  refine ⟨d, (hclock.of_enc_eq (g := outputDepthClock) ?_).mono 1 (fun _ => ?_) (fun _ => ?_)⟩
  · intro rs
    simp [outputDepthClock, prepareOutputDepthScan, outputDepthScan_table, Function.comp_apply]
  all_goals simp only [outputDepthClockBudget, T]; omega

abbrev GateProgramRunInput (σ : Type) :=
  ℕ × ℕ × List DepthReduceRecord × σ × List DepthReduceRecord

abbrev gateProgramRunEncoding (enc : σ ↪ List Bool) := encPair encNat (encPair encNat
  (encPair (encList depthRouteResultEncoding) (encPair enc (encList depthRouteResultEncoding))))

def prepareGateProgramLoop (p : GateProgramRunInput σ) : GateProgramLoopState σ × ℕ :=
  ((0, p.1, p.2.2.1, p.2.2.2.1, []), outputDepthClock p.2.2.2.2)

def prepareGateProgramLoopBudget (enc : σ ↪ List Bool) (d : ℕ) (p : GateProgramRunInput σ) : ℕ :=
  (gateProgramRunEncoding enc p).length + outputDepthClockBudget d p.2.2.2.2 +
    outputDepthClock p.2.2.2.2

def gateProgramClockT : Transducer Bool Unit where
  q₀ := ()
  step _ _ := ((), [false])
  final _ := []
  length_step_le _ _ := by simp
  length_final_le _ := by simp

theorem gateProgramClockT_run (bits : List Bool) :
    gateProgramClockT.run () bits = List.replicate bits.length false := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    rw [Transducer.run_cons]
    change false :: gateProgramClockT.run () bs = List.replicate (bs.length + 1) false
    rw [ih, List.replicate_succ]

theorem liveSweepClockEncoding_bits (n : ℕ) :
    liveSweepClockEncoding n = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change encList encUnit (List.replicate (n + 1) ()) = _
    rw [List.replicate_succ, encList_cons]
    change false :: liveSweepClockEncoding n = _
    rw [ih, List.replicate_succ]

theorem computableInO_prepareGateProgramLoop {σ : Type} (enc : σ ↪ List Bool) :
    ∃ d : ℕ, ComputableInO prepareGateProgramLoop (gateProgramRunEncoding enc)
      (clockedLoopEncoding (gateProgramLoopEncoding enc))
      (prepareGateProgramLoopBudget enc d) (prepareGateProgramLoopBudget enc d) := by
  obtain ⟨d, hd⟩ := computableInO_outputDepthClock
  let E := gateProgramRunEncoding enc
  let L := encList depthRouteResultEncoding
  let R := encPair encNat (encPair L (encPair enc L))
  have hwidth := ComputableInO.fst encNat R
  have rest := ComputableInO.snd encNat R
  have hzero := ComputableInO.const (encIn := E) (encMid := encNat) 0
  have hnil := ComputableInO.const (encIn := E) (encMid := encList liveProgramRecordEncoding) []
  have hinit := hzero.prod (hwidth.prod (rest.snd'.fst'.prod (rest.snd'.snd'.fst'.prod hnil)))
  have hclock := hd.comp' rest.snd'.snd'.snd'
  have hunary : ComputableInO (fun n : ℕ => n) encNat encUnary (fun n => n) (fun n => n) := by
    simpa only [encUnary_apply, List.length_replicate] using ComputableInO.natToUnary
  have hbits : ComputableInDegree (fun n : ℕ => n) encUnary liveSweepClockEncoding 1 1 :=
    .of_transducer gateProgramClockT fun n => by
      rw [liveSweepClockEncoding_bits, gateProgramClockT_run, encUnary_apply, List.length_replicate]
  have h := hinit.prod ((hbits.inO_one.comp_linear hunary).comp' hclock)
  refine ⟨d, h.mono 8 (fun _ => ?_) (fun _ => ?_)⟩
  all_goals simp only [prepareGateProgramLoopBudget, gateProgramRunEncoding, E, R, L]; omega

def gateProgramFinalLayer (p : GateProgramRunInput σ) : GateDepthLayerInput σ :=
  (outputDepthClock p.2.2.2.2, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2)

def gateProgramRun (lookup : σ × ℕ → EccNodeDescriptor) (p : GateProgramRunInput σ) :
    List LiveProgramRecord :=
  (gateProgramLoop lookup (prepareGateProgramLoop p)).2.2.2.2 ++
    gateDepthLayerRecords lookup (gateProgramFinalLayer p)

theorem computableInO_gateProgramFinalLayer {σ : Type} (enc : σ ↪ List Bool) :
    ∃ d : ℕ, ComputableInO gateProgramFinalLayer (gateProgramRunEncoding enc) (gateDepthLayerEncoding enc)
      (fun p => (gateProgramRunEncoding enc p).length + outputDepthClockBudget d p.2.2.2.2)
      (fun p => (gateProgramRunEncoding enc p).length + outputDepthClockBudget d p.2.2.2.2) := by
  obtain ⟨d, hd⟩ := computableInO_outputDepthClock
  let L := encList depthRouteResultEncoding
  let R := encPair encNat (encPair L (encPair enc L))
  have rest := ComputableInO.snd encNat R
  have h := (hd.comp' rest.snd'.snd'.snd').prod rest
  refine ⟨d, h.mono 2 (fun _ => ?_) (fun _ => ?_)⟩
  all_goals simp only [gateProgramRunEncoding, R, L]; omega

noncomputable def gateProgramRunBudget (enc : σ ↪ List Bool) (lookup : σ × ℕ → EccNodeDescriptor)
    (B : GateDepthLayerInput σ → ℕ) (a b : ℕ) (p : GateProgramRunInput σ) : ℕ :=
  prepareGateProgramLoopBudget enc a p +
    clockedLoopBudget (gateProgramLoopEncoding enc) (gateProgramLoopStep lookup)
      (fun q => (gateProgramLoopEncoding enc q).length + B (gateProgramLoopLayer q))
      (prepareGateProgramLoop p) +
    ((gateProgramRunEncoding enc p).length + outputDepthClockBudget b p.2.2.2.2) +
    B (gateProgramFinalLayer p)

theorem computableInO_gateProgramRun {σ : Type} {enc : σ ↪ List Bool}
    {lookup : σ × ℕ → EccNodeDescriptor} {B : GateDepthLayerInput σ → ℕ}
    (hgate : ComputableInO (gateDepthLayerRecords lookup) (gateDepthLayerEncoding enc)
      (encList liveProgramRecordEncoding) B B) :
    ∃ a b : ℕ, ComputableInO (gateProgramRun lookup) (gateProgramRunEncoding enc)
      (encList liveProgramRecordEncoding) (gateProgramRunBudget enc lookup B a b)
      (gateProgramRunBudget enc lookup B a b) := by
  obtain ⟨a, hp⟩ := computableInO_prepareGateProgramLoop enc
  obtain ⟨b, hf⟩ := computableInO_gateProgramFinalLayer enc
  obtain ⟨c, hc⟩ := computableInTimeAndSpace_gateProgramLoop hgate
  let T := clockedLoopBudget (gateProgramLoopEncoding enc) (gateProgramLoopStep lookup)
    (fun q => (gateProgramLoopEncoding enc q).length + B (gateProgramLoopLayer q))
  have hloop : ComputableInO (gateProgramLoop lookup)
      (clockedLoopEncoding (gateProgramLoopEncoding enc)) (gateProgramLoopEncoding enc) T T := by
    refine ComputableInO.of_bounds hc c ?_ ?_ ?_
    · exact fun _ => Nat.mul_le_mul_left _ (Nat.le_succ _)
    · exact fun _ => Nat.mul_le_mul_left _ (Nat.le_succ _)
    · exact fun p => (hc.length_le p).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have hprefix := (hloop.comp' hp).snd'.snd'.snd'.snd'
  have hfinal := hgate.comp' hf
  refine ⟨a, b, (hprefix.listAppend' hfinal).mono 1 (fun _ => ?_) (fun _ => ?_)⟩
  all_goals simp only [gateProgramRunBudget, T]; omega

theorem gateProgramRun_eq_packed (nodeCount : ℕ) (lookup : σ × ℕ → EccNodeDescriptor)
    (s : σ) (table : List DepthReduceRecord) (outputs : List ℕ) :
    let out := packedOutputDepthRows (nodeCount + 1)
      (packedOutputDepthWidth (nodeCount + 1) outputs.length) table outputs
    gateProgramRun lookup ((encNat (2 * nodeCount + 3 * table.length + 3)).length,
      (encNat (2 * nodeCount + 3 * out.length + 3)).length, table, s, out) =
      packedGateProgramFromDepth nodeCount lookup s table outputs := rfl

def framedRecordCountT : Transducer Bool Bool where
  q₀ := false
  step payload bit :=
    if payload then (false, []) else if bit then (true, []) else (false, [true])
  final _ := []
  length_step_le _ _ := by split <;> (try split) <;> decide
  length_final_le _ := by simp

theorem framedRecordCountT_run_frame (word rest : List Bool) :
    framedRecordCountT.run false (frame word ++ rest) =
      true :: framedRecordCountT.run false rest := by
  induction word with
  | nil => rfl
  | cons b bs ih =>
    change framedRecordCountT.run false (true :: b :: (frame bs ++ rest)) = _
    rw [Transducer.run_cons]
    change framedRecordCountT.run true (b :: (frame bs ++ rest)) = _
    rw [Transducer.run_cons]
    exact ih

theorem framedRecordCountT_run_list (enc : α ↪ List Bool) (rows : List α) :
    framedRecordCountT.run false (encList enc rows) = encUnary rows.length := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    rw [encList_cons, framedRecordCountT_run_frame, ih]
    simp [encUnary_apply, List.replicate_succ]

theorem computableInO_framedRecordCount {α : Type} (enc : α ↪ List Bool) :
    ComputableInO (fun rows : List α => rows.length) (encList enc) encNat
      (fun rows => (encList enc rows).length) (fun rows => (encList enc rows).length) := by
  have h : ComputableInDegree (fun rows : List α => rows.length) (encList enc) encUnary 1 1 :=
    .of_transducer framedRecordCountT fun rows => (framedRecordCountT_run_list enc rows).symm
  have hc : ComputableInO (fun n : ℕ => n) encUnary encNat
      (fun n => (encUnary n).length) (fun n => (encUnary n).length) := by
    simpa only [encUnary_apply, List.length_replicate] using ComputableInO.unaryToNat
  exact hc.comp_linear h.inO_one

def gateProgramWidths (p : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (packedOutputDepthWidth (p.1 + 1) p.2.2,
    (encNat (2 * p.1 + 3 * p.2.1 + 3)).length,
    (encNat (2 * p.1 + 3 * p.2.2 + 3)).length)

theorem computableInPolyTime_gateProgramWidths :
    ComputableInPolyTime gateProgramWidths (encPair encNat (encPair encNat encNat))
      (encPair encNat (encPair encNat encNat)) := by
  let R := encPair encNat encNat
  let E := encPair encNat R
  have hn := ComputableInPolyTime.fst encNat R
  have hr := ComputableInPolyTime.snd encNat R
  have hconst (n : ℕ) : ComputableInPolyTime (fun _ : ℕ × ℕ × ℕ => n) E encNat :=
    ComputableInPolyTime.const n
  have hmul {f : (ℕ × ℕ × ℕ) → ℕ} (hf : ComputableInPolyTime f E encNat) (c : ℕ) :
      ComputableInPolyTime (fun p => c * f p) E encNat :=
    ComputableInPolyTime.binary_mul.comp ((hconst c).prod hf)
  have hcap {f : (ℕ × ℕ × ℕ) → ℕ} (hf : ComputableInPolyTime f E encNat) :
      ComputableInPolyTime (fun p => Nat.size (2 * p.1 + 3 * f p + 3)) E encNat :=
    computableInPolyTime_eccCoreAddressSize.comp
      (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' (hmul hn 2) (hmul hf 3))
        (hconst 3))
  have hbase := ComputableInPolyTime.binary_add' hn (hconst 1)
  have hcount := ComputableInPolyTime.binary_add' hr.snd' (hconst 3)
  have hg := computableInPolyTime_eccCoreAddressSize.comp (ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul.comp (hcount.prod hbase)) (hconst 1))
  exact (hg.prod ((hcap hr.fst').prod (hcap hr.snd'))).of_enc_eq
    (g := gateProgramWidths) fun p => by
      simp only [gateProgramWidths, packedOutputDepthWidth, Function.comp_apply, length_encNat_eq_size]

abbrev GateProgramData (σ : Type) := ℕ × List DepthReduceRecord × σ × List ℕ
abbrev gateProgramDataEncoding (enc : σ ↪ List Bool) :=
  encPair encNat (encPair (encList depthRouteResultEncoding) (encPair enc (encList encNat)))

def gateProgramDataCounts (p : GateProgramData σ) : ℕ × ℕ × ℕ :=
  (p.1, p.2.1.length, p.2.2.2.length)

theorem computableInO_gateProgramDataCounts {σ : Type} (enc : σ ↪ List Bool) :
    ComputableInO gateProgramDataCounts (gateProgramDataEncoding enc)
      (encPair encNat (encPair encNat encNat))
      (fun p => (gateProgramDataEncoding enc p).length)
      (fun p => (gateProgramDataEncoding enc p).length) := by
  let R := encPair (encList depthRouteResultEncoding) (encPair enc (encList encNat))
  have hn := ComputableInO.fst encNat R
  have hr := ComputableInO.snd encNat R
  have ht := (computableInO_framedRecordCount depthRouteResultEncoding).comp_linear hr.fst'
  have ho := (computableInO_framedRecordCount encNat).comp_linear hr.snd'.snd'
  exact (hn.prod (ht.prod ho)).mono 4 (fun _ => by simp only [R, gateProgramDataEncoding]; omega)
    (fun _ => by simp only [R, gateProgramDataEncoding]; omega)

def gateProgramDataGather (p : GateProgramData σ) : OutputDepthInput :=
  (p.1 + 1, (gateProgramWidths (gateProgramDataCounts p)).1, p.2.1, p.2.2.2)

theorem gateProgramDataGather_indexBudget_le (C : SharedBinaryEncoderCircuit inputs outputs)
    (d W g : ℕ) (s : σ) (hn : (encNat (C.nNodes + 1)).length ≤ W)
    (hd : (encNat d).length ≤ W) (ho : (encNat outputs).length ≤ W)
    (hw : (encNat (packedOutputDepthWidth (C.nNodes + 1) outputs)).length ≤ W) :
    let live := natSweepList C d
    let table := live.map fun v => (v, natDepthRelax C d v)
    let p := gateProgramDataGather (C.nNodes, table, s, natOutputList C)
    let B := 3 * W + 1
    indexOutputDepthBudget g p ≤
      4 * B + 3 + 2 * (live.length * (2 * B + 1)) + outputs * (2 * B + 1) +
        3 * ((outputs + 1) * (2 * B + 1) ^ max g 1) := by
  intro live table p B
  have hWB : W ≤ B := by dsimp [B]; omega
  have hsize : (natOutputList C).length = outputs := by simp [natOutputList]
  have hp : p = (C.nNodes + 1, packedOutputDepthWidth (C.nNodes + 1) outputs, table, natOutputList C) := by
    simp [p, gateProgramDataGather, gateProgramWidths, gateProgramDataCounts, hsize]
  have hrows : ∀ r ∈ table, (depthRouteResultEncoding r).length ≤ B := by
    intro r hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    have ha := (length_encNat_mono ((natSweepList_mem_lt C d hv).le.trans
      (Nat.le_succ C.nNodes))).trans hn
    have hb := (length_encNat_mono (natDepthRelax_le_rounds C d v)).trans hd
    simp only [depthRouteResultEncoding, length_encPair, B]
    omega
  have haddresses : ∀ v ∈ natOutputList C, (encNat v).length ≤ B := by
    intro v hv
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hv
    exact ((length_encNat_mono (a.isLt.le.trans (Nat.le_succ _))).trans hn).trans hWB
  rw [hp]
  have h := indexOutputDepthBudget_le g B
    (C.nNodes + 1, packedOutputDepthWidth (C.nNodes + 1) outputs, table, natOutputList C)
    (hn.trans hWB) (hw.trans hWB) hrows haddresses (by simpa only [hsize] using ho.trans hWB)
  simpa only [Prod.snd, List.length_map, table, hsize] using h

def prepareGateProgramData (p : GateProgramData σ) : GateProgramRunInput σ :=
  let w := gateProgramWidths (gateProgramDataCounts p)
  let g := gateProgramDataGather p
  (w.2.1, w.2.2, p.2.1, p.2.2.1, packedOutputDepthRows g.1 g.2.1 g.2.2.1 g.2.2.2)

theorem prepareGateProgramData_circuit (C : SharedBinaryEncoderCircuit inputs outputs) (d : ℕ) (s : σ) :
    let live := natSweepList C d
    let table := live.map (fun v => (v, natDepthRelax C d v))
    let out := (natOutputList C).map (fun v => (v, natDepthRelax C d v))
    prepareGateProgramData (C.nNodes, table, s, natOutputList C) =
      ((encNat (2 * C.nNodes + 3 * table.length + 3)).length,
        (encNat (2 * C.nNodes + 3 * out.length + 3)).length, table, s, out) := by
  simp [prepareGateProgramData, gateProgramDataGather, gateProgramWidths, gateProgramDataCounts,
    packedOutputDepthRows_circuit]

theorem prepareGateProgramLoop_circuit (C : SharedBinaryEncoderCircuit inputs outputs) (d : ℕ) (s : σ) :
    let live := natSweepList C d
    let table := live.map fun v => (v, natDepthRelax C d v)
    let p := prepareGateProgramData (C.nNodes, table, s, natOutputList C)
    prepareGateProgramLoop p =
      ((0, (encNat (2 * C.nNodes + 3 * live.length + 3)).length, table, s, []), natSweepDepth C d) := by
  dsimp only
  rw [prepareGateProgramData_circuit]
  simp [prepareGateProgramLoop, outputDepthClock, natSweepDepth, List.map_map, Function.comp_def]

def prepareGateProgramDataBudget (enc : σ ↪ List Bool) (F : (ℕ × ℕ × ℕ) → ℕ)
    (a b c d e f g : ℕ) (p : GateProgramData σ) : ℕ :=
  let gather := gateProgramDataGather p
  8 * ((gateProgramDataEncoding enc p).length + 1) + 3 * F (gateProgramDataCounts p) +
    indexOutputDepthBudget g gather +
    indexedOutputDepthBudget a b c d e f (indexOutputDepth gather)

theorem gateProgramRunEncoding_circuit_le (C : SharedBinaryEncoderCircuit inputs outputs)
    (d W : ℕ) (enc : σ ↪ List Bool) (s : σ)
    (hn : (encNat C.nNodes).length ≤ W) (hd : (encNat d).length ≤ W) (hs : (enc s).length ≤ W)
    (hl : (encNat (2 * C.nNodes + 3 * (natSweepList C d).length + 3)).length ≤ W)
    (ho : (encNat (2 * C.nNodes + 3 * outputs + 3)).length ≤ W) :
    let live := natSweepList C d
    let table := live.map fun v => (v, natDepthRelax C d v)
    (gateProgramRunEncoding enc (prepareGateProgramData (C.nNodes, table, s, natOutputList C))).length ≤
      8 * W + 4 + 2 * (live.length * (6 * W + 3)) + outputs * (6 * W + 3) := by
  intro live table
  have hrows (xs : List ℕ) (hx : ∀ v ∈ xs, v ∈ live) :
      ∀ r ∈ xs.map (fun v => (v, natDepthRelax C d v)), (depthRouteResultEncoding r).length ≤ 3 * W + 1 := by
    intro r hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    have ha := (length_encNat_mono (natSweepList_mem_lt C d (hx v hv)).le).trans hn
    have hb := (length_encNat_mono (natDepthRelax_le_rounds C d v)).trans hd
    simp only [depthRouteResultEncoding, length_encPair]
    omega
  let out := (natOutputList C).map fun v => (v, natDepthRelax C d v)
  have htable : table.length = live.length := List.length_map _
  have hout : out.length = outputs := by simp [out, natOutputList]
  have ht := length_encList_le depthRouteResultEncoding table (hrows live fun _ h => h)
  have hq := length_encList_le depthRouteResultEncoding out (hrows _ (natSweepList_contains_outputs C d))
  rw [htable, show 2 * (3 * W + 1) + 1 = 6 * W + 3 by omega] at ht
  rw [hout, show 2 * (3 * W + 1) + 1 = 6 * W + 3 by omega] at hq
  have hw₁ := (length_encNat_le_of_lt_two_pow (Nat.lt_two_pow_self
    (n := (encNat (2 * C.nNodes + 3 * (natSweepList C d).length + 3)).length))).trans hl
  have hw₂ := (length_encNat_le_of_lt_two_pow (Nat.lt_two_pow_self
    (n := (encNat (2 * C.nNodes + 3 * outputs + 3)).length))).trans ho
  rw [prepareGateProgramData_circuit]
  change (gateProgramRunEncoding enc ((encNat (2 * C.nNodes + 3 * table.length + 3)).length,
    (encNat (2 * C.nNodes + 3 * out.length + 3)).length, table, s, out)).length ≤ _
  rw [htable, hout]
  change (encNat (encNat (2 * C.nNodes + 3 * live.length + 3)).length).length ≤ W at hw₁
  simp only [gateProgramRunEncoding, length_encPair]
  omega

theorem preparedGateProgramOutputClockBudget_circuit_le (C : SharedBinaryEncoderCircuit inputs outputs)
    (rounds W e : ℕ) (s : σ) (hn : (encNat C.nNodes).length ≤ W) (hd : (encNat rounds).length ≤ W) :
    let live := natSweepList C rounds
    let table := live.map fun v => (v, natDepthRelax C rounds v)
    let p := prepareGateProgramData (C.nNodes, table, s, natOutputList C)
    outputDepthClockBudget e p.2.2.2.2 ≤
      (outputs + 2) * (12 * W + 8 + (3 * W + 3) ^ e) + 2 := by
  dsimp only
  rw [prepareGateProgramData_circuit]
  let out := (natOutputList C).map fun v => (v, natDepthRelax C rounds v)
  have hrows : ∀ r ∈ out, (depthRouteResultEncoding r).length ≤ 3 * W + 1 := by
    intro r hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    have ha := (length_encNat_mono (natSweepList_mem_lt C rounds
      (natSweepList_contains_outputs C rounds v hv)).le).trans hn
    have hb := (length_encNat_mono (natDepthRelax_le_rounds C rounds v)).trans hd
    simp only [depthRouteResultEncoding, length_encPair]
    omega
  have hlen : out.length = outputs := by simp [out, natOutputList]
  change outputDepthClockBudget e out ≤ _
  simpa only [hlen, show 4 * (3 * W + 1) + 4 = 12 * W + 8 by omega,
    show 3 * W + 1 + 2 = 3 * W + 3 by omega] using outputDepthClockBudget_le e (3 * W + 1) out hrows

theorem gateProgramFinalLayerBudget_circuit_le (enc : σ ↪ List Bool)
    (lookup : σ × ℕ → EccNodeDescriptor) (a b c e f g h i j k : ℕ)
    (C : SharedBinaryEncoderCircuit inputs outputs) {d : ℕ} (hd : circuitDepth C ≤ d) (hp : 0 < d)
    (s : σ) (he : ∀ v, lookup (s, v) = circuitNodeDescriptor C v) (W : ℕ)
    (hn : (encNat C.nNodes).length ≤ W) (hi : (encNat inputs).length ≤ W)
    (hdepth : (encNat d).length ≤ W) (hs : (enc s).length ≤ W)
    (hcount : (encNat (natSweepList C d).length).length ≤ W)
    (hw : (encNat (2 * C.nNodes + 3 * (natOutputList C).length + 3)).length ≤ W) :
    let live := natSweepList C d
    let table := live.map fun v => (v, natDepthRelax C d v)
    let p := prepareGateProgramData (C.nNodes, table, s, natOutputList C)
    gateDepthLayerBudget enc lookup a b c e f g h i j k (gateProgramFinalLayer p) ≤
      230 * ((live.length + (natOutputList C).length + 1) * (2352 * W + 3461) ^
        max (max a 1) (max (max 1 (max b c))
          (max (max g 1) (max (max (max e 1 + 1) (max f 1))
            (max (max 1 (max h i)) (max (max j 1 + 1) (max k 1))))))) := by
  dsimp only
  rw [prepareGateProgramData_circuit]
  have hl := (length_encNat_mono (natSweepDepth_le_rounds C d)).trans hdepth
  have hb := circuitGateDepthLayerBudget_le enc lookup a b c e f g h i j k C hd hp
    (natSweepDepth C d) s (natOutputList C) (natSweepList_contains_outputs C d) he W
    hn hi hdepth hl hs hcount hw
  simpa only [gateProgramFinalLayer, outputDepthClock, natSweepDepth, Prod.snd,
    List.length_map, List.map_map, Function.comp_def] using hb

def circuitGateProgramRunBound (n m W d layerDegree seedDegree finalDegree : ℕ) : ℕ :=
  let I := 8 * W + 4 + 2 * (n * (6 * W + 3)) + m * (6 * W + 3)
  let S := 10 * W + 4 + 2 * n * (6 * W + 3) + d * (n + 1) * (10 * W + 8)
  let L := fun count => 230 * ((n + count + 1) * (2352 * W + 3461) ^ layerDegree)
  let clockCost := fun degree => (m + 2) * (12 * W + 8 + (3 * W + 3) ^ degree) + 2
  (I + clockCost seedDegree + d) +
    (2 * S + 1 + d + d * (6 * S + 2 * (S + L n) + 3) + S + 1) +
    (I + clockCost finalDegree) + L m

theorem circuitGateProgramRunBound_le (n m W d layerDegree seedDegree finalDegree : ℕ)
    (hd : d ≤ W) :
    circuitGateProgramRunBound n m W d layerDegree seedDegree finalDegree ≤
      (n + m + 1) * circuitGateProgramRunBound 1 1 W W layerDegree seedDegree finalDegree := by
  calc
    _ ≤ circuitGateProgramRunBound n m W W layerDegree seedDegree finalDegree := by
      unfold circuitGateProgramRunBound
      dsimp only
      gcongr
    _ ≤ _ := by
      unfold circuitGateProgramRunBound
      dsimp only
      ring_nf
      omega

theorem circuitGateProgramRunBound_quasilinear (layerDegree seedDegree finalDegree : ℕ) :
    ∃ C e : ℕ, ∀ n m W d : ℕ, d ≤ W →
      circuitGateProgramRunBound n m W d layerDegree seedDegree finalDegree ≤
        (n + m + 1) * (C * (W + 1) ^ e) := by
  have hpoly : PolyBounded (fun W => W)
      (fun W => circuitGateProgramRunBound 1 1 W W layerDegree seedDegree finalDegree) := by
    unfold circuitGateProgramRunBound
    dsimp only
    repeat' first
    | exact PolyBounded.self
    | exact PolyBounded.const _
    | apply PolyBounded.add
    | apply PolyBounded.mul
    | apply PolyBounded.pow
  obtain ⟨C, e, h⟩ := hpoly.exists_le
  exact ⟨C, e, fun n m W d hd =>
    (circuitGateProgramRunBound_le n m W d layerDegree seedDegree finalDegree hd).trans
      (Nat.mul_le_mul_left _ (h W))⟩

theorem gateProgramRunBudget_circuit_le (enc : σ ↪ List Bool)
    (lookup : σ × ℕ → EccNodeDescriptor) (a b c e f g h i j k seedDegree finalDegree : ℕ)
    (C : SharedBinaryEncoderCircuit inputs outputs) {d : ℕ} (hd : circuitDepth C ≤ d) (hp : 0 < d)
    (s : σ) (he : ∀ v, lookup (s, v) = circuitNodeDescriptor C v) (W : ℕ)
    (hn : (encNat C.nNodes).length ≤ W) (hi : (encNat inputs).length ≤ W)
    (hdepth : (encNat d).length ≤ W) (hs : (enc s).length ≤ W)
    (hcount : (encNat (natSweepList C d).length).length ≤ W)
    (hpos : (encNat (inputs + (natSweepList C d).length + 4)).length ≤ W)
    (hw : (encNat (2 * C.nNodes + 3 * (natSweepList C d).length + 3)).length ≤ W)
    (hout : (encNat (2 * C.nNodes + 3 * outputs + 3)).length ≤ W) :
    let live := natSweepList C d
    let n := live.length
    let table := live.map fun v => (v, natDepthRelax C d v)
    let p := prepareGateProgramData (C.nNodes, table, s, natOutputList C)
    let I := 8 * W + 4 + 2 * (n * (6 * W + 3)) + outputs * (6 * W + 3)
    let S := 10 * W + 4 + 2 * n * (6 * W + 3) + d * (n + 1) * (10 * W + 8)
    let E := max (max a 1) (max (max 1 (max b c))
      (max (max g 1) (max (max (max e 1 + 1) (max f 1))
        (max (max 1 (max h i)) (max (max j 1 + 1) (max k 1))))))
    let L := fun count => 230 * ((n + count + 1) * (2352 * W + 3461) ^ E)
    let clockCost := fun degree => (outputs + 2) * (12 * W + 8 + (3 * W + 3) ^ degree) + 2
    gateProgramRunBudget enc lookup (gateDepthLayerBudget enc lookup a b c e f g h i j k)
      seedDegree finalDegree p ≤ circuitGateProgramRunBound n outputs W d E seedDegree finalDegree := by
  intro live n table p I S E L clockCost
  let x := prepareGateProgramLoop p
  have hshape := prepareGateProgramLoop_circuit C d s
  change x = ((0, (encNat (2 * C.nNodes + 3 * n + 3)).length, table, s, []), natSweepDepth C d) at hshape
  have hclock : x.2 ≤ d := by rw [hshape]; exact natSweepDepth_le_rounds C d
  have hstate := gateProgramLoop_stateWidth enc C hd hp lookup s he W hn hi hdepth hs hpos hw 0 (Nat.zero_le _)
  have hstate' : (gateProgramLoopEncoding enc x.1).length ≤ S := by
    rw [hshape]
    simpa only [Function.iterate_zero_apply, Nat.zero_mul, Nat.add_zero] using
      hstate.trans (Nat.le_add_right _ (d * (n + 1) * (10 * W + 8)))
  have hbits : (clockedLoopEncoding (gateProgramLoopEncoding enc) x).length ≤ 2 * S + 1 + d := by
    rw [clockedLoopEncoding, length_encPair, liveSweepClockEncoding_length]
    omega
  have hloop := circuitGateProgramLoopBudget_le enc lookup a b c e f g h i j k C hd hp s he W
    hn hi hdepth hs hcount hpos hw
  have hloop' : clockedLoopBudget (gateProgramLoopEncoding enc) (gateProgramLoopStep lookup)
      (fun q => (gateProgramLoopEncoding enc q).length +
        gateDepthLayerBudget enc lookup a b c e f g h i j k (gateProgramLoopLayer q)) x ≤
      (clockedLoopEncoding (gateProgramLoopEncoding enc) x).length +
        x.2 * (6 * S + 2 * (S + L n) + 3) + S + 1 := by
    rw [hshape]
    exact hloop
  have hI : (gateProgramRunEncoding enc p).length ≤ I :=
    gateProgramRunEncoding_circuit_le C d W enc s hn hdepth hs hw hout
  have hseed : outputDepthClockBudget seedDegree p.2.2.2.2 ≤ clockCost seedDegree :=
    preparedGateProgramOutputClockBudget_circuit_le C d W seedDegree s hn hdepth
  have hfinalClock : outputDepthClockBudget finalDegree p.2.2.2.2 ≤ clockCost finalDegree :=
    preparedGateProgramOutputClockBudget_circuit_le C d W finalDegree s hn hdepth
  have ho : (natOutputList C).length = outputs := by simp [natOutputList]
  have hlast := gateProgramFinalLayerBudget_circuit_le enc lookup a b c e f g h i j k C hd hp s he W
    hn hi hdepth hs hcount ((congrArg (fun m => (encNat (2 * C.nNodes + 3 * m + 3)).length) ho).symm ▸ hout)
  change gateDepthLayerBudget enc lookup a b c e f g h i j k (gateProgramFinalLayer p) ≤
    L (natOutputList C).length at hlast
  rw [ho] at hlast
  have hmult := Nat.mul_le_mul_right (6 * S + 2 * (S + L n) + 3) hclock
  unfold gateProgramRunBudget prepareGateProgramLoopBudget
  change ((gateProgramRunEncoding enc p).length + outputDepthClockBudget seedDegree p.2.2.2.2 + x.2) + _ + _ + _ ≤ _
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hI hseed) hclock)
      (hloop'.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hbits hmult) S) 1)))
      (Nat.add_le_add hI hfinalClock)) hlast

def circuitGateProgramPrepareBound (n m W a b c d e f g coeff exponent : ℕ) : ℕ :=
  let B := 3 * W + 1
  8 * (4 * W + 4 + 2 * (n * (6 * W + 3)) + m * (2 * W + 1)) +
    3 * (coeff * (5 * W + 3) ^ exponent) +
    (4 * B + 3 + 2 * (n * (2 * B + 1)) + m * (2 * B + 1) +
      3 * ((m + 1) * (2 * B + 1) ^ max g 1)) +
    circuitIndexedOutputDepthBound n m W a b c d e f

theorem circuitGateProgramPrepareBound_quasilinear (a b c d e f g coeff exponent : ℕ) :
    ∃ C E : ℕ, ∀ n m W : ℕ,
      circuitGateProgramPrepareBound n m W a b c d e f g coeff exponent ≤
        (n + m + 1) * (C * (W + 1) ^ E) := by
  let bound := fun n m W => circuitGateProgramPrepareBound n m W a b c d e f g coeff exponent
  have hpoly : PolyBounded (fun W => W) (fun W => bound 1 1 W) := by
    unfold bound circuitGateProgramPrepareBound circuitIndexedOutputDepthBound
    dsimp only
    repeat' first
    | exact PolyBounded.self
    | exact PolyBounded.const _
    | apply PolyBounded.add
    | apply PolyBounded.mul
    | apply PolyBounded.pow
  obtain ⟨C, E, h⟩ := hpoly.exists_le
  refine ⟨C, E, fun n m W => le_trans ?_ (Nat.mul_le_mul_left (n + m + 1) (h W))⟩
  change bound n m W ≤ (n + m + 1) * bound 1 1 W
  unfold bound circuitGateProgramPrepareBound circuitIndexedOutputDepthBound
  dsimp only
  ring_nf
  omega

theorem prepareGateProgramDataBudget_circuit_le (C : SharedBinaryEncoderCircuit inputs outputs)
    (rounds W a b c d e f g coeff exponent : ℕ) (s : σ) (enc : σ ↪ List Bool)
    (F : (ℕ × ℕ × ℕ) → ℕ)
    (hF : ∀ p, F p ≤ coeff * ((encPair encNat (encPair encNat encNat) p).length + 1) ^ exponent)
    (hn : (encNat (C.nNodes + 1)).length ≤ W) (hd : (encNat rounds).length ≤ W)
    (ho : (encNat outputs).length ≤ W) (hs : (enc s).length ≤ W)
    (hc : (encNat (natSweepList C rounds).length).length ≤ W)
    (hw : packedOutputDepthWidth (C.nNodes + 1) (natOutputList C).length ≤ W) :
    let live := natSweepList C rounds
    let n := live.length
    let table := live.map fun v => (v, natDepthRelax C rounds v)
    let p := (C.nNodes, table, s, natOutputList C)
    prepareGateProgramDataBudget enc F a b c d e f g p ≤
      circuitGateProgramPrepareBound n outputs W a b c d e f g coeff exponent := by
  intro live n table p
  have hn' := (length_encNat_mono (Nat.le_succ C.nNodes)).trans hn
  have hos : (natOutputList C).length = outputs := by simp [natOutputList]
  have htable : table.length = n := List.length_map _
  have hrows : ∀ r ∈ table, (depthRouteResultEncoding r).length ≤ 3 * W + 1 := by
    intro r hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    have ha := (length_encNat_mono (natSweepList_mem_lt C rounds hv).le).trans hn'
    have hb := (length_encNat_mono (natDepthRelax_le_rounds C rounds v)).trans hd
    simp only [depthRouteResultEncoding, length_encPair]
    omega
  have haddresses : ∀ v ∈ natOutputList C, (encNat v).length ≤ W := by
    intro v hv
    exact (length_encNat_mono (natSweepList_mem_lt C rounds (natSweepList_contains_outputs C rounds v hv)).le).trans hn'
  have ht := length_encList_le depthRouteResultEncoding table hrows
  have hou := length_encList_le encNat (natOutputList C) haddresses
  rw [htable, show 2 * (3 * W + 1) + 1 = 6 * W + 3 by omega] at ht
  rw [hos] at hou
  have hbits : (gateProgramDataEncoding enc p).length + 1 ≤
      4 * W + 4 + 2 * (n * (6 * W + 3)) + outputs * (2 * W + 1) := by
    simp only [p, gateProgramDataEncoding, length_encPair]
    omega
  have hcount : (encPair encNat (encPair encNat encNat) (gateProgramDataCounts p)).length + 1 ≤ 5 * W + 3 := by
    change (encNat n).length ≤ W at hc
    simp only [p, gateProgramDataCounts, htable, hos, length_encPair]
    omega
  have hmeta := (hF (gateProgramDataCounts p)).trans
    (Nat.mul_le_mul_left coeff (Nat.pow_le_pow_left hcount exponent))
  have hw' : packedOutputDepthWidth (C.nNodes + 1) outputs ≤ W :=
    (congrArg (packedOutputDepthWidth (C.nNodes + 1)) hos) ▸ hw
  have hi := gateProgramDataGather_indexBudget_le C rounds W g s hn hd ho
    ((length_encNat_le_of_lt_two_pow (Nat.lt_two_pow_self (n := packedOutputDepthWidth
      (C.nNodes + 1) outputs))).trans hw')
  have hgather : gateProgramDataGather p = (C.nNodes + 1,
      packedOutputDepthWidth (C.nNodes + 1) (natOutputList C).length, table, natOutputList C) := rfl
  unfold prepareGateProgramDataBudget circuitGateProgramPrepareBound
  apply Nat.add_le_add
  · exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 hbits) (Nat.mul_le_mul_left 3 hmeta)) hi
  · rw [hgather]
    exact indexedOutputDepthBudget_circuit_le C rounds W a b c d e f hn hd ho hw

theorem computableInO_prepareGateProgramData {σ : Type} (enc : σ ↪ List Bool) :
    ∃ T S a b c d e f g,
      let countSize := fun p : ℕ × ℕ × ℕ => (encPair encNat (encPair encNat encNat) p).length
      let cost := fun F => prepareGateProgramDataBudget enc F a b c d e f g
      PolyBounded countSize T ∧ PolyBounded countSize S ∧
        ComputableInO prepareGateProgramData (gateProgramDataEncoding enc)
        (gateProgramRunEncoding enc) (cost T) (cost S) := by
  obtain ⟨T, S, hT, hS, hw⟩ := computableInPolyTime_gateProgramWidths.exists_computableInO
  obtain ⟨a, b, c, d, e, f, g, hg⟩ := computableInO_packedOutputDepthRows
  let E := gateProgramDataEncoding enc
  let R := encPair (encList depthRouteResultEncoding) (encPair enc (encList encNat))
  have hn := ComputableInO.fst encNat R
  have hr := ComputableInO.snd encNat R
  have hb := ComputableInDegree.natAdd.inO_one.comp_linear
    (hn.prod (ComputableInO.const (encIn := E) (encMid := encNat) 1))
  have hwidth := hw.comp' (computableInO_gateProgramDataCounts enc)
  have hinput := hb.prod (hwidth.fst'.prod (hr.fst'.prod hr.snd'.snd'))
  have hout := hg.comp' hinput
  have h := hwidth.snd'.fst'.prod
    (hwidth.snd'.snd'.prod (hr.fst'.prod (hr.snd'.fst'.prod hout)))
  refine ⟨T, S, a, b, c, d, e, f, g, hT, hS, h.mono 2 (fun p => ?_) (fun p => ?_)⟩
  all_goals
    simp only [E, R, prepareGateProgramDataBudget, gateProgramDataGather, gateProgramDataEncoding, length_encPair,
      Function.comp_apply]
    omega

def gateProgramFromData (lookup : σ × ℕ → EccNodeDescriptor) (p : GateProgramData σ) :
    List LiveProgramRecord :=
  gateProgramRun lookup (prepareGateProgramData p)

theorem gateProgramFromData_eq_packed (lookup : σ × ℕ → EccNodeDescriptor)
    (C : SharedBinaryEncoderCircuit inputs outputs) (d : ℕ) (s : σ) :
    let table := (natSweepList C d).map (fun v => (v, natDepthRelax C d v))
    gateProgramFromData lookup (C.nNodes, table, s, natOutputList C) =
      packedGateProgramFromDepth C.nNodes lookup s table (natOutputList C) := by
  dsimp only
  rw [gateProgramFromData, prepareGateProgramData_circuit]
  simpa only [packedOutputDepthRows_circuit] using
    gateProgramRun_eq_packed C.nNodes lookup s
      ((natSweepList C d).map fun v => (v, natDepthRelax C d v)) (natOutputList C)

theorem computableInO_gateProgramFromData {σ : Type} {enc : σ ↪ List Bool}
    {lookup : σ × ℕ → EccNodeDescriptor} {B : GateDepthLayerInput σ → ℕ}
    (hgate : ComputableInO (gateDepthLayerRecords lookup) (gateDepthLayerEncoding enc)
      (encList liveProgramRecordEncoding) B B) :
    ∃ T S a b c d e f g i j,
      let countSize := fun p : ℕ × ℕ × ℕ => (encPair encNat (encPair encNat encNat) p).length
      let cost := fun F p => prepareGateProgramDataBudget enc F a b c d e f g p +
        gateProgramRunBudget enc lookup B i j (prepareGateProgramData p)
      PolyBounded countSize T ∧ PolyBounded countSize S ∧
        ComputableInO (gateProgramFromData lookup) (gateProgramDataEncoding enc)
          (encList liveProgramRecordEncoding) (cost T) (cost S) := by
  obtain ⟨i, j, hrun⟩ := computableInO_gateProgramRun (enc := enc) (lookup := lookup) (B := B)
    hgate
  obtain ⟨T, S, a, b, c, d, e, f, g, hT, hS, hprepare⟩ :=
    computableInO_prepareGateProgramData (σ := σ) enc
  have h := hrun.comp' hprepare
  exact ⟨T, S, a, b, c, d, e, f, g, i, j, hT, hS,
    h.of_enc_eq (g := gateProgramFromData lookup) (fun _ => rfl)⟩

end PCP.BGHSV05
